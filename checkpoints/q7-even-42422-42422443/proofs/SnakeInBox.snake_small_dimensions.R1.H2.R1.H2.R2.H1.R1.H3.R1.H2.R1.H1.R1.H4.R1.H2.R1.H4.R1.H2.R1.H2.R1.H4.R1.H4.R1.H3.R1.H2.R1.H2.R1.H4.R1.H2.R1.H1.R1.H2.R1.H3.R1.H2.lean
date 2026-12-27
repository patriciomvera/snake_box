import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s29460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 1098987168514834502) (lf 57349)) (node (lf 15369314469) (lf 8855301938875533361192) (lf 15369314469) (lf 15369314469)) (node (lf 8634058124478159274122) (lf 1004418176765280294) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17181843692) (lf 8117369114535909539860) (lf 17181843692) (lf 17181843692))) (node (node (lf 11342520455) (lf 1080971123422527516) (lf 11342520455) (lf 11342520455)) (node (lf 4093992973) (lf 9298086860234290741312) (lf 4093992973) (lf 4093992973)) (node (lf 1531287651155066900) (lf 909834883244310596) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 16980599003) (lf 6936777502612443775012) (lf 16980599003) (lf 16980599003))) (node (node (lf 1220629) (lf 1080977173353726030) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1004423672310235144) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 122609640210514) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 118758664765482) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914386137229) (lf 8855419023669752184856) (lf 103914386137229) (lf 103914386137229)) (node (lf 516151) (lf 1004413777510744084) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 8117459179931387346952) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 129756868476984) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1597575) (lf 3375481) (lf 14496366672) (lf 1597575)) (node (lf 8486285992611741450374) (lf 8265006131814288850990) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129757137633420) (lf 118758665084970) (lf 129757137633420) (lf 129757137633420)) (node (lf 8389599349) (lf 972880883537641492) (lf 8389599349) (lf 8389599349))) (node (node (lf 9597722763) (lf 878301994572759086) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 8855401038958056620110) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061472918) (lf 1098986074036666436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672121417788) (lf 972880884611383332) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268893331) (lf 1117015865977405536) (lf 10268893331) (lf 10268893331)) (node (lf 31339772715033) (lf 1004396184787566604) (lf 31339772715033) (lf 31339772715033)) (node (lf 1153045214564942040) (lf 134154915053663) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195139) (lf 972892979642122282) (lf 3195139) (lf 3195139))) (node (node (lf 221199) (lf 9150368772665060474908) (lf 221199) (lf 221199)) (node (lf 614467) (lf 860280998322323492) (lf 614467) (lf 614467)) (node (lf 8255266891) (lf 972867688861040652) (lf 8255266891) (lf 8255266891)) (node (lf 3440961) (lf 891816087292264508) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 7046766629) (lf 9297996782744185028662) (lf 7046766629) (lf 7046766629)) (node (lf 1071978770998018190) (lf 1062972119552196658) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986667575) (lf 9002920916466635718676) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286285) (lf 927848737836482614) (lf 1286285) (lf 1286285)) (node (lf 1369155863667130408) (lf 9150593984532266614870) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 104576584825608357357961242) (lf 1062972120894373958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9335178535360133824700) (lf 945846088681275428) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88520954912905) (lf 6715371531134182948888) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550600218) (lf 945832893937762316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 1099008064269221996) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 891816085010481208) (lf 3244301) (lf 3244301))) (node (node (lf 1826967) (lf 9298023790048298139676) (lf 1826967) (lf 1826967)) (node (lf 12027736550504384708614) (lf 122606553006116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175177963) (lf 1062926485121597452) (lf 16175177963) (lf 16175177963)) (node (lf 3244363) (lf 1098981670956892220) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9597689991) (lf 1116999920173121560) (lf 9597689991) (lf 9597689991)) (node (lf 3959808043) (lf 8265006138411358617658) (lf 3959808043) (lf 3959808043)) (node (lf 981902380672499858) (lf 134153237332024) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259515448) (lf 9003001981259928535060) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10738581644) (lf 927848738507571264) (lf 10738581644) (lf 10738581644)) (node (lf 8929061901273685835922) (lf 1004392885984198664) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389402717) (lf 1098989367538212938) (lf 8389402717) (lf 8389402717)) (node (lf 2056415) (lf 972880884745601062) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 9150422813661565763608) (lf 14698127515) (lf 14698127515)) (node (lf 4362575901) (lf 860278798225293332) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 6936741458422261956616) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 990900775847247928) (lf 3490079) (lf 3490079))) (node (node (lf 12953329817) (lf 6862972514117985091624) (lf 12953329817) (lf 12953329817)) (node (lf 14497120392) (lf 1098983323445657636) (lf 14497120392) (lf 14497120392)) (node (lf 16040911055) (lf 1098997065730392076) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 1062957271447371844) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548869) (lf 3211625) (lf 1098997069622706246) (lf 548869)) (node (lf 30239724216359) (lf 8855364989270316662824) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906611403) (lf 105014501376038) (lf 15906611403) (lf 15906611403)) (node (lf 7718199347) (lf 891794094777892884) (lf 7718199347) (lf 7718199347))) (node (node (lf 11342520453) (lf 878297596123529256) (lf 11342520453) (lf 11342520453)) (node (lf 303117) (lf 8265123235300205346880) (lf 303117) (lf 303117)) (node (lf 12618104422856248672278) (lf 945863680263340100) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250203) (lf 891802890870915108) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182728842672787832836) (lf 1008923975214694486) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 1098983321566609416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 1098993770618060882) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 7453331375972059414570) (lf 17249050865) (lf 17249050865))) (node (node (lf 6936696433977169445004) (lf 9150593950447406153752) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564855) (lf 118757188689940) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 1062924286098538504) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 1098999263142838328) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3539321) (lf 1098999263142838352) (lf 1597587)) (node (lf 2751782949) (lf 8855364992568851546158) (lf 2751782949) (lf 2751782949)) (node (lf 44535523139599) (lf 122606955855914) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104933028083) (lf 7305793440084505690132) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476787339) (lf 927848737299611694) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 8855419053356566134862) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709622509721) (lf 1004413780866187334) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304224719085) (lf 9002857874867945439268) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159251) (lf 1135039060579942512) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023593) (lf 122604942196748) (lf 66524816023593) (lf 66524816023593)) (node (lf 843877) (lf 122610311299164) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 9003001993354556440618) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 8855256896282189807644) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 122606552809508) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 972868788372684812) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 8707773033276978577468) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 878287699444989976) (lf 13221568645) (lf 13221568645)) (node (lf 3825541129) (lf 8855301946572114755638) (lf 3825541129) (lf 3825541129)) (node (lf 184724396580942) (lf 107764957872184) (lf 184724396580942) (lf 184724396580942)) (node (lf 16712130743) (lf 81370840432660) (lf 16712130743) (lf 16712130743))) (node (node (lf 1171595) (lf 1080971125167358006) (lf 1171595) (lf 1171595)) (node (lf 11289920813158002606098) (lf 9298167939321234718810) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675210) (lf 945866978798223434) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 1098997067341004836) (lf 1056863) (lf 1056863))) (node (node (lf 972865490711134356) (lf 7084333434206809341976) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 7010609527555859234970) (lf 122610043158540) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925315) (lf 666607515399782408) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 990895278289027128) (lf 3375385) (lf 3375385))) (node (node (lf 1318945) (lf 8855364982673246896156) (lf 1318945) (lf 1318945)) (node (lf 14430036103) (lf 118758262169636) (lf 14430036103) (lf 14430036103)) (node (lf 16980484325) (lf 846753701128798220) (lf 16980484325) (lf 16980484325)) (node (lf 3457359) (lf 972886384317087812) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208351879) (lf 878301993364799516) (lf 11208351879) (lf 11208351879)) (node (lf 837765199679471754) (lf 8265069188806141919290) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241804357) (lf 891816086688284732) (lf 6241804357) (lf 6241804357)) (node (lf 140754200477940) (lf 6936723459416915230756) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3422724115) (lf 1008911880586788928) (lf 3422724115) (lf 3422724115)) (node (lf 12013838485) (lf 105012487716872) (lf 12013838485) (lf 12013838485)) (node (lf 12839492374438441861148) (lf 122610311200848) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023615) (lf 7748515307749944885286) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 8265006119719660945432) (lf 14698111115) (lf 14698111115)) (node (lf 12953559227) (lf 860285395295158292) (lf 12953559227) (lf 12953559227)) (node (lf 16443613413) (lf 118756383064072) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 1062960569982206008) (lf 3260709) (lf 3260709))) (node (node (lf 15101075617) (lf 8855220874082240544808) (lf 15101075617) (lf 15101075617)) (node (lf 58829174300683) (lf 860285396503117862) (lf 58829174300683) (lf 58829174300683)) (node (lf 1974385) (lf 972867689397911572) (lf 1974385) (lf 1974385)) (node (lf 3490139) (lf 945863680867319876) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 972892981789605962) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 9150666016837537234984) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832672909) (lf 1098983323579875366) (lf 14832672909) (lf 14832672909)) (node (lf 16443662515) (lf 118757188370452) (lf 16443662515) (lf 16443662515))) (node (node (lf 11342651529) (lf 878307491728326696) (lf 11342651529) (lf 11342651529)) (node (lf 892941) (lf 8855446067257749012544) (lf 892941) (lf 892941)) (node (lf 135804250415303) (lf 990899676537126980) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732019261) (lf 118758262112292) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10268876933) (lf 1135024766928781398) (lf 10268876933) (lf 10268876933)) (node (lf 855784546461073558) (lf 666609717040283660) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827023) (lf 120960775348316) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 846770195413827626) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117414155484147122316) (lf 6420223628153316507676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288241696) (lf 81370840555540) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860044900) (lf 1062924286098735112) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277113) (lf 7305793462074738245692) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1098997070428012626) (lf 1409359877)) (node (lf 3825541159) (lf 8855446057362144362542) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644900102929465358) (lf 105015306289202) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980582645) (lf 972885281584218132) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624500363) (lf 1080959579020197934) (lf 13624500363) (lf 13624500363)) (node (lf 532527) (lf 9150593980134220103758) (lf 532527) (lf 532527)) (node (lf 15101272217) (lf 118760544133190) (lf 15101272217) (lf 15101272217)) (node (lf 139104664527069) (lf 8707755005684329529380) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429905047) (lf 7084252369413516525592) (lf 14429905047) (lf 14429905047)) (node (lf 11511308769138242404392) (lf 1004410478438940684) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 942187) (lf 1098999268176199772) (lf 942187) (lf 942187)) (node (lf 3383707) (lf 972885283597484082) (lf 3383707) (lf 3383707))) (node (node (lf 1564833) (lf 8264979100320919928860) (lf 1564833) (lf 1564833)) (node (lf 1876165) (lf 1004410480049553444) (lf 1876165) (lf 1876165)) (node (lf 16846250155) (lf 765688907835981836) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 9002956967253887303740) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 878304192119652376) (lf 11074183301) (lf 11074183301)) (node (lf 92919941079177) (lf 8043708257722201391158) (lf 92919941079177) (lf 92919941079177)) (node (lf 6107619411) (lf 115461539381304) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 8117513229723985657876) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 878307492936286266) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 9298276037806919712880) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956382669815962) (lf 990902975072010314) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 6936741474914936373286) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269787) (lf 9150368770466037219352) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 122604942589964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1597603) (lf 6936714436824497684488) (lf 1597603) (lf 1597603)) (node (lf 3522841) (lf 107757508788280) (lf 3522841) (lf 3522841))) (node (node (lf 4362346521) (lf 8265123215508996046876) (lf 4362346521) (lf 4362346521)) (node (lf 13356277897) (lf 990896932388569124) (lf 13356277897) (lf 13356277897)) (node (lf 7584210991) (lf 972885281047347212) (lf 7584210991) (lf 7584210991)) (node (lf 3260753) (lf 7748542345840383574084) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13356032135) (lf 864780749122306076) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 9298167921729048674362) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5570600981) (lf 118760075132988) (lf 5570600981) (lf 5570600981)) (node (lf 2056315) (lf 765702100364902436) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 1116999922857476160) (lf 12013707411) (lf 12013707411)) (node (lf 16443220133) (lf 1004411577682149384) (lf 16443220133) (lf 16443220133)) (node (lf 16980353243) (lf 134155384815696) (lf 16980353243) (lf 16980353243)) (node (lf 2105473) (lf 972892979373686822) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 7896134288639582126104) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 860290892853379092) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443547813) (lf 7231970428395444469768) (lf 16443547813) (lf 16443547813)) (node (lf 3211559) (lf 6979977272) (lf 3211559) (lf 3211559))) (node (node (lf 417827) (lf 8855256902879259574312) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 860290894061338662) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584194641) (lf 7231871355800711905300) (lf 7584194641) (lf 7584194641)) (node (lf 3408225) (lf 1062968272469459012) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 9003002010946742485066) (lf 1335429)) (node (lf 100616656707719) (lf 9150404811357684154414) (lf 100616656707719) (lf 100616656707719)) (node (lf 120959836651660) (lf 1004410480452206634) (lf 120959836651660) (lf 120959836651660)) (node (lf 9224480056519836713138) (lf 1098959680723943444) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1138699) (lf 1008913530189774888) (lf 1138699) (lf 1138699)) (node (lf 7315365901) (lf 9298239982621621616704) (lf 7315365901) (lf 7315365901)) (node (lf 135804116066455) (lf 122608700686404) (lf 135804116066455) (lf 135804116066455)) (node (lf 68726792364093) (lf 7305757420083579682852) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691192343) (lf 1135026965952036954) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 1004392886252634124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 129756869156972) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248821441) (lf 8707746001783609655338) (lf 17248821441) (lf 17248821441))) (node (node (lf 270351) (lf 7084333436405832597532) (lf 270351) (lf 270351)) (node (lf 140750441922720) (lf 1098959680724262932) (lf 140750441922720) (lf 140750441922720)) (node (lf 13282196226605860028456) (lf 7231862344203410636812) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3506491) (lf 8117450201319434911804) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 129756868477032) (lf 2483134469)) (node (lf 57728185999399) (lf 9298276001523035996206) (lf 57728185999399) (lf 57728185999399)) (node (lf 113813078204559) (lf 118760075051058) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147507) (lf 8117459186528457113620) (lf 8121147507) (lf 8121147507))) (node (node (lf 1155211) (lf 1135014320159031342) (lf 1155211) (lf 1155211)) (node (lf 532521) (lf 8855419057754612645974) (lf 532521) (lf 532521)) (node (lf 1794139) (lf 108858631249990) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131228) (lf 118758262308900) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330428900450345598996) (lf 8855139800492854706200) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064487979) (lf 909804096918732812) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 129757338239080) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 1098997068280528946) (lf 3260681) (lf 3260681))) (node (node (lf 1564827) (lf 8043645193033766928412) (lf 1564827) (lf 1564827)) (node (lf 56630687883271) (lf 909832139095752740) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584194661) (lf 9002776796880513089548) (lf 7584194661) (lf 7584194661)) (node (lf 3293511) (lf 990895279094595644) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 963877532842246168) (lf 1105927) (lf 1105927)) (node (lf 92919873962120) (lf 8855446061760190873654) (lf 92919873962120) (lf 92919873962120)) (node (lf 120410953375891) (lf 120959097602104) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440295481) (lf 1062968269248233492) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10805682313) (lf 1008913531397734458) (lf 10805682313) (lf 10805682313)) (node (lf 102816619585683) (lf 630578720997998600) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555816989) (lf 1062960575552520266) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 882796790993584166) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 8855256894083166552088) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 1098955282677751820) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 9002749773083725561864) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 107759119401016) (lf 3522845) (lf 3522845))) (node (node (lf 1319069) (lf 9298167905236374257692) (lf 1319069) (lf 1319069)) (node (lf 118760544960648) (lf 122606553202724) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175194319) (lf 1062926485121794060) (lf 16175194319) (lf 16175194319)) (node (lf 3227987) (lf 945863679390908484) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9740061028098481635332) (lf 963877533110681628) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 892971) (lf 8043708263219759530048) (lf 892971) (lf 892971)) (node (lf 7852498965) (lf 1098983325056270396) (lf 7852498965) (lf 7852498965)) (node (lf 8389615675) (lf 972870989006585892) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 981897981551394894) (lf 12013756563) (lf 12013756563)) (node (lf 134153036513444) (lf 945860934235734024) (lf 134153036513444) (lf 134153036513444)) (node (lf 15101304989) (lf 990907379560972370) (lf 15101304989) (lf 15101304989)) (node (lf 8658067521) (lf 1098997067475222566) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280076) (lf 8043744270026546003992) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 1004410478975811604) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 8707709954294892953608) (lf 7449944167) (lf 7449944167)) (node (lf 3309873) (lf 115455700910136) (lf 3309873) (lf 3309873))) (node (node (lf 1466531) (lf 7600923341861002149928) (lf 1466531) (lf 1466531)) (node (lf 13893197963) (lf 1004411579695415334) (lf 13893197963) (lf 13893197963)) (node (lf 140753663541484) (lf 9002758786880050085908) (lf 140753663541484) (lf 140753663541484)) (node (lf 3514795) (lf 1062957271447568452) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 972892981521170502) (lf 90117)) (node (lf 15369281669) (lf 9150449844055423057960) (lf 15369281669) (lf 15369281669)) (node (lf 14832722117) (lf 118760074952742) (lf 14832722117) (lf 14832722117)) (node (lf 1990771) (lf 8707664924895688933396) (lf 1990771) (lf 1990771))) (node (node (lf 1122439) (lf 1116999920441557020) (lf 1122439) (lf 1122439)) (node (lf 7315365931) (lf 8043744292016778559552) (lf 7315365931) (lf 7315365931)) (node (lf 1531287651154952212) (lf 1004413780731969604) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 16980598971) (lf 972875387053162532) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677893651) (lf 1117005970372755534) (lf 1677893651) (lf 1677893651)) (node (lf 31339772796967) (lf 74773770788872) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 1062964968028889170) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 1062942977796014122) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572181645) (lf 9150566928849641881624) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 122605479264276) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 8117477194329896861704) (lf 16040911015) (lf 16040911015)) (node (lf 3309875) (lf 134154915053624) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1204363) (lf 3424633) (lf 129756868477008) (lf 1204363)) (node (lf 8486322021408760414342) (lf 8855301942174068244526) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 990896932791222314) (lf 1695823) (lf 1695823)) (node (lf 8121131109) (lf 846758100785922068) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403029131) (lf 878304193596047406) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 9150548944137946316878) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 1098986069003329604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792886373586534460) (lf 8117414159328276348964) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10268893319) (lf 1135030262339436640) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136297) (lf 860285394758287372) (lf 66524279136297) (lf 66524279136297)) (node (lf 1013431976714764448) (lf 134155385634932) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3219847) (lf 118758665158698) (lf 3219847) (lf 3219847))) (node (node (lf 778267) (lf 9297942725255005323292) (lf 778267) (lf 778267)) (node (lf 680003) (lf 860285396368900132) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 738667311682322444) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 8707755018878469062716) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 31338833158153) (lf 7600923349557583544374) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092016033906830) (lf 1098983324385181746) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130803) (lf 945837291111841812) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537246853) (lf 963877534855512118) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 9298167937122211463254) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 1098987168514752575) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872510601273245884) (lf 8707809048879858073636) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 119307280490633) (lf 7084306412609045069848) (lf 119307280490633) (lf 119307280490633)) (node (lf 103916399648939) (lf 1004418175020449804) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892547) (lf 1099008059235991647) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 909830483788398648) (lf 3178773) (lf 3178773))) (node (node (lf 1564815) (lf 7896134290838605381660) (lf 1564815) (lf 1564815)) (node (lf 14430101703) (lf 945860936114782244) (lf 14430101703) (lf 14430101703)) (node (lf 139104396091621) (lf 7231970430594467725324) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293515) (lf 9003074060844199149628) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10134560903) (lf 1135014318682636312) (lf 10134560903) (lf 10134560903)) (node (lf 102816082649227) (lf 8855301948771138011194) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089988771729391762) (lf 134148203995192) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872528070710259417144) (lf 1062930883168501780) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10738581640) (lf 963877535526600768) (lf 10738581640) (lf 10738581640)) (node (lf 12685041829) (lf 860278797419986952) (lf 12685041829) (lf 12685041829)) (node (lf 6510321693) (lf 1099000918181838922) (lf 6510321693) (lf 6510321693)) (node (lf 2056383) (lf 8117414160427787976742) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 7600923333064909127704) (lf 12550627475) (lf 12550627475)) (node (lf 8389140541) (lf 1004393986301149204) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 8707628889501600137224) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 1062958370958917688) (lf 3522847) (lf 3522847))) (node (node (lf 15100813465) (lf 7084333443002902364200) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 1098968476817285156) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 1062926485121990668) (lf 16040911023) (lf 16040911023)) (node (lf 3490135) (lf 1098986069003206724) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 90119) (lf 3228009) (lf 9003002008747719229510) (lf 90119)) (node (lf 88858040197222780681601030) (lf 8855401018067335692328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832722061) (lf 122606687420454) (lf 14832722061) (lf 14832722061)) (node (lf 16577896691) (lf 909808493555810324) (lf 16577896691) (lf 16577896691))) (node (node (lf 1122437) (lf 878301994170105896) (lf 1122437) (lf 1122437)) (node (lf 892965) (lf 8855419045659984740416) (lf 892965) (lf 892965)) (node (lf 12618104422856248573974) (lf 1004418178778546244) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250171) (lf 909817289648832548) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876947) (lf 1008923977362178134) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 1098953083654496264) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843423) (lf 1098993765584724050) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 846770193803214890) (lf 17249050849) (lf 17249050849))) (node (node (lf 8117288054694580748428) (lf 9298167903037351002136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564847) (lf 990873288258060308) (lf 1564847) (lf 1564847)) (node (lf 66528037642343) (lf 9002956938666584981512) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506487) (lf 129749620686904) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 1099008059235991632) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 8265105211006091182126) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028331806791) (lf 1062954526829281322) (lf 61028331806791) (lf 61028331806791)) (node (lf 16712114419) (lf 7453367392674450538516) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624270987) (lf 963877534318641198) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 9150566958536455831630) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711885015) (lf 122608834707526) (lf 16711885015) (lf 16711885015)) (node (lf 141304224719069) (lf 972885282657959972) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642899) (lf 1135043458626453624) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023577) (lf 1004406080392364044) (lf 66524816023577) (lf 66524816023577)) (node (lf 942181) (lf 1062970471157170268) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 1062942977796407338) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 9150404801462079504412) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 860290893927120932) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 8707610877302113878028) (lf 15906726059) (lf 15906726059)) (node (lf 3195205) (lf 9002920938456868274236) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 878294296514854936) (lf 10000375941) (lf 10000375941)) (node (lf 7046897705) (lf 9150449851752004452406) (lf 7046897705) (lf 7046897705)) (node (lf 184725470322766) (lf 122608700391480) (lf 184725470322766) (lf 184725470322766)) (node (lf 16577880279) (lf 1062930883168305172) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171591) (lf 1116999922186387510) (lf 1171591) (lf 1171591)) (node (lf 11289920815357025861650) (lf 9298239996915272777818) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191345281055680184474) (lf 1004418179181199434) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 8707854084876131860516) (lf 1007735) (lf 1007735))) (node (node (lf 972861642219094152) (lf 8043564126041450856472) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227824150620029098) (lf 990868890211549196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925283) (lf 8117233999950018412552) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 103361072824376) (lf 3408153) (lf 3408153))) (node (node (lf 2214830105) (lf 9150512887853136592924) (lf 2214830105) (lf 2214830105)) (node (lf 15503777927) (lf 118760074936356) (lf 15503777927) (lf 15503777927)) (node (lf 1135039063399416036) (lf 972880883000770572) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178833) (lf 8117459212916736180292) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355835527) (lf 837759151358033948) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064422562) (lf 8043744288718243676218) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7852499027) (lf 1004411581171810364) (lf 7852499027) (lf 7852499027)) (node (lf 136905708437720) (lf 972868789983297572) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5570453523) (lf 1008913531800387648) (lf 5570453523) (lf 5570453523)) (node (lf 16443138213) (lf 882780300131205128) (lf 16443138213) (lf 16443138213)) (node (lf 15101305051) (lf 14966128720) (lf 15101305051) (lf 15101305051)) (node (lf 1958111) (lf 972885282792177702) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 8855301930079440338968) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472891) (lf 1004400583371014164) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676933) (lf 990866690986672136) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 1098989367538040888) (lf 3309861) (lf 3309861))) (node (node (lf 303139) (lf 9150368779262130241576) (lf 303139) (lf 303139)) (node (lf 12175328519692063694914) (lf 1004400584578973734) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211049) (lf 8707601874500905631764) (lf 7584211049) (lf 7584211049)) (node (lf 3277149) (lf 9002956971651933814852) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 8117513259410799607882) (lf 1106053)) (node (lf 100617059377319) (lf 9298239969427482083368) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906414733) (lf 1099000915765919782) (lf 15906414733) (lf 15906414733)) (node (lf 16577880275) (lf 990873288056438804) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253513) (lf 927848736896958504) (lf 1253513) (lf 1253513)) (node (lf 4093943821) (lf 9150593972437638709312) (lf 4093943821) (lf 4093943821)) (node (lf 119311441649815) (lf 1004423676336767044) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366109) (lf 90166933258276) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537312389) (lf 1008926176385433690) (lf 10537312389) (lf 10537312389)) (node (lf 1107989974220161190) (lf 1004384090159480844) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843297) (lf 122610312216668) (lf 1843297) (lf 1843297)) (node (lf 17249018049) (lf 8707709972986590625834) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414157133615890572) (lf 7084306414808068325404) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115624304800) (lf 122605479460884) (lf 106115624304800) (lf 106115624304800)) (node (lf 13282160193960349040680) (lf 6272631652368769122316) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326265) (lf 882808886426894396) (lf 3326265) (lf 3326265)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 9003002015344788996178) (lf 2483101701)) (node (lf 2751782921) (lf 9298167915131978907694) (lf 2751782921) (lf 2751782921)) (node (lf 100949364644900102929432590) (lf 882810542271004722) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712114405) (lf 882786897804951572) (lf 16712114405) (lf 16712114405))) (node (node (lf 1155085) (lf 1080971124630487086) (lf 1155085) (lf 1155085)) (node (lf 925743) (lf 9298167932724164952142) (lf 925743) (lf 925743)) (node (lf 136904298930329) (lf 122610043633734) (lf 136904298930329) (lf 136904298930329)) (node (lf 139104664527037) (lf 9002902910864219226148) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1253401) (lf 7600761203478323494936) (lf 1253401) (lf 1253401)) (node (lf 11511308765289750265880) (lf 891817738975625228) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 106994141370981130044981282) (lf 1099000919389798492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 945853783786258482) (lf 3178761) (lf 3178761))) (node (node (lf 1826977) (lf 8855274910680699322396) (lf 1826977) (lf 1826977)) (node (lf 1613957) (lf 891817740586237988) (lf 1613957) (lf 1613957)) (node (lf 15772246187) (lf 972870987395973132) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 118759873118268) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 878307490654584856) (lf 13221666949) (lf 13221666949)) (node (lf 92919873962120) (lf 8265069186607118663734) (lf 92919873962120) (lf 92919873962120)) (node (lf 7718232147) (lf 122609640030264) (lf 7718232147) (lf 7718232147)) (node (lf 16577650871) (lf 9002956945263654748180) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 927848738104918074) (lf 11745222791) (lf 11745222791)) (node (lf 12550824083) (lf 120959097626716) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 1004423676739420234) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 972870989140803622) (lf 2105595) (lf 2105595))) (node (node (lf 3959660571) (lf 6863008534118911098904) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 1062926485121916940) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 972867688592605192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 945863679390810168) (lf 3375389) (lf 3375389))) (node (node (lf 6509830169) (lf 8855419025868775440412) (lf 6509830169) (lf 6509830169)) (node (lf 14564253833) (lf 990882084351082532) (lf 14564253833) (lf 14564253833)) (node (lf 7449731119) (lf 8707745985290935238668) (lf 7449731119) (lf 7449731119)) (node (lf 3293521) (lf 972888583340376132) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1122313) (lf 864776894858919964) (lf 1122313) (lf 1122313)) (node (lf 352293) (lf 9298239979323086733370) (lf 352293) (lf 352293)) (node (lf 7852417045) (lf 1004423675799896124) (lf 7852417045) (lf 7852417045)) (node (lf 8389615731) (lf 6936741473815424745508) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161191059) (lf 1135012670153392192) (lf 14161191059) (lf 14161191059)) (node (lf 16443220117) (lf 909801897895477256) (lf 16443220117) (lf 16443220117)) (node (lf 14832853149) (lf 118761350226002) (lf 14832853149) (lf 14832853149)) (node (lf 8658067577) (lf 9002956955159259398182) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569869) (lf 8043708241229526974488) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559197) (lf 1004406080929234964) (lf 12953559197) (lf 12953559197)) (node (lf 15369543845) (lf 846751502105542664) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 129749620490296) (lf 3326247) (lf 3326247))) (node (node (lf 1351843) (lf 9150404808059149271080) (lf 1351843) (lf 1351843)) (node (lf 99740291233317385788735498) (lf 882810541465698342) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584161873) (lf 7748380189865518874644) (lf 7584161873) (lf 7584161873)) (node (lf 3440993) (lf 1098997069488488516) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 990907372917112912) (lf 1597573)) (node (lf 127005875314855) (lf 7084387489496965791790) (lf 127005875314855) (lf 127005875314855)) (node (lf 129755929673868) (lf 1004411579963850794) (lf 129755929673868) (lf 129755929673868)) (node (lf 2007157) (lf 7305757411287486660628) (lf 2007157) (lf 2007157))) (node (node (lf 2885787659) (lf 1080956280485314600) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 9298276011418640646208) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571270) (lf 1062957277017636932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419804) (lf 7453331372673524531236) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838675991) (lf 1080987066810892384) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558569) (lf 860278797688422412) (lf 35737953558569) (lf 35737953558569)) (node (lf 106390194929471084095471648) (lf 129756868477023) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9482761497348356702400) (lf 9002893906963499352106) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 516129) (lf 8043564128240474112028) (lf 516129) (lf 516129)) (node (lf 1597507) (lf 1099000914557960212) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 7305649320498383061004) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 882808888037507132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 134154915053672) (lf 4630618117)) (node (lf 57727112241161) (lf 7084387493895012302902) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998051014) (lf 990896933328093234) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147495) (lf 9002902902068126203924) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537246859) (lf 878304194132918326) (lf 10537246859) (lf 10537246859)) (node (lf 925737) (lf 9150566962934502342742) (lf 925737) (lf 925737)) (node (lf 51133398278219) (lf 122608834904134) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131196) (lf 90166933454884) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10330428900450345598984) (lf 9150287705672744402968) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064487963) (lf 1004413776973873164) (lf 33539064487963) (lf 33539064487963)) (node (lf 1876163) (lf 134153237332072) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 990889781536456754) (lf 3293449) (lf 3293449))) (node (node (lf 1826971) (lf 8265006121918684200988) (lf 1826971) (lf 1826971)) (node (lf 12027736550504854511682) (lf 909817291058266148) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8389533805) (lf 972875385442549772) (lf 8389533805) (lf 8389533805)) (node (lf 3342663) (lf 8707854098070271393852) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 981891931351760920) (lf 2617319431) (lf 2617319431)) (node (lf 11342758024) (lf 9150666024534118629430) (lf 11342758024) (lf 11342758024)) (node (lf 133605092909203) (lf 122610311200824) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077753) (lf 1098997066267262996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 87970460827784) (lf 1080971125435793466) (lf 87970460827784) (lf 87970460827784)) (node (lf 133603213631667) (lf 1004379691844468744) (lf 133603213631667) (lf 133603213631667)) (node (lf 8389369947) (lf 1062960569982378058) (lf 8389369947) (lf 8389369947)) (node (lf 2105535) (lf 118758396330022) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 9150404799263056248856) (lf 10537361555) (lf 10537361555)) (node (lf 4094124061) (lf 1099000914021089292) (lf 4094124061) (lf 4094124061)) (node (lf 7047258181) (lf 747672308692598792) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 1062957271447273528) (lf 3359007) (lf 3359007))) (node (node (lf 12953329821) (lf 9150666010240467468316) (lf 12953329821) (lf 12953329821)) (node (lf 13289160840) (lf 1062954526426628132) (lf 13289160840) (lf 13289160840)) (node (lf 16175194287) (lf 9002956940865608237068) (lf 16175194287) (lf 16175194287)) (node (lf 3424597) (lf 118760409792580) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1188972293469052934) (lf 981891931620196380) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 4093992997) (lf 8265069192104676802624) (lf 4093992997) (lf 4093992997)) (node (lf 7852302357) (lf 1099000917242314812) (lf 7852302357) (lf 7852302357)) (node (lf 8255135803) (lf 765702103586127908) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161240211) (lf 1008919577168183374) (lf 14161240211) (lf 14161240211)) (node (lf 134153036513428) (lf 1004418174752014344) (lf 134153036513428) (lf 134153036513428)) (node (lf 139103322218653) (lf 990907373118521426) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034801) (lf 1062940778773151782) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663780156267462668) (lf 8265105198911463276568) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1135012671898730652) (lf 891794096455729172) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274567) (lf 9002857859474782650376) (lf 7047274567) (lf 7047274567)) (node (lf 3326257) (lf 1098993765584617528) (lf 3326257) (lf 3326257))) (node (node (lf 1351717) (lf 7896071247040891846696) (lf 1351717) (lf 1351717)) (node (lf 15772377291) (lf 1004413778718703654) (lf 15772377291) (lf 15772377291)) (node (lf 16175186156) (lf 972870987932844052) (lf 16175186156) (lf 16175186156)) (node (lf 3539297) (lf 7748542346939895201862) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 8117513257211776352326) (lf 155653)) (node (lf 1026913085091496068) (lf 9298023796645367906344) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15906463941) (lf 122610043371558) (lf 15906463941) (lf 15906463941)) (node (lf 7852679251) (lf 846758097833099284) (lf 7852679251) (lf 7852679251))) (node (node (lf 92919001325703) (lf 1135014318951071772) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315218445) (lf 8265105220901695832128) (lf 7315218445) (lf 7315218445)) (node (lf 1761367) (lf 107764957970500) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 846766893926121508) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946361877) (lf 1135020368882270286) (lf 1946361877) (lf 1946361877)) (node (lf 31339772796951) (lf 122604674154504) (lf 31339772796951) (lf 31339772796951)) (node (lf 778331) (lf 1062972121699680338) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 7231970447087142141994) (lf 8657838145) (lf 8657838145))) (node (node (lf 121508719730837) (lf 9298140881439586730008) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581247) (lf 1004418175557320724) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 990866690986868744) (lf 16577781959) (lf 16577781959)) (node (lf 3326259) (lf 120953259130936) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597579) (lf 3449251) (lf 134154915053648) (lf 1597579)) (node (lf 8486322024707295297670) (lf 9150449847353957941294) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523139655) (lf 1004423674591936554) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389566565) (lf 8707709960891962720276) (lf 8389566565) (lf 8389566565))) (node (node (lf 11476770955) (lf 864786796906020910) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 9298122896727891165262) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101272279) (lf 1099000917779185732) (lf 15101272279) (lf 15101272279)) (node (lf 139105067180221) (lf 846766896878944292) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12282175639) (lf 1135030264486920288) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136281) (lf 1004400582834143244) (lf 66524279136281) (lf 66524279136281)) (node (lf 1153045214564941984) (lf 120959097700444) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227907) (lf 1062968270724628522) (lf 3227907) (lf 3227907))) (node (node (lf 188431) (lf 6863008536317934354460) (lf 188431) (lf 188431)) (node (lf 1614019) (lf 1004400584444756004) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 8707601870102859120652) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 9002902924058358759484) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999397) (lf 8043645207327418089526) (lf 57728185999397) (lf 57728185999397)) (node (lf 62128917192783) (lf 1098976173398679602) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130791) (lf 118757188567060) (lf 16712130791) (lf 16712130791))) (node (node (lf 1171471) (lf 981891933365026870) (lf 1171471) (lf 1171471)) (node (lf 11289668611578869858322) (lf 8855446081551400173658) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510733439179) (lf 1098987168514957382) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056891) (lf 118758262505508) (lf 1056891) (lf 1056891))) (node (node (lf 720660063086346376) (lf 8855193843688383250456) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103916399583387) (lf 118760074739724) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892515) (lf 1099008066416705644) (lf 1892515) (lf 1892515)) (node (lf 3195157) (lf 103359462211640) (lf 3195157) (lf 3195157))) (node (node (lf 1826959) (lf 8043708243428550230044) (lf 1826959) (lf 1826959)) (node (lf 13893165191) (lf 945846088077295652) (lf 13893165191) (lf 13893165191)) (node (lf 16175177957) (lf 7305757406889440149516) (lf 16175177957) (lf 16175177957)) (node (lf 3359055) (lf 891820483728162884) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208302727) (lf 878294296783290396) (lf 11208302727) (lf 11208302727)) (node (lf 129205167055019) (lf 9150449853951027707962) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089990970752647314) (lf 882810542942093372) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956283609) (lf 1098959680724336660) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10738565256) (lf 981890282822516800) (lf 10738565256) (lf 10738565256)) (node (lf 12685041813) (lf 1004393985495842824) (lf 12685041813) (lf 12685041813)) (node (lf 68725987057693) (lf 122609640030288) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 846767996390572070) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 7896071238244798824472) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 860280997248581652) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 846751500763332616) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 118760812396600) (lf 3178789) (lf 3178789))) (node (node (lf 1581217) (lf 7600842277067709333544) (lf 1581217) (lf 1581217)) (node (lf 58829979639883) (lf 1099000915631702052) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040714415) (lf 738671706507608084) (lf 16040714415) (lf 16040714415)) (node (lf 3359067) (lf 972892981386952772) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155655) (lf 3309929) (lf 945866977925791818) (lf 155655)) (node (lf 88859811120685952419553314) (lf 8855419032465845207080) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15906463885) (lf 1062954526560845862) (lf 15906463885) (lf 15906463885)) (node (lf 16846332147) (lf 81369229623316) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268778629) (lf 878304193193394216) (lf 10268778629) (lf 10268778629)) (node (lf 499725) (lf 9150566950839874437184) (lf 499725) (lf 499725)) (node (lf 119311441748167) (lf 118760409915460) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 90165322645540) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312403) (lf 1080981571400237142) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730988573316399126) (lf 1099000913752653832) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827035) (lf 1099000918718709842) (lf 1827035) (lf 1827035)) (node (lf 17249050817) (lf 972880885014036522) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414157133615939732) (lf 9150666008041444212760) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581121) (lf 1004423673115541524) (lf 1581121) (lf 1581121)) (node (lf 66528037642341) (lf 118756383457288) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178809) (lf 134148204068920) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1089541) (lf 3219847) (lf 990910679370924114) (lf 1089541)) (node (lf 22542605918217) (lf 8265123225404600696878) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556295) (lf 1098983323848310826) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980549875) (lf 882786896194338836) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476885643) (lf 981891932828155950) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664227982) (lf 9298140911126400680014) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564384921) (lf 945864779774967878) (lf 14564384921) (lf 14564384921)) (node (lf 141304224653501) (lf 882795693897973796) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12282159239) (lf 6420169582758764707864) (lf 12282159239) (lf 12282159239)) (node (lf 66524279021593) (lf 882810539720867852) (lf 66524279021593) (lf 66524279021593)) (node (lf 876647) (lf 1062970465587028060) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 972880885550907442) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 7084387479601361141788) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 882810541331480612) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 765688906225369100) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 103361072988220) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 878297595049787416) (lf 11074117765) (lf 11074117765)) (node (lf 7046766601) (lf 9298023804341949300790) (lf 7046766601) (lf 7046766601)) (node (lf 184725470445649) (lf 122608834625592) (lf 184725470445649) (lf 184725470445649)) (node (lf 16577880247) (lf 1098959680724140052) (lf 16577880247) (lf 16577880247))) (node (node (lf 1433743) (lf 1135014320695902262) (lf 1433743) (lf 1433743)) (node (lf 12550856883) (lf 9150666047623862812768) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675162) (lf 118760812568650) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007711) (lf 1062939679261524004) (lf 1007711) (lf 1007711))) (node (node (lf 972865490711134344) (lf 8264925054926368129048) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 9224227824150620029082) (lf 1004423672578670604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 6125057697579801018376) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 1062952873400696888) (lf 3424537) (lf 3424537))) (node (node (lf 4362346525) (lf 8043744272225569259548) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 118758262431780) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 846753702739410956) (lf 1957999) (lf 1957999)) (node (lf 3211601) (lf 9002902928456405270596) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208417415) (lf 878304192388087836) (lf 11208417415) (lf 11208417415)) (node (lf 1053937981793255562) (lf 8265105217603160948794) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6241804309) (lf 945860937725395004) (lf 6241804309) (lf 6241804309)) (node (lf 140754200477912) (lf 747687705076613156) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10134659219) (lf 1080969474624847936) (lf 10134659219) (lf 10134659219)) (node (lf 16443138197) (lf 1004410478170505224) (lf 16443138197) (lf 16443138197)) (node (lf 139103322218715) (lf 129755190755408) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958079) (lf 1062940778772955174) (lf 1958079) (lf 1958079))) (node (node (lf 1286173) (lf 9150449835259330035736) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 105013293023252) (lf 12685107357) (lf 12685107357)) (node (lf 15906676901) (lf 74773770469384) (lf 15906676901) (lf 15906676901)) (node (lf 3326245) (lf 14496170040) (lf 3326245) (lf 3326245))) (node (node (lf 319523) (lf 9297942731852075089960) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 105014500982822) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129722695761) (lf 9002749779680795328532) (lf 62129722695761) (lf 62129722695761)) (node (lf 3318163) (lf 990910678431400004) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 9002956974950468698186) (lf 1138821)) (node (lf 96218610196615) (lf 7084369475098456277038) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611341) (lf 882810541734133802) (lf 15906611341) (lf 15906611341)) (node (lf 16846315731) (lf 81370840236052) (lf 16846315731) (lf 16846315731))) (node (node (lf 1384585) (lf 963877533915988008) (lf 1384585) (lf 1384585)) (node (lf 7315365925) (lf 9298167925027583557696) (lf 7315365925) (lf 7315365925)) (node (lf 135804116164807) (lf 107764958167108) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 1062939679261130788) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 702645114753925252) (lf 1080983770423492698) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1107989974220161174) (lf 860277698176778252) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12987084341976450695248) (lf 14496366687) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17248952545) (lf 9002857878166480322602) (lf 17248952545) (lf 17248952545))) (node (node (lf 270363) (lf 8855193845887406506012) (lf 270363) (lf 270363)) (node (lf 1153027620231151776) (lf 1062930883168428052) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196222757368004648) (lf 738667308461096972) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359035) (lf 7748515319844572790844) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 120960775422044) (lf 4630585349)) (node (lf 7046766631) (lf 9150666020136072118318) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644899552838074382) (lf 1004410480989077554) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135043461982863588) (lf 9002893894868871446548) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1206980094170578948) (lf 1116988376039227438) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4362461225) (lf 9150666037728258162766) (lf 4362461225) (lf 4362461225)) (node (lf 16711884953) (lf 990900776048754758) (lf 16711884953) (lf 16711884953)) (node (lf 139104664395965) (lf 972888581192892452) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 31337759285257) (lf 8043483061248158040088) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511308769138242289688) (lf 891789698409218060) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1892581) (lf 129755190755432) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 1062947375842721842) (lf 3211529) (lf 3211529))) (node (node (lf 1269911) (lf 9150422815860589019164) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 891802892548751396) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 765688909446594572) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211591) (lf 1062968271932588092) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 927848735823216664) (lf 13221798021) (lf 13221798021)) (node (lf 11342758052) (lf 8043744286519220420662) (lf 11342758052) (lf 11342758052)) (node (lf 102158438020456222074355730) (lf 14497079352) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9150697582724241866934) (lf 990910675210174484) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892968591) (lf 963877535123947578) (lf 13892968591) (lf 13892968591)) (node (lf 16308986035) (lf 12818645087) (lf 16308986035) (lf 16308986035)) (node (lf 6510321755) (lf 111057654505546) (lf 6510321755) (lf 6510321755)) (node (lf 2105591) (lf 8707628905994274553894) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 7084369463003828371480) (lf 6107144219) (lf 6107144219)) (node (lf 4362575931) (lf 1062972117002059788) (lf 4362575931) (lf 4362575931)) (node (lf 1876069) (lf 738665112659066888) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 118760409694264) (lf 3391773) (lf 3391773))) (node (node (lf 6510092321) (lf 9298140883638609985564) (lf 6510092321) (lf 6510092321)) (node (lf 14564237449) (lf 1004423674189283364) (lf 14564237449) (lf 14564237449)) (node (lf 16175194347) (lf 7748542315054057996300) (lf 16175194347) (lf 16175194347)) (node (lf 3342673) (lf 8117477227315245695044) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1188963496369373188) (lf 878307490923020316) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 499755) (lf 9298276008120105762874) (lf 499755) (lf 499755)) (node (lf 7852499013) (lf 122608163815484) (lf 7852499013) (lf 7852499013)) (node (lf 8389615723) (lf 7231889378995314442276) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013723795) (lf 1135014321366990912) (lf 12013723795) (lf 12013723795)) (node (lf 16443023509) (lf 1004413776705437704) (lf 16443023509) (lf 16443023509)) (node (lf 139103053766813) (lf 118761349439570) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 118758396723238) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127537679366701088780) (lf 8265069170114444247064) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980123837) (lf 882810540257738772) (lf 16980123837) (lf 16980123837)) (node (lf 1099008066820014244) (lf 8117414143935113560072) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359023) (lf 118761349333048) (lf 3359023) (lf 3359023))) (node (node (lf 1368227) (lf 7084387486198430908456) (lf 1368227) (lf 1368227)) (node (lf 14698537163) (lf 1004410480183771174) (lf 14698537163) (lf 14698537163)) (node (lf 111225898279995991999184976) (lf 972868788909555732) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3473761) (lf 990899677141106756) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138823) (lf 3342709) (lf 1098993765584617552) (lf 1138823)) (node (lf 100617059360903) (lf 8855274920576303972398) (lf 100617059360903) (lf 100617059360903)) (node (lf 129757137682572) (lf 945860936517435434) (lf 129757137682572) (lf 129757137682572)) (node (lf 8121131123) (lf 7453331363877431509012) (lf 8121131123) (lf 8121131123))) (node (node (lf 5033271307) (lf 1080971124227833896) (lf 5033271307) (lf 5033271307)) (node (lf 3154468903) (lf 8043744299713359953998) (lf 3154468903) (lf 3154468903)) (node (lf 8191327264458147414166) (lf 1062957271447494724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419772) (lf 846766895268331556) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838659603) (lf 1080987068958376032) (lf 5838659603) (lf 5838659603)) (node (lf 35737953558553) (lf 1004393985764278284) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450596896) (lf 129757339123820) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162371) (lf 118758664962090) (lf 3162371) (lf 3162371))) (node (node (lf 778273) (lf 8264925057125391384604) (lf 778273) (lf 778273)) (node (lf 565315) (lf 860278799299035172) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 7453223273088327909388) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 8707746011679214305340) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 1099008065946943596) (lf 2483200005)) (node (lf 3825541157) (lf 8855274924974350483510) (lf 3825541157) (lf 3825541157)) (node (lf 999912930287337614) (lf 1004423675128807474) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147479) (lf 7748542319452104507412) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246853) (lf 864791194952532022) (lf 10537246853) (lf 10537246853)) (node (lf 925761) (lf 9298140915524447191126) (lf 925761) (lf 925761)) (node (lf 67626072694859) (lf 1062958376529264710) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345000124) (lf 1062939679261327396) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10330428900450345582600) (lf 9297861658262689251352) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 67624059232307) (lf 122604942393356) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876131) (lf 134148204068959) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 9003001997752602951730) (lf 3326217) (lf 3326217))) (node (node (lf 1237135) (lf 8855301932278463594524) (lf 1237135) (lf 1237135)) (node (lf 12027664488512300269574) (lf 1004413778584485924) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788193594314408036) (lf 846753699786588172) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162443) (lf 9003002003250161090620) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764803079) (lf 1008913529116033048) (lf 4764803079) (lf 4764803079)) (node (lf 11342741640) (lf 9298239977124063477814) (lf 11342741640) (lf 11342741640)) (node (lf 133605361344659) (lf 14966128696) (lf 133605361344659) (lf 133605361344659)) (node (lf 70926621024313) (lf 990873288862040084) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 87970460827784) (lf 1116999922454822970) (lf 87970460827784) (lf 87970460827784)) (node (lf 133602945163411) (lf 1004384089891045384) (lf 133602945163411) (lf 133602945163411)) (node (lf 6241869853) (lf 1062972121162809418) (lf 6241869853) (lf 6241869853)) (node (lf 2056439) (lf 91266444886054) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 7084387477402337886232) (lf 10537361547) (lf 10537361547)) (node (lf 8389107771) (lf 860277698713649172) (lf 8389107771) (lf 8389107771)) (node (lf 7047258149) (lf 747672311913824264) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 1098986069003108408) (lf 3408159) (lf 3408159))) (node (node (lf 15100813469) (lf 9298239962830412316700) (lf 15100813469) (lf 15100813469)) (node (lf 118760544960648) (lf 1062939679261450276) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040943823) (lf 118756651892748) (lf 16040943823) (lf 16040943823)) (node (lf 3359063) (lf 990899676335702084) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1188972293469052932) (lf 1008913529384468508) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 2885984269) (lf 8855365002464456196160) (lf 2885984269) (lf 2885984269)) (node (lf 1531287651155066948) (lf 891820484734795844) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 16980599027) (lf 8707628904894762926116) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161436819) (lf 1008919579315667022) (lf 14161436819) (lf 14161436819)) (node (lf 134152365310100) (lf 118756383383560) (lf 134152365310100) (lf 134152365310100)) (node (lf 16980353181) (lf 115461539561554) (lf 16980353181) (lf 16980353181)) (node (lf 8658034785) (lf 846770192461004842) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736230924) (lf 8855401009271242670104) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 532543) (lf 1004411578487455764) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 8117450172732132589576) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 120960775323704) (lf 3162419) (lf 3162419))) (node (node (lf 10773348921001831055364) (lf 8043645199630836695080) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698504331) (lf 105014501179430) (lf 14698504331) (lf 14698504331)) (node (lf 140753663541484) (lf 9002776801278559600660) (lf 140753663541484) (lf 140753663541484)) (node (lf 3162467) (lf 9002920943954426413126) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 286725) (lf 3178857) (lf 9002956972751445442630) (lf 286725)) (node (lf 1368103) (lf 8043708250025619996712) (lf 1368103) (lf 1368103)) (node (lf 13624713357) (lf 1004423674323501094) (lf 13624713357) (lf 13624713357)) (node (lf 7852679219) (lf 882786895388934164) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268778629) (lf 783718705078321192) (lf 10268778629) (lf 10268778629)) (node (lf 499749) (lf 8855401031261475225664) (lf 499749) (lf 499749)) (node (lf 12617996332616565440534) (lf 122608700489796) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846315707) (lf 882795691481956388) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677893637) (lf 981902379597906006) (lf 1677893637) (lf 1677893637)) (node (lf 65424633258023) (lf 1062972116733624328) (lf 65424633258023) (lf 65424633258023)) (node (lf 778327) (lf 1098993765584617535) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 7305757423382114566186) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730829) (lf 8855446045267516456984) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564859) (lf 118760074805268) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 74773770665992) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 1062970465587003448) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3506553) (lf 1062970465587003472) (lf 1335443)) (node (lf 1384489) (lf 9298023799943902789678) (lf 1384489) (lf 1384489)) (node (lf 61028331806795) (lf 105014769811498) (lf 61028331806795) (lf 61028331806795)) (node (lf 13724936103172250681444) (lf 9002857866071852417044) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624254603) (lf 878307492130979886) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 8265123242996786741326) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136904298930391) (lf 909835982755938374) (lf 136904298930391) (lf 136904298930391)) (node (lf 139105067049149) (lf 8707709969688055742500) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429659287) (lf 1117024662070427760) (lf 14429659287) (lf 14429659287)) (node (lf 35737953443865) (lf 105012756152332) (lf 35737953443865) (lf 35737953443865)) (node (lf 1153045214564909216) (lf 120953259155548) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3285391) (lf 1098997067743658026) (lf 3285391) (lf 3285391))) (node (node (lf 778263) (lf 7084369465202851627036) (lf 778263) (lf 778263)) (node (lf 1630403) (lf 105014366765092) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 9002749775282748817420) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 909830485801779260) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 107214866432035) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 8265006136212335362102) (lf 57727112224777) (lf 57727112224777)) (node (lf 1513271053890756686) (lf 1099000916571226162) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712130775) (lf 990873288056635412) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 1008913531129298998) (lf 5301985295) (lf 5301985295)) (node (lf 11289920815357227327522) (lf 9150593986731289870426) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138003542139083) (lf 1099000917913403462) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 1062968270321975332) (lf 1056887) (lf 1056887))) (node (node (lf 7969714099905612644488) (lf 9150341748868272947224) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001394393259) (lf 118756651819020) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 6936606350433440595976) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 118759872757816) (lf 3326229) (lf 3326229))) (node (node (lf 8191210140627507527822) (lf 8265069172313467502620) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15503909063) (lf 1004418176631062564) (lf 15503909063) (lf 15503909063)) (node (lf 16980517101) (lf 7453331359479384997900) (lf 16980517101) (lf 16980517101)) (node (lf 3440975) (lf 7748524331441874059332) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355786375) (lf 878297595318222876) (lf 13355786375) (lf 13355786375)) (node (lf 129204361715851) (lf 9298023806540972556346) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929206034056095482002) (lf 1004410481660166204) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315284696) (lf 747687701855387684) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1204243) (lf 981891934036115520) (lf 1204243) (lf 1204243)) (node (lf 16443220147) (lf 1004400582565707784) (lf 16443220147) (lf 16443220147)) (node (lf 8389369885) (lf 14967046224) (lf 8389369885) (lf 8389369885)) (node (lf 2023647) (lf 8707709970787567370278) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 8043645190834743672856) (lf 12550627467) (lf 12550627467)) (node (lf 8389107741) (lf 1004396185324437524) (lf 8389107741) (lf 8389107741)) (node (lf 6778560549) (lf 882780298319167496) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 990902974870536248) (lf 3195173) (lf 3195173))) (node (node (lf 1843361) (lf 8264925063722461151272) (lf 1843361) (lf 1843361)) (node (lf 50033081278475) (lf 860280998456541222) (lf 50033081278475) (lf 50033081278475)) (node (lf 8855513644349823500462) (lf 6936714443421567451156) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391835) (lf 8117513256112264724548) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3342697) (lf 1098989367538090058) (lf 155659)) (node (lf 88859811084653856798556166) (lf 8855446054063609479208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906611397) (lf 1062972118746890278) (lf 15906611397) (lf 15906611397)) (node (lf 16443662547) (lf 945837291111645204) (lf 16443662547) (lf 16443662547))) (node (node (lf 11342520453) (lf 864783498371137576) (lf 11342520453) (lf 11342520453)) (node (lf 892989) (lf 9298140903429819285568) (lf 892989) (lf 892989)) (node (lf 135804250415315) (lf 122610043617348) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 945846087204667428) (lf 2072701) (lf 2072701))) (node (node (lf 10537345173) (lf 1117010368419266646) (lf 10537345173) (lf 10537345173)) (node (lf 135801968320663) (lf 860268902083624972) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827031) (lf 120960776134748) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 8117414162626811232298) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414157133615939724) (lf 9298275989428408090648) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362575929) (lf 105013293416468) (lf 4362575929) (lf 4362575929)) (node (lf 66528037642281) (lf 9003001974662858768392) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211577) (lf 1099008059235991608) (lf 3211577) (lf 3211577)))) (node (node (node (lf 872488965) (lf 3375485) (lf 1062968273408983122) (lf 872488965)) (node (lf 57727112241189) (lf 9298140893534214635566) (lf 57727112241189) (lf 57727112241189)) (node (lf 43435743043599) (lf 1099000916034355242) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028069) (lf 7748515297854340235284) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624369291) (lf 1008913530592428078) (lf 13624369291) (lf 13624369291)) (node (lf 385065) (lf 8855446074954330406990) (lf 385065) (lf 385065)) (node (lf 16711950553) (lf 1004418178912763974) (lf 16711950553) (lf 16711950553)) (node (lf 141304224522429) (lf 8707745998485074772004) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14429642887) (lf 6715317487938654404632) (lf 14429642887) (lf 14429642887)) (node (lf 11511056563710617518104) (lf 882782499154460684) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 942183) (lf 1062972122370768988) (lf 942183) (lf 942183)) (node (lf 3449251) (lf 8117414167024857743410) (lf 3449251) (lf 3449251))) (node (node (lf 1319055) (lf 8043618171436002656284) (lf 1319055) (lf 1319055)) (node (lf 1459221259480481796) (lf 882795693293994020) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 6936741460621285212172) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 1062952873400860732) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221601413) (lf 878301993096364056) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999369) (lf 7896134305132256542774) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728595) (lf 14965932088) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 972892978165727252) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695887) (lf 864793393975787578) (lf 1695887) (lf 1695887)) (node (lf 12282388627) (lf 9298240000213807661152) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029609626) (lf 122610043666506) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974943) (lf 9003074047650059616292) (lf 974943) (lf 974943))) (node (node (lf 972865490711117960) (lf 8855220865286147522584) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 9224227824150619963546) (lf 76972794044428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990819) (lf 738665109437841416) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 1098981670956531768) (lf 3490073) (lf 3490073))) (node (node (lf 6509830173) (lf 8265105201110486532124) (lf 6509830173) (lf 6509830173)) (node (lf 14564253893) (lf 122610043355172) (lf 14564253893) (lf 14564253893)) (node (lf 7584211023) (lf 8707709956493916209164) (lf 7584211023) (lf 7584211023)) (node (lf 3244369) (lf 909834882237677636) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355901063) (lf 864776894657355804) (lf 13355901063) (lf 13355901063)) (node (lf 1053944578863022218) (lf 8265123232001670463546) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7852417093) (lf 1004418178241675324) (lf 7852417093) (lf 7852417093)) (node (lf 140754200461528) (lf 8707610890496253411364) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10403094675) (lf 1080971125838446656) (lf 10403094675) (lf 10403094675)) (node (lf 12684927125) (lf 891787499385962504) (lf 12684927125) (lf 12684927125)) (node (lf 123709890977949) (lf 129757338239056) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445859000902036996286) (lf 1098969576328790054) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537050976269) (lf 9298023787849274884120) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091067) (lf 122605479067668) (lf 16980091067) (lf 16980091067)) (node (lf 16443547845) (lf 1062924286098341896) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 120952453726264) (lf 3162407) (lf 3162407))) (node (node (lf 352291) (lf 7084369471799921393704) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 122606687027238) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584194665) (lf 6936723450620822208532) (lf 7584194665) (lf 7584194665)) (node (lf 3375457) (lf 118760409989188) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1098997069891141706) (lf 1204357)) (node (lf 127005338443943) (lf 8855256906177794457646) (lf 127005338443943) (lf 127005338443943)) (node (lf 129757137682628) (lf 882798991828877354) (lf 129757137682628) (lf 129757137682628)) (node (lf 16309182643) (lf 1062930883168108564) (lf 16309182643) (lf 16309182643))) (node (node (lf 11342651529) (lf 981891932425502760) (lf 11342651529) (lf 11342651529)) (node (lf 7315169293) (lf 9150666030031676768320) (lf 7315169293) (lf 7315169293)) (node (lf 118211661586583) (lf 107759119622212) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329235005) (lf 7231970443788607258660) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237015) (lf 1117012567442522202) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 738667311078342668) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12986944728738600452128) (lf 14967046248) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17248952513) (lf 972885283060613162) (lf 17248952513) (lf 17248952513))) (node (node (lf 270359) (lf 9297915703657241051164) (lf 270359) (lf 270359)) (node (lf 1153027620231151776) (lf 1062972117538930708) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196226605860044840) (lf 6936714439023520940044) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391803) (lf 972885284268572732) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1098999269853921372) (lf 1409392645)) (node (lf 31338833174537) (lf 9298239972726016966702) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717255) (lf 1004411580500721714) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 7748524305053594992660) (lf 2023543) (lf 2023543))) (node (node (lf 10537246859) (lf 1116999921649516590) (lf 10537246859) (lf 10537246859)) (node (lf 7583834159) (lf 8265123247394833252438) (lf 7583834159) (lf 7583834159)) (node (lf 1117015867454570648) (lf 1004423676470984774) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 139104127525053) (lf 8707773020082839044132) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10330320810210796666888) (lf 8264843990133075312664) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1531963) (lf 1004411577950584844) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 129749620686943) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 118759202029618) (lf 3227913) (lf 3227913))) (node (node (lf 1269903) (lf 7600923335263932383260) (lf 1269903) (lf 1269903)) (node (lf 56630687948871) (lf 1004411579561197604) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 8707628891700623392780) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 1098997068951617596) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7231862348606289805445) (lf 963859940656201752) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919873962120) (lf 8265123229802647207990) (lf 92919873962120) (lf 92919873962120)) (node (lf 133605361377491) (lf 14967046200) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 118757188763668) (lf 2039929) (lf 2039929))) (node (node (lf 9597722761) (lf 981891933633462330) (lf 9597722761) (lf 9597722761)) (node (lf 16308920467) (lf 860264503768612872) (lf 16308920467) (lf 16308920467)) (node (lf 68725987057755) (lf 122609103339594) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 846767993437749286) (lf 2105583) (lf 2105583))) (node (node (lf 6107127827) (lf 8043600154838469885976) (lf 6107127827) (lf 6107127827)) (node (lf 35738222026781) (lf 1098983321835044876) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 8707601867903835865096) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 990899676335603768) (lf 3490077) (lf 3490077))) (node (node (lf 10805813401) (lf 8855446047466539712540) (lf 10805813401) (lf 10805813401)) (node (lf 14497136836) (lf 105014367158308) (lf 14497136836) (lf 14497136836)) (node (lf 16175194343) (lf 118756651696140) (lf 16175194343) (lf 16175194343)) (node (lf 3162451) (lf 9002920942854914785348) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1188972292462395396) (lf 927848736091652124) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 352269) (lf 7896134310629814681664) (lf 352269) (lf 352269)) (node (lf 6241689621) (lf 1062972120223285308) (lf 6241689621) (lf 6241689621)) (node (lf 8389615707) (lf 765702101975515172) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 963883583041880142) (lf 14161207443) (lf 14161207443)) (node (lf 103366039732372) (lf 122604673957896) (lf 103366039732372) (lf 103366039732372)) (node (lf 16980386013) (lf 122610043732050) (lf 16980386013) (lf 16980386013)) (node (lf 8658067553) (lf 1062968270456193062) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280084) (lf 8855364980474223640600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472861) (lf 882786897200971796) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 846751503716155400) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 990907372917112888) (lf 3178801) (lf 3178801))) (node (node (lf 1400995) (lf 8855274917277769089064) (lf 1400995) (lf 1400995)) (node (lf 15772278987) (lf 891817740720455718) (lf 15772278987) (lf 15772278987)) (node (lf 140753663541484) (lf 8707610881700160389140) (lf 140753663541484) (lf 140753663541484)) (node (lf 3490145) (lf 9003002007648207601732) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 120960775323728) (lf 1204359)) (node (lf 6715398561535624495238) (lf 8043645202929371578414) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1062970471896088716) (lf 118760074985514) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8389566579) (lf 846758099175309332) (lf 8389566579) (lf 8389566579))) (node (node (lf 5033517067) (lf 1135014319756378152) (lf 5033517067) (lf 5033517067)) (node (lf 61026049810471) (lf 8265105228598277226574) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061571222) (lf 1062972120760156228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658288700) (lf 7748479277853414228004) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838921751) (lf 1117015863829921888) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023607) (lf 860280996711710732) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890961569) (lf 134154915668084) (lf 123709890961569) (lf 123709890961569)) (node (lf 3187075) (lf 1062942977796210730) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 8855220867485170778140) (lf 221207) (lf 221207)) (node (lf 581699) (lf 1004393987374891044) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 738667310071709708) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 9002893916859104002108) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 1099008059235991656) (lf 4630683653)) (node (lf 2751766537) (lf 9150422830154240180278) (lf 2751766537) (lf 2751766537)) (node (lf 1071978770998050958) (lf 122607492726834) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147447) (lf 8117477200926966628372) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155205) (lf 878307492667850806) (lf 1155205) (lf 1155205)) (node (lf 7583834153) (lf 8855446079352376918102) (lf 7583834153) (lf 7583834153)) (node (lf 50033349713947) (lf 1062958370959122502) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513899808129212) (lf 972892979239469092) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 84122774184073) (lf 6420223625954293252120) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 945860934504169484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 134155384815720) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 882808885621522488) (lf 3195149) (lf 3195149))) (node (node (lf 1564823) (lf 9150449837458353291292) (lf 1564823) (lf 1564823)) (node (lf 12027736546106338197510) (lf 105014366961700) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104396091627) (lf 118756651499532) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195211) (lf 1062952873401057340) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4765048839) (lf 1080971123154092056) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 7600923351756606799930) (lf 1400875) (lf 1400875)) (node (lf 1089990970954113218) (lf 129757338239032) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259515496) (lf 8707854076080038838292) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9530605704) (lf 1135014320964337722) (lf 9530605704) (lf 9530605704)) (node (lf 133603213598867) (lf 860277697908342792) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718605853) (lf 1098989367538040895) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 1062940778772758566) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 8043618169236979400728) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 1004392886789505044) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 8707610875103090622472) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 118760543928376) (lf 3440927) (lf 3440927))) (node (node (lf 1319065) (lf 6715398561528040243240) (lf 1319065) (lf 1319065)) (node (lf 14497136776) (lf 1062972118612672548) (lf 14497136776) (lf 14497136776)) (node (lf 16040943791) (lf 1062968268711362572) (lf 16040943791) (lf 16040943791)) (node (lf 3408215) (lf 107759119499332) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10268778631) (lf 1080953531236483100) (lf 10268778631) (lf 10268778631)) (node (lf 7315218469) (lf 9150512907644345892928) (lf 7315218469) (lf 7315218469)) (node (lf 1531274456344330260) (lf 1004411581708681284) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 16980599019) (lf 9002776810074652622884) (lf 16980599019) (lf 16980599019))) (node (node (lf 7748434236364146507923) (lf 1080977167783411747) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134153036398740) (lf 990866691188293640) (lf 134153036398740) (lf 134153036398740)) (node (lf 1135030266232520860) (lf 115455701016658) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034753) (lf 882798990016839722) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914386186381) (lf 8265123213309972791320) (lf 103914386186381) (lf 103914386186381)) (node (lf 516155) (lf 909808494965243924) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 9002893888271801679880) (lf 6912794663) (lf 6912794663)) (node (lf 3195187) (lf 14496366648) (lf 3195187) (lf 3195187))) (node (node (lf 11342749829) (lf 8265006128515753967656) (lf 11342749829) (lf 11342749829)) (node (lf 129206509461643) (lf 122606687223846) (lf 129206509461643) (lf 129206509461643)) (node (lf 17181843694) (lf 972875385979420692) (lf 17181843694) (lf 17181843694)) (node (lf 3195235) (lf 945864778902536262) (lf 3195235) (lf 3195235)))))))
set_option maxRecDepth 524288 in
private def p29460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27f2873ca8708a22a2a02ac57300a9432e7308ff708e240ca231c6d50dba1ae2190c61708c50c6e190831a936b432c4df835513694396287864f078e1282871cb9b1a1a11c46524e279c4e3ec42388f9ea1c3078c258814888c703f423150df92da0d544b050dd8a860084111434d870e0d324f9c1ab036a0512190c321064e0c744f9432194060c84525495b836607040a2431b92b6251c18d896ca1b703cc23250d9a19e434a86bcebf08d23aaa86ac50f0a1612da869c06504454346286850f08bd433e2c385830ddd0b260f882c8a19b075c0a250cb86b60d8453250c9875603cc23150c78d060d32862c3ab08c5430e2bd805d0b2a01e4860c80d0e771fb439d414d83be053285fc89310aa0c9c4704fcd9f9a3f5c2128fe2872b0e140f08375072942ee0ec837109fa42ea1a7c387069d42f61c38683069d42ee0af818ea17316cc058826e855b0e2c15650b7870a076c1c950b5a16a36bc13c8dcea16b0a3c13a8db6a09b0a3482650b38ab61652858c5e30bbe154a1ccc719073142be0f98315044942b66af82351b2142ae37a869ea153049c24f47af8fda1eba3a3c79b0e8d015602a82049ebf16247af50a78e321492852c70d0d7d428e38c81e9072d428606680e086ef0ddc7bac70d072d1f1e37c83908efb07941cb4731873a15841d7472f874e144428783cc8a4f079c7ba41998e320662072c82b0ef9037e07281af01bd066628581e90a4d053e28187dd0fc21cc439787ef0f8e146c0cc84328297052c0d6814ea13f03f4233430987020c2284ec035075e01d484dc66f0f55426601a83aea12f0e9c03580d507990b76015905705ba0c5284ac04d0409424e287812f0056056c0e34775907a1dd2847c1b103860372846c5030a3605d4844c7f1210f20cc3aa506f83c24156093814c8cff19fc33e85529f0707947bac0cd01c53d962d685e6840b07cc102422183ea08827afc1f520a93c061c28713073135a61c2839890230e9c0f280e300d6033c1e647f78a220354837443f874e0ab421f807107991ef63d187b38ff21fda0c9c04b20e600aa0c8c1910356064a39ac55d03f91cae2bf805f07811c7e3b3866f905a1cd209fc5db0bf900e67bf80391d2204fc2b59086807300e42b983e08cd719bc36a866a828307ac12381fc827f0f8401cc13f00723e02051c6b706f500e62aa90891f0600e42b58f5501461ebc395876b0ada3a440f5908d211d04fe01c81411eca02c40538f01050a36fa051c39d075e00ec6df80a3027d05062ce80390f663a442b98f5521123e0c2aa8f6d0bda05042de86951e8e15cc7aa90891f0611ec7af4141873a0264011853b0a72204438f87bd07e212e423781408f6735a401ccf751d2200e470890891f061ecc7aa856b1f0211e484940399eea3a4401c87b31eaa15ac7c0853d0a7601240158c5518ae0a5c3b78dbea1273df420882971b7d1ece8448f830f66011423d8e108f6700e48448f830a7a14ec3d9802aa11f09040fe4f75807214f429d8047005615cc7aa90891f061ece23d8e1108de03cc7ba476f81b2035c83940398ede1ecc7a380390ae63d5401f8f5f85de384201cc76f0f663d1c29e853718aa315c74880391b7e3d7c780909304dd3d7e3b78f5f211b15b42b58e9100823d523d9c76f0f663a440208f550ad60a547c047b38ada0a3c7c0476f8a7a14dc62a8c570ede1ecc748856d1f024234780908f1b7e09bc849828f1e8d424e031806101b242461a281c6a11f1dbc3d98e910ada0a447c04815903e2052846c76f0f663a442b68f5f84f23e023d9c0651db607b42aa822f03f91dbe0338f5f00b2007c3d98f550ede15cc748476f80b2019c7af87650e3e1dbc0328edb03da15ec117820f211a0a7478047b38eca1c7c3d9857b073e42247c1853b0a720f04242846f08c63dd2846c0671ebe15ec0328edb0eca1c7c3b7805903da08bc107829b0a7a14dc136508b8bde164a844c5711d2215a4843c28b1f01421632981310629420e3de882b0f5135a613f82971e0202946df414188ca3dd209fc39d08f63844011801518aa315c1d78475007600d47be8dbf1ad2060c0508115028204fc0e350818ca604c424f507f839e06a428c875b107a1fba83ec11b0c7a04ec331907b8e9e1fe441350798bb217f283bc1af035a0ab43728316a0eb176c1564f1b8702046431f830b0cc61e1c41e88208c03142c29345fb8bf61b5c3004e059c0a0bc470c4eff9dfe196c78d507381de03b40e350718ad63b32832d0650edd41be2f2843e8d870e2c2f282ac85570e2c15546c18d821b4c361505f8012000c82f47738a2210fa396c72d0ee51ee63f687b8a0db20ac3de506b8e3e1eca834c007000215f410750678f6641964158806a0c7104c75e50618f6a1efa3c9c72d0f25202600480010f0315ec1df47238e462022393c7270f011ed639187b4a0bf16741f747d98f82207c3ec47718ee220b43bf505d905a1dc2153c38b054d1f0e39587c2a0b720ac3b750598afa1652097c12b025e00aa82bc12d025200aa090c123024200aa1cbc385072d41560388222a0a714341fa843e81131e5441e882e81030204044802aa0a30a2c14482731b6d413e76382911b41413614882771e25412e2f985f11f1541260d681b5031d411e36d86d302be0d32822c5f10be63efa821c06900da071a820c1d50721) (q (ReplayFast.packedGroup 6 0x1f0c3b0519b82a60d5c0bc519989ca1bdc28d519782a6465633c8340a3271c5429251918b5609aa6d8c2891b61463e38a9098a31b1c5c2ff479f902e1e7a8c5c26106814626060916089f71c2c27d514d82c245328c3c51d224604ea8c2c70b09ee44da8c1c2a7055a177c137518180e6038a8bfc5c70bf545f604881df22da45ee0de8144a2f30e4489a813aa2ef415c18b5175818e10ca8b9c68d09a145c604a8f82a2df041409c448b823e122a8b6c09103be036a8b5c125062945a6343816305be0d428b3c16b099d1d76843875ca2cb1a848b1c7591071458604a80dea2bf033c071515d824a0c5a8adc093223945660328220a2af17342fe50d9a1b2146a27dc1dd09f614928aac4f70a49454e0b084cea2a306dc06e514f8cee130a8a6c3f5099d452e1fa87f6a2930304070509983ba42628a3c3f5228b05ac34684cea28704140bb5141819a0aaa89fd08902f144f6066912ea277054c0bc51398eae05e289bc1e70a4944d63a787a2a2670554898c67708a21302897c5db0555445e2f282aaa1fb205c41d50d98d42429e40b87f087330e141cc509d8962078c300509989f21492846c8010fdd41fe39487eea0ef076c6b4406180c2018c0e3401180221d82820c1e11ad13c6e2ec8440908b0f0c250484389ca44b2420c5db055120fe05980de8eab073c3aa443f871610fa16ec38905b920f6281907e832f18f40cb483383ea4362418c1cf211920b61ce909c905707d488b48259dd23fca28cc6fd0a31207e1928f1a9037141487e431b86460c6a3fcc50b214d1f1e1be87c68fdb0e7484c47e9836241da3c0c39f0f011cd60f58734858b07c416243f387420fca28dc5030a350eee1cf83ba87830e7c1e0430b87020c2a108c1ed042108360f6820c841f07b4107420b83da082a1f7c3a107dd0c361c0830c85430e0c15041fd83d607f2165c1f105950b1e0f882c68f4f0df4820439186fa0e421d7c39d075d0ef61cf83bc877f0e7c1df445587461152261c505098510c628484308ebf1e9c3af47a58f4e1e923a8c7a70ea106a63fc81a88eaf1fe43ab479b8ff21fa23a7c7f90e9d1dee3cd877a8edb1e6c3b6473d8f361cf23c2c79b0f0900463f680108fa71fb43e94819903620623e4c81b0f911f6e41287da8fc320943f04817906620c23f3c8330fcd1e5e4198796900320f44004729907a1ca23f2c83d0fc91f7641e87dc8f8b20f43e24795907a1e523c3c83d0f0d1fae40b87ea8f23205c3c847cf903e1f3a3e0c81f0f811d0640f87408f9b20b43e6478f905a1e3a3fec82b0ff91c76415871c8faf20ac3eb46d1908a1b4241dc83f0da1201642186d090072104368480190761b42299c8010a651ffe3ff85328ffb1ff42994763900a14ca3b0c8030a6506a63b081a88ebf1d8c0d4475b8ebe06a2394c75b0351004639480108e4b1c9400847218e42004238ec71d00210cfe1bf833e86830dfc1a044c18a0a1302244c5070911121e28384868917141c24544358a1210d2219c50908650fb61d083ec87e30e841f843eb87420faa896c5030a31145628185148a2f140c28b510b83aa442a881c251220543de1c390f6873307a41cc50d383ea434a854c50f2151431e1c390c6a177030485d50db8756436a850c1e52141427e30b909e8e570e7c3955075871641d2838c57320e10aa61c582a888871444221426983ee09a2136c1f704d909ae0fb826a8993143426444018752100221ec511087910ee288843a88831444220431387120c4a18bc389062d0c661c4831888bf0eac22f4351870e0d421a5c38706950d261c38348844707d4111422583ea0892137c1f704dd119e1d5846688c30eac230421f83ea087a251c50f0945128628784a0893f143c24f431187120c4218ac38906290b860fc82e084e307dc13843cd874e0f32232c3ab08c9126e287849a893b143c24e4393870a0e4a895c5d920a5134628684d0899b143426644cb8a1a132a267c50d099d148e28585228a43142c29045258a16149288ac3a7222944162569104a1bb15b484a50d18756434285cc1f7217115462a890dc86ef076c1bb50818a1e4202842c389210944a62ed85fea24f038c03482208eab140c28c87f110661d541bf815320fe05e406280b301b5449609c91238fe61d36412874c8ebb1d740d447e38ff21f8a3c4c8250f11448603481c6a23f033488ec1df01c5446e0ed8396a23307841cb511780d2444c11045bf8b7e170c2a9511580e216241e6511381a603440155111803614ec102510f8a860084110510d871219240928314a217140c3828518a2131c142718105128242248804ee99dd211cc2378e309dd3393c23d8fe486430eac1904df39dd611ec6fa4df19be237cc23d8ee89be311cc2378df0a20f0e2c0669074a20b049c872510383e6011c8698535040944060e6835702a605da7f4c47b08e63fa20cbc6fd0a0e43f422887e50fce20f441987ef0fbe14640cb8488a1ff1bf42718941039e1fec0bb87598f4e1d6287ec1590cf6114426050fb812643e60ef8144a1ef1a0c1a5451d8a06147287acdf51dc205bc6d450f39fde395c23b9034a1e3175c2ea8552a1df0e240928310a1db140c37e85190cbe43ae3f98823904a208a4a0c503039e138c28c4323864643ac4a1831f128143ae195832513dd0c8e196832306522552874c9fb08a2) (ReplayFast.packedGroup 6 0x300c6158bd717662f6c2bd9299253a103494a855b17722efc9318425044e20242f9906b100e164a615d08f000625446019283080e104c6768cd91a6a32f421288090f6e1f041f785a317ee30aa941c951251e4a4a514d283253228a494e8951251e4a7e0e181b101c54a765d6841317b528a64a881c3036228a494780e294531bb436d85b70bf24a6494189511806070c1c5838517ae2ecc5d685ef080e11045df8bb9084a28a41588a7c963f254413c829117ee2c7a845c55721154a6e2bd8592a11f2544947908ea533070c0d880e0a5070eb44a89299251e4a345eb83af0f561c8c9479282a53325441d6929398060f6a630c95117ee0a241399293163e104c6154c3198c20bb461852978eda07f294ac041006a2b7a949c27317ee3052948c7b90ec12fde1c38389071609ac5fb8268a51f0944931528da51a15742ad8baca51b32542b38bd6a517305413d8c64a5130e1c1c480f105c14a1e08d9217250b41ec09c528398062ecc2bd9263044e164c2f98bbea503050c0c18114a4ff11c423d847717862f845e8860f24fb15a43588634a4f3010493c81fca4f7017403c52798ece1c8c935526f80ba04d403c5267814a09c2932c76b0f5e1fb28d1c387071616cc0588270a33f1f8c40250df80661cd22cfc59f0ff930462d183ee981b467c3c54c098aba468c39a4c0387120e2c5fec58900e208925fbc53f003a08921ddc57b07752fc604f85a307e12fb635b8be9830e0dea5f3c187070e0e145cec6b506f52b8e1c4838b070a2854192894892a325445ce8ae312a22e745f9927724c92d86307863496370e1c1c480fd0c2e0b82571c27317cd258654b83251491254658d8bf317ce2fb41c386db07121ba41c28c0912a22d8417a82e905de30443348be917e2196c4da8339147e043c532831d21bd25465f68bf712a20bc41c78bf092a304046048b1b17e62f9c5f681bf070e1b6c0d886e907163044334865b24ce2b8c0a2813512a209844b04bf798122c6c5f98be717da1bb436d86e9070a09d45f882f117fa17fc60886690be6196c54b4bf3870e0e2c9374b1b98122c6c60682ef16c200dc1788c1117da156432d847b18062fcc02a822724ce0f3c5718bf7026a430a606cb1b17e20a641408c0d17ce49de1c3838b2321499e23d9267180549ce93981fca4eb1cd4939c76b24e31ebc1d7526f814a09a2936c57b00ba0f02935c57b216549a624690c8a4cf0f545f95265981a0a5c58d526387120e2c032821ea4c30dfc33c8800a4bf1e1c3ce525d83ee07d4154525b8e2e410292cc70f0bf1495e33c86a0a4ab0b5c07f860f05f9494e38a9136a4a316dc20d4431818e10c20a3c127028d493e023802a815702ac050841aa49b03040ec818e83c307841c9471f8e3e07f2925c3b507b549260b5868d099947a637b91e8a48f0324065802aa48b05740ad808700fe00aa921c1e322ab1c2c8aa524182a619e419f47f983d21fe291fc1e70c010c2e320811f0615484e0f28f00a32f0d9c13091968aa307940668551242548f62728178a477046c31e8488a4731e5c41d516586be459291bc24b047a3b32917d22f049a08fc749522f9ada09046a7455183ca033485080a5245e0a940fb855101a635a41c986d506d209bc2a49235817e48ce82b802b059e0c52917c2ad0dae0e5c1b491828aa345c485080a503ee03340f2922f072e1b4c36b82ad0aa23e0c021806521a600ac29f826f02c648c6169834ca45f45c485080a5019a0da48c1826f0a7e434c7c14193814a07dc0c9522d839e055426c913fa27e44b28e9c1cf23a548561929214a4570c9408c863f061548a6148828b1b45489e148828b1b2948966e082891d29488e76682891bc5488685c81f709a202b40b2826f0a9200aa827d04f05160a246ef521f8b761a8a90ec131094524f626b893ca43719dc86c521983a604ea90bc63d0cc1485608c918681ef03ec07b81c6a30f1bf40e99186a4270aac36b8d68a4230dd4891520f8cee136c855520d82be0d3a905c16124130fec26752078da617fa902c5e501aa11028f0c11f23c1480e05291fea403025407151ff8b5609b28fec26d0152029407051fb82be431a8fcd1dd02d646e41a751d382a619ec26c834123a605e2069c0d3043a0ab283fc503023641fc28e51f78b6209ba8fac6770d4147ce153826320ad47c616c91128f931f243fa51ef89c2074c8f451ed826212828f5c127094147a689690a70d3d479e10a9182a1b31bdc86c51e5a2260ab28f1c3ab0752132a8f0c6410611477e3fb90b9222d47761fe8169099d47661fa91d8a3b705940e351d98da61b5c26791d7836e1dca8ead16302f1474e3ab8798a2cb054c33c916502f11d6e3a6875aa3a3156c1d751cfa2c61a7a8e6c1550981472e0db84cea3931c8c3ff51c784260aa415386e5037a0c5a88bc0d5222d471639187aaa38736f41448e84a32707748c951c1878611028dfc04500c200aa8ded0a7225946ee0db80e2827b073c082813d128146e613682690b66459a8dbc10502e946d63f387f0a36701cc1ed51b18fba1fbc28e51af843a0b6401551ad8e2e1df2849c0b7017a424a8cac153232946ae0ad815d005546a60b181c6a32b0d7c8ca512383ca3dd209ed1230279192e32586ee8863174c21851a783b6469638b8396a34716548d0c7230ecd467e3d9851ca33b))) (q (q (ReplayFast.packedGroup 6 0x2dc4589850f0a1a2cfc58c82f502162d6c2308b7588de2d0a5b8c47b08e22d6c5a18b6d8c1e434259fc50f03f607f43b5873b167e2c4c17b847106422d0a5b4c0f308c12d961d5909e964f2c9c5aec24b16512d5e0c284fe964f2c9c2ad83af0f621eac3b6872316462ca432d8b5b05e207f458c4b3396662cda59fc50f0a2204cc0a18adb24f601e459b805b1667445458e4b27808200fc58c82ef16252c8e2ad850f0a2249ac59b911520b22c72351c6f70d452c56346816b069d2c3e28184e10c4214648758660927b0dbc8634935926a24f449b4af98e1e19b2571d1c50b252b7e0d5915095af0cdc1374a4b80be083a51fc16109a11e4e04e8792903b15ec02e83be8f2716741f747718ca64872295c4c521b50cce1c882370cc10b961c3838517d908ae07282c4810b02141168009045630cc5968b7517e600f40748c15066614ac14e82e48c4f0b2407287648a5700241178c9485cb0b943b281fd0a5614a4164877104190b9682d80e505c90cce1168c3300120c0c62440a381463052115c333010a08b400480410ace189c5918b0f01d22c9c181822b03fa1d9482d80e5059214bc108805b00be2b5c59983d31689189e1c383850f262da423b847b1876189c62147938f26207451f8477171d28fe3c9881d171e349423d8be71a75207651f80090afa08bc2b3804116da0c0c0fe876520b6207251fc009045e159c020847708f607f43b2905b147e061c004857d12a2316251fc387070a0dec51f86b50d6609fc6954a3f870a0e1c1bd8d310d6e09fc6a049518606207614e820c8f272fcc1c3838516ca11dc23d8c23185a189e0c38b9c866708b417b433197e63052163c56700820eba11bc7a51051082e16587850ec5028e14e8008810b08b45d68ba7162a02141058387070a028c5ae8477167d028e1c3838503020dea042c0a317460024181838707120e145d582f705f208dc5e183ab01e6183c232808516ae2e82042c04b0012081c37181b907120e140fb91a3014a133c015818304620e3c08a89ef010a094a11bc0090606182407582c90efe1e3c118838f0661082e0518ba300120c0c1c38389070a082c5d582f705f208dc3188bc3147e292c234835717a2060c4d5423797562e8c1c3838905ee0be43188a3f177e0ce44a88ba084171a3c1058bc306f208dc179863116e108de0518ba300120c0c5f082fd0aca181c313804b01e62f2c40e81150f2604cc0a18333046e2b7a105c46f08d22f8435a8bd081472e8c0048303014604cc1958ae307120e141c38a3b17e609845d040a38cae2dc402580a3174600241818af917c2181c237847517862f2c5e880f3030604540a18adf252a016c11b8bf3174201e400483030e66416c072820b04c20b1a57ccbdb177e2f0c2348bd103062f5c1798bab134a0ce45d08af90a6e29062a38634934b0e1c1c48385147629041b289a497af1ad45d58bf305062e825dfcbdb0dc61b6c0dc80f30c1e11945df8bd1099e468c5d08bd705e61afa5ebc38707120bcc5d58699067229025dfc60f01e611945ed83870dda1b6c1c482f3175613c45df86350a6e2be45eb85f7174217b419c8a3c96e32d74238847b08ee2f0c5f08bd116e21ad417b4b718c1e2e8c0048303040e0e241c586350a6e2f5c57c82391742095414e89de8147195c051927f16b9028e5d18387070a2dc45f0847517a2060c05182f896e325445d0800906060e1c1c4838505e62eac5abc339071e28ea172c20d0a5e0b22116cb1b045a0b945d68bc316ae2f84176847116b92d5e11682e5175a2c6c2378bc2967f2fa45e842e585ca0b8c1748b1b167e2c3c5b88bf304ea2d9259fc473167e31b45f9827518390b9617182eb16ae31e45f982e4963f19a432d89b4961309d460a42e584ea30b2116c1fb251a0b941168b1f171e2c6c2388cfc95d3010493942e5963e3252116d2890a8e0b941168b2d18ca2be413d8c14845b0bb458d822d167e11bc5ab422d81e20bb458d8ae904592be61c3838b24cd2ba60258ae91a1211a468f92811a612ba6025846f08ea33cc9408cf8845b012c02082e501e20bb458d822d03fa2be43b4879117ee2c24237847518da2ba467c4b09808208b40fe87690f22012c6848c7908d234c4574c183022a04cc1c78334845b0024115822d15d12be632b804107120bb40fd8b1b0012081c1c281fd0ed61cec5fb8af900b601e4099825306352be657c846f16112fde58d82c3186211bc6284b1f963e0104004822f24e92c7e5968009045e2c7c39a803d16ea2fcc172928a963f1d9c3918b1e97670e3c5004b1f801215f41178c2692a30e1c1c585ab24cd002666c8ced001225440208c6092a325445fb8009163e157469a87350ed61ebc1d78bb3182934d6139800899db0a2c0044cd9963e09040044cbd8af632162f68592985715ec5dc4bb3875a2ecc0044c27990a2ee62f9859297670a2c6304b1f92a200241398bf7184d00260048b1f18550026004929e9453109482f9061101100266158a290006254460183890716498c032928f044e08945eb8bb30aee00245d68407177e2ee42ce842521160fbc3e0880a80132544947926318562f5c2f7855707120e2c03282250aee15046018bb3044e28a40048001000e00fc5ae8593100e1c8c83583c1090a43245e1845308d21ffc5e8859d08162ee2615ca2912a2) (ReplayFast.packedGroup 6 0x15f42bd8b0597ea445463f482d8a1e1444602911519651d0e28785111826445466347258a1e143459f46b58a1e14442be857b180e445465b43f18b56172a140c7230b21040e1768ba4806f345c1f88c99038a06cc1ea8037178634a201bc3f11932040c1e78cbb19d600dc63a8b6d1a021b8436c84d30d6a104c2038d390d7e335c34c842505011ad61f88c9907aa16e60e281b301b900de08180371a5216e41798b928b73040c5b6846d1a0100de081850b0a1a1ad427f81851726345c1f88c99006e0f54582813518b90fc60818b6d1a02142c2868ba308d22e4c69483f118ea1ad45ab43f187e22f642dc82951a7116e61f88bd902062db468084691a522e8c5c9841517a22d421f8c10317460fc2233c05f0afe0efa1f8c2f517250a062868511155a12ec2038cd682070a040818c9887731434288842509762712083c50f0a1a1184868801f0a821cba081c3a51a7e00dc287850d07722e4c083847308f2040c6808d171a52427c5fb8c3f08220f3c1ea8d3903e2100c5a88ceb19762c1466b839f00ba027421287250f821e4a1dccd3f038a06cc5938d0108d634a468b841107aa0372140c3b91a7d090e033872e806f119c01b8c990ac20a0466b859d0e8616e45d183b918ba2e4c69f8b271a02114468b8143160a00d43f682430f521ec4836873d07e2002c03c43b988f611bc5ed8b92806f0ee401b8d01105a34fc3a181c5036611cc5c98d1702862f0e20880dc877300dc680882d1a7e11ac6944037964e2e4c1408cd70a1e143423090d1003e15043978cbb006e2f844168d3f08ce0a0466b879316a210445f440378a1a143c230801f21a215043978cbb105a34fc5938b93074a427c61f80e90c0e07c4233855f0502335c2ce83a10b721f0c3e0876108f20ee4694841116a2027401b8724905b1d0c68b83d512b60f54582846718ba0f3c65d82431786158c019871f24f5090e1218bc288cf119c5a88d39105a34045938b6d172634fc20a8be988f234a2416c46716a234e420a8d291a72119c5a8846908263262233cd3908ce20b469480b30e8607140d98b6d1a0211b45c98d1702860372416cbe9105a2e8c5c9482d8d621d0c285850d1059119e69c8d3f08ce34a46058b271a02103c2378c98981734fc5c98bf788f62fa62078c9888cf34fc5f4846697db02cc20c4be99a7e2c9c2358d0088cf11e45c94281850234042338b271725119e287850d050234042888be91a7216a420284011932008c23d84670c1e34fa5f4cbed17d22d425f6c40b080e34a423b8c9885030a045a8840b080e34a42348c9892f70bbc35f428192f62e4c1408d3917d32f9c1428c2897cf143428880b10b661002140c50d0a2216a420080b118520a0413e8c7505de2f624bdc4711932100c2368d2892bf1ad427f47439a2e07140d9897b0e86335c5f38cbb07a603723a1c5b90e8634045eb895f0dd61b64285850d081233ac2fb84511317262c4bf4be78b721d0c6808bd717c310946754bd78a1a1444228897292f71d0c680850b0a1a257c4bd868f09fe10440c18c9908e22e4a3a1c95f164e2e4c3a18b5108222f823a1c50d21a2151c288850f08c2008c2008cd70742150400f872f19762c9c5c9860f1a7e0c8461f81f101ce142c4af897b0d1e13fc0b68d17006e027408487430e3a017423d8bd716092f6e5938d00931711144c0497b97b634e44af86eb0db214444bd8b9319d617dc5d18c990806335c4c585f112ed262e2128cbb079e345a4c2c8230cc525ee2dc850d164e34044bd8451130925ee4c586310db2142c28786e70cd225ea5f0cba319312f6e4af8415177f07140d980e096e3143c2868b6492bf1b64373895f0cd2262e86a8d1692bf34a4285850d12be2dc449ac935131625fc27289849317136426f898a96e3142c2878bbe92bf34a437086d90a16143c0d981bb16e231d41cb818d05da0d344af8bbf8c6225ee25b8d1692bf14344bd896712be0d644c24b718a1614341bc897b12fe13844c2497b8a16135426d898a8b731bac36c850b0a1e14345b88d2912f62efc55b8bdb164e340425d846919ae326420285f70b712f6e0e081b3172605244ad847717af0f5464c4bbf9a52143c28684d509c62734060850f1a52135428684e3139a06cc0dd810f031525ee285850f0a1a25e426a897a96e32efc5b84bd18a16143414b82931a7231d43588b5697870bd45ec4bbf977e32645d18b930dd61b64285850d0b7217dc2e3882d821e13fa2dcc5b910592efe37586d90822103c67585f7105a25f6285850f0a2225c44bd844512f92eae2e385f8974f1bac36c85f8974711ec2388d3f16da34025d0c075016a1d0439b482d838a06cc04980dc8b7333ac5ce850b0a1e14445d08abf0126030458289cf09ba34a420a84111a7232641ed85b910592e86675850f0a222e846948415082234e464c856101262e8c1ed482da22a20b25d1d115160a20b6605805b10592e8626a8b9d8a16143c2868511156e2ae42228a9c971f1bac36c85fe96e31bac36c85ff0a22143c4b8850b12f625f42228cea96d31e7c34f4b2396462d225aec50f0a1a180c3028b43167f03cc2334b278a1e14345b44b238db21b9c5918041006a00fc58c8adb1626050c17a866921a92c8e5a88b5d164e2d442ad86d90dce2dc45898b3f21aa195c3348b2305ea203c94b8b18967f)) (q (ReplayFast.packedGroup 6 0x2fe4591803d00621d8c5998af0964715f42bd8a7516ae2ca45fc81c10dce0c542bb8b250ec62c8c599c25121a52c8e53a8b5716462ca436c86e721aa19a435ac57b16da32bc0e281b308e211b459f8bc30d692ca62be85770a1e143428891150e5e0f3c00f8b3f08e211846004b258afa15ec4a882450a5207f43b587af0e7629d45ab8b2514a204d403e4b258a520f541d78b3e9647070437383150af615f42bb895b07a62fe404b90d294eb070437383150afa15ec4a885290aee040453a8763048a063c099814314a200cc0fe876b0e762b945fc807900b209741114ae58e5e016403c4a518a1e1444578911515c9063e2be857b12a2040453a8763048a294486a8657031e2f84576804100662cfc1e783d515e12bb62bd852903fa1dac3b387af0e4616642f68aed167e0f3c6554aed8a520eba528c6d90a16143c3738a078cd212da4a8c50f0a22313488a8bee8f0b091c86f477f8a1e14445994769a0b61cca3b1c50f0a222f62393c53305022efc593818f178e2c642098415176211a45ea4697814a09b20c7c533164e2efc01b818f163e1d8c4a88b3116862d342028b3d167612ec39384250d2e2cda3b1c657164e103420984151906322c64984bb0e4e10346418b3f0aba143c2888c87084a31fc88a8bf5045e1654407876d03fa00cc57683d3191d1c9e285850d0a222a9c31884e115590ee61208adc831f2c7c0c787630a662efc01b83b90e4e104c34b47278aba2c9c59f8c8b17ea312c1768c350c1203ac18182c90efe1c9c82e8769042200040fe43b9831e1d8c2998b27177e0ee43c28a0719150ee62998b27177e0704373850d0a22103c2028413169a2cf41768b3b163a2cdc5a18425164a0c6425d8b29060629420c7c533164e2efc58f818f1686104c645418f8a22143c88a8b1f0ec614cc5df850b036606ec2868a0712a22cdc5988b4d080a2cf459d82f3084a12ec0c78aa709c60ee2503c50d0a2210342098c8318fe10546498c870976109450383d707b6025c86a4b1f8ec600dc56ec55d15d11e165918b308ec7090401b453385022efc01b8b1316ae2d7c2ae8533172e104c5bc8041075e1eac3918b830d2b15741208bb88b73143428880a7080114ce140828b16bd0a0601b86950b7229d45ab828116da10445c28b790ab610545cb840b170216741d1857105d62dac5b781f10c1203ac3b187610f0a1ebc16487ed212a0c0c56e825116c50a0653a8b9b14ea2c7c01b855916ae16e434a86eb0db2102c20a8b81172e17dc5c183a10b3a17b45a887ff0a660a025a8c50f0a2207b447f8b63084a2d42299c533102a18842de4b1f8a1e14343028607170a2d945b54a758b721a5420a82f514e92b2e88a825a94eb16e434a81830dc21b64285850d09fe0bbc35d497b849e1fb48e28c848b731a545df8b1305ea16e459b82f516b62c9c5a1846f16621a5e1e78b488b730ed459480370b722c7411c857d03da25445aa8557164e2d0c1d186d90dce19a45ad865b16ba2d2486a813302861a5c2ca8403100e2cec2ce87fc8bf3050c86a45b9965225445aa80370dd61b64373824b0bf217bc2dc825105ea19a45ad865b14212546591840f1661167e0f785570b3d1a5637086d914ea2c7c4bd86948d3315f44a84695963e29d456582f50d291a5e5aa8b3115b62cdc2ab803521851a5634a8d451a661a645fb46958d2a1a4c34b8c228d2b34bc34a82ef18e52b2e58f8a7515952b4609c913507212b2e37586d90bf200dc37382f50cd206cc36c8d69159617bc6a28c5f0cb60af454d4acb95a2142c2868acb09aa2b3a568cd2f1a66316c2f7865b15a12c7e5c68a75172e2c7c5cd86930dc21b6435c8bbf16262d9c5b984d901822e5c01b86eb0db217e42f789dc96e72e5c01b86eb0db214342fc85ef15952d9e5cb80370dd61b6428585f90bde2b3a58fca75172e0bc41478b7294eb2efc53a8b13081a43745c08227184a30bc5b38b9b006e1b8436c81b303761b9c171818d16e60d3c5b78397163d2d9e01b8b9b0ab22d9c2d181ef07422d5c5b586070ffe1c8c5b7865b0b2930be5df8b13081a2e046128b670b4607bc1d0803716ae0bac1788b6b16e60ce45b68b85082630b42ad8b78985b03ac304820a984b15b437081bb0b5602941378c2d069a0bac6124c2d8b56029413786eb0db20dbc6054c25814a47fc2d586e10db21af489485ca94eb15b437586e10db20bbc53a85ab05ea1af4605c5ff0b9529d66058c31184a0bbc0dd86e1069e00dc36c86e705ea0ba433486bd08262c845958b5b164a29d45944c2588262d32605c2ef006e0e742ad8b23185a1034003800505ea0ba46058cd3184a1ad46398d33187a168c30383390415302e0fd8475181609d46174c3185de06ec370834f006e1b643738c191926319c17a82e9194a19a435e8c35189629d634b83390cb629d2616c03723a22c8c3d590dd0e460bd41138c2d0d6a316c699865b216530b6593847508d234323acc7590da12f8628785110afa15ec5f04c2987aa2b82613cc8b07aa2bea611c2ef18ed3076212846698172f945fbc2ef18f52fa62be805b0476083a5f0ccc1222a303a4afc1850a1614344af4bdb8b5609ba5ecc57d0af62f465cf9115176d2efe0598bbe974702cc2dc4b93875e1ec45bec73d00ed2d5e28785110afa15ec5b18b51a22a2df259fc50f0a22) (ReplayFast.packedGroup 6 0x9641f4906b07821ff40f581f102050f062ad818f08a618241e0805d05da2b9c5d285f90cae49e21f4c7a9075d09662ad859b0b3a16e45de927903fa195c93285f915e9091e121839f031e05045df82810a662c745cf8b2703d61574600824717de09141768beb0c1209645fa83e90e4e07f460787650e861ff212cc14105022e7c6028533177e2c745938c0117de091437586d90a1a101c208841307aa2fec5ff85f7180e303c12c84bb0bda2832123cc1308de11ac1238bf487d300fc0208281173d091e2088c068283091c121924b02822db435a803d0aba0fa42388c53048a49ca1f4c14116da1ad401e855d048e063c0e086e717ea322c2368c93191e312c12281fd0ece1c8c3c186570e3a0c542c98c870c2217b41f447838ece1c8c2ae818f0b291c76032818f0a16143c25b80970b26321c11185ed0a820fa693e8c9e82831ad40fd82470202143c2868141194a11cc64583ab213e0bf20a0c6b5007a157412381010486063c285850f0a1a144423d90e31826348c1d5909f08c2434462380e70046007c2a086030a8e1004671878305920c04111822724f2195c25b8141012e2c320a0c55d03d60e7c02e81410eca41ac38e87fd07d220723c1d2710f051ad612389510f721ad45d8847b17c91ad608081c10a1e1b9c286895b17ea322c1d5909f08c243446478315003e150435a82510445256e08081c10a1e1b9c286847b21c6304c69183ab213e434435a83150a822cca3dcc951048e090c5b68c8b178e30042ad803f0ae233dc56e8c5302022bec4ad87b892a3091c121847108e62ec45fa8ca50cce492a3dcd0d5049e04d432b90c28ccf15c456e4247848e0f544a8840f0822199c5e7872596920a5c68e4667848e0f54080866703821b640d986e7180a094417882eb029219b462b8315072e0c6a333c6eb048e1b641ea8951081e17dc201841104860e7c0c786e70a22199c3928559199e2d246738d1d084a17b42ce8793156a187447f919c8e4b304c2a2c25100a9091e12181c5036615145e187b90e4a11b45e38afb19ca1574123803300ba25ec4c5807892f71ccc39e906b101e207465e84251a0a1014665472597aa2c04674855d048e25ec39e880f197a1c923dcc50f0a1a14445b6846121a2008c2a3840112fa11e45f28b0d19c61ee4678497d97aa2c046748cd30f73091c21290df103a1ee43b5495192a22db468984791a45151612183b50a8a0f7a4a8cd130eff11b467b454584861dfc5b68545075a0404285850f036606ec4ad84b705e218c44be818d12a2281c62d824f1601281e285850d08da24d4613898b826a314a4a8c50b0a1e04044ad84b70cae063c2ca880d0e762544236897a92fb142c0d981bb0a1a10440c484fe92f7316c4168b0092a3309c629882d806249ba3bfc10104860ed41ef86b58db2142c28786e712b6281a2a2c1c50366155c2ac86b50a8a351235ac1c503661ad45e18725838a06cc2a28d2e8d6b2db40e281b308da34142a2c41301b9090e12185450d6a0a043928281105a040452886d90a16143c373850d19562e3c4a8895b026a12dc4be866916da2b94228898b17ad1c960838ae508e220b41e787248d6b143c2888bd08a8b15143bf8ae508e211b44168725079e1ad23bfc50f0a1a090c5288033031e1184868801f0a821cbc59147438b3616742dc8bfa8e4b143c2888b048a8b2efc3bf85330aba090c528818f0a1e14445938ae50a8a4454392874318fe1c9c660895112f632aa3a1cbbf0efe14cc5938ae50a22143c2ae8545222a0e8c1218a51048e07ac0c783ad0826101c35a8cc119522e9c25d8cab0b3a2e74642845323911c963a1846b08de32dc2088c7e8a8b14cc5938ae517f21c943a1846f0a8a20b2392c24314a2063c3928bf50e4e303c4a8897b17fd1c965fc83cf10591ad663f8cb70822103c3bf8297198115161e78bf484871ad465586b517f21bac36c81b30bfe17cc1218c6b072e15145db825112a2092c5d945458d6a2ca4121c6b504860bc45db818f05e614cc1d0c03d15e1090e12185430e8615141d086b587a620b22a2c50f0a1a18143038ae5213e1ad21d0cb37176e07ac5fc80650e86156412185450a86150429f818f167a2c945df85330efe011439285b915ca32a41d187fd0b46306c052802b01ce03c41d086b4964b2cdc5928bb6967b1d942ac824103fa010459e4b3797f2090c29a8add84a2011c102424384862fe459b86b516e22b9456e8bb705020944238805518fd2b761218add167b2cf463f4add92a2091456e4b3d87aa20b259bc24317f201940e086e705860c5404a822287432f9c65483a1014a2b5e07281f10ffa0b2c2cd8ad696530a1c6354b25807a063c591ccab15e315741208695234207f2576c2ab04491ad628785110d6929d63d688150b791d8e31884fe831f15ec2be818f10591ad661b911517d5063e2be857b14ea2dc4578818f0ec62b942388b3f079e1ad2572c50f0a22300488a8cae8ec7063c53a82ed0a65063e2be857b12a22bc4528824f14ea2dc429485770e86196c5918bbf050214cc3bf8763031e00cc09981fd15da1dac5f0873b08262b9459f846f195d2c8e36c86e70cd22bc4285850f0202256c25b4af194ea2dc42bd83d3195e2c8c5ab847115e12c8e0a1818e95e30f5459f4a758afa15ec2bb81c10dce0c5453a8b571652)))) (q (q (ReplayFast.packedGroup 6 0x79c29b85350a4e2f425f5cbeb17f63b32614c345015a460a5f5c5ef17d5256e37686df0dd61b5c0a289f312b630a2616c0cf223930a60de8121184f02941534c25a24a1472611c1bd01b5306e06785e68f7b442c3de87a69827430403b4c0f83ca35a2603cf730cb640aa5f2c67b21192f468af85e68c4f0934856406380c62f441478ea504f20a3c14886d70efa14dc36f86e50ae219a47a58dcd1e221d0c052826d054a3b941188be5180e08045f7831f13e20b343134c07840228025f2c28f17c93006109915c97ff18fc33149858c7e26125fdc5f11d752e4e01a8b9297f305ac2684bf782be0d325f2c5f11f592f460318fbf17a23b341008f8b071e1b5c3be86df0d760a3413a8de31e562dd477d823101822e025e8c5711d992e3606682a690331fd42fac8190be9018e29b8063051e09e45e88571172e39cc052826d054a09545c68e9c97a3018c13c828f0bde14dc36b86e50cd22f445cb8ea91d0a39cc052865b049609b450882a504a92f462b982010dca1b5c3348279051e17bc3be8bd104962804508831f0656196c4f889451e2a04945ba831697a309e414782910bde14dc2aa8f3f1b7a3bf40528b7504da3b5c14d82351785018e36b877d0a6e018c2b88ea7172e3a5413a824b071e39f4052826d054a09545f58a0080c71b5c3be86e50cd2018c7538e951d9e09d4125838f0cb639f45018a9704aa0a945fa406384022fdc13a86df0dae1aec3be8063173a092c5f28b751e05018e2b986e50dae19a436f86bb0efa14ec37686eb057a0acc15d8bd1171e278c501815f241a076406682a5069a098c0e380f504060b34015812100c60c8c76f8f5b17ae35ba5fbc6e50dae19a43be8fc31e9a196c125820117dd2fd615e82b314492fbe50882bd14052fae2f98ebc97cb08d41258ede97c303345ecc1d901c52f5e01a876980b62fa43b4807697a30af45c7911b140a0d744fa4bc38afa2f0a5c6c5f30a6e15545cb82791ce62dd40528e6904da15f411a829b171a3a5c5e1c593100e203482d87af20d20eba5c6cb970822101c5c64bb381ca0b2a5d4d0b908352e9e5ce82b9173f2a641b389bc973b284c1b18a00973700ec571cae3075d2e5e5cb828f051a36925cbcd9705223a9a5bac5370a6a2dd25c7c2bd0efa2e025c6c6df0dae1afc7518ea70bde09e473980a50e8609b41528e69046a0304509899509be459c5064b81940a0d9c4c94b7d83b2036a5bccd7b0d2635d25bac2a5044200741364b738dbe0d2c1a682a5015a09b25b7cb6f051e09d478f4b6f9f5e09e4785443fa12e10fa5b5c3a318592d9e36f920696cb074c83f4b6383f246ba16ec54d05b91a6611a869896bb00ec1d74b0f8de62c3a5abc4d724352d562ad927896a348a49114b3f8dea487a59ec1cf24792cee37b91ee966f1a348fc4833a4c620ca42bc1cf10ad0fa626c83e89667137489945198a061462528c7171ad104b60968a5096570d7c9204b2989e6482a592c1cf23312c8e279914c8f4f1c143d34b21819e3c6a1cac70d07292c760d581b701c1223e15882af111d2c3600c801b21e12c1e2ad87ec960b48bc11e824b1aa92bee32991ec861318fc1844af789de464a050c0a501420aaa57ac7070cd92b9e2fd841301bd2b960b084cc95c307742914ab58d0a2ad256dc1b5035a062a55ac16108ae13cc26645ad8b5a1002554c06b038d294610c8316940f01cc3348571131709249174435818e174c21a497d83b2032c0e3497b88ea11ec72e495f8afa083a4add0cf0446048c89049518a22033c0e3485983a204e242bc4d922591ee642b88590aa51e0e0ea81d113111dae281850715811d9e2718e548bbb17742a9476389d60fd48ec8525035606bc26786df0ee51d0e052826e8e3b14348ed46b583ce0382313c34d036a0c42229c1d722fa024405e80b7024205121f4c15502f10f060e7817682f3073c0bc4295839a466a123cb751661090e37e921683d71bf40e991b12475040e08181eb03fb2efc5a441eb83d610442038b6d0206090c2868511199e344c67b84bb08262e9c68e8ce70bda109455441eb8206090c1da83d68207040c0fe8247193e1c9c08181eb03fa2ec401e818f15e2321a123c10303d607f41458bb083fb0504121824700ba07ac0fe8bbf0e4e0a545ef8cef16aa00cc2038cdd084a20745be87ba852b2efc12381eb03fa0a541458bc0852b155c1218cbd100e41ac40e8425052a2c6459d8be704fe2c8214ac40705162ef2123c3d516da090c286851115f62efc56d84130822101c5d38b0716022bd457b85ed084a12ec55441fd83d6040c0fe8241175107f6122824f18522ec2081c1eb03fa040c0a08bbf0e4e2c64595829516a907f60818141075a14cc393895f0841040e12181030282156c285850f050214cc5938bc718a6010412281fd24f2499432b8afb028612da081c2470206090c1e082270282156c285850f0a661c9c5ef804103fa49e43b586570e7612dc099814324f62c1a1e0c2470206090c2ad86d90a1e06cc28681410a661c9c17982ed17be317c1cb8c4100820914874860901d607f493c831f0c4d091e2b890950486091c1d683b504a20f6a12cc6fd2459040e081824b044e09045d485712129040e08181eb82820a02081c243028211a429981030a16143401a804115c22f542fc81830ec5040e2ad839f031e) (q (ReplayFast.packedGroup 6 0xaf44a4494f92d60ac44a74cfd98264a6a676c0bf20ad206631f83250cc51c7e38088190a39018e29e871f00c607ec66ec09504b91d6e3ad8138996f415c18a80f981f2071a635d07b0275306e222921496eb04ec83d8660949715fc525471f8e3e2dd40f28c1a96eb1c7c0318c6b00c6278c145871f00c607ec2aa829b20a20a245ba8dab196e0ec46e98bc316a132de14480cd0bca03846ec81e70c4d30a60ec80e08e3f1c7c0318273051630a429b85350aa2179c34b84231e3e0ec42258f190f9a1eac1634c298e3e018c139828b0a6e154434b8f1f0be63caa38fc06304e60a2c614871f00c60a2c14386d7196e28040f380b3018244dc8aa899509a613ac50981cd141a1be466cc15523aa47d265bc063050e0a2c38f86d7057a316e0f380b3018244dc8aa89930c02134c2758a0513fa1bd433b815523ea20dc3ab879b02f6130408290e90952250a38fc06304e60a2c38f8c29848208a411f8c290172010c77d853b19f930a66b18b751abd1c7e03189e30182336466e8273050e265438f8a01141e1c14066853b0dda1bac05c80bf19da30a48c18c5b038e045c09089451976460465b4ced817e02e4059853b0dda1b7c37586d701c620cc03290570056071c38e8163141a474c4fb471f83be251406c81ad141e278c5008cd9019a09cc14582870aaa1b9405c8ced171a460c1a1831913e232ec08c87a70f421d3468092190066016c38f80769a0332ec76f4ced8aaa2dd46b18033076249cc78c4cdd8bca09cc1458287057a0aec31389ff13261c0466e81cf019a02cc29d86ed0dbe1bac05c80bf19da081c614918318b6071c4f78117025e27ec320922d0a3a27f43f987e10912113c268840b249133b678f8b751dd9337629b86e5035a3c7c5ba874306863bb418c8f3513de0c0c7b94cd993c6179414d827305160a1c7898b751dce08a466c8a0f132a337436f86d70d7e3eec2728a1299bb15542088f9d17863efa66ccfaf0c4f0af4313417b82f606540be47598a061d6459e4c6b84520a2c828828916ea36aa633c15321fd30ee0cf817697f7139459290a7167d257e88a9097054d087600083ae80c7018c04a821c8fd302c420d457582c60202031c21d00c61b5c2ba8c0f13c6257c6308b5119ba2dd412580cd17d603840ef87e91975257e36b86e50ae219a4171895f17f60c4c049831a97f71b9436b89e3019a1b7c3758833062a06b4070495f8dca1b5c2b8866917de0b8c4f180cd06a633645ba831301c201cc0ef81d903ce256c4af82b912d626f454886fd0279257e50089f1128a1bfc08c8cb68aeb1b5c6078063043a33b4021853b0a6e1bb437589e301ae03645f5895f0aea2e346148743014a071c62d81211976092c1188e6c8aeb2fac5ba857501260cb43198bee8aeb31ac36b86e50cd215d45f78bfb0cb6319a4afc29b008614ec2aa85350dda1bac74a8e9304f239c45ba80a51852399c0e382350afa04bc61d8e890b26017c403905b12bd33b636b8c0f05c61b9436b85710cd2010c29d89e301ae036467680b90dda1bac3728cfd18520c4c0e38121063533f636f86eb0dae1b944198065246533b606c80d70dca1b5c2b8866917de278c171804300e60d4c29d85370dda1bac4ad8ced171a30a41898743014a071c1b7836d022e04840978cef19f325ac15c894499df33ac5008a87137a292454c81cb0de604ec83e8749046a1e1c1854ced8dca1b5c021853b0dbe1bac4198065017248ca675c6ff196d087610e80de99b333646e082771e0533769138e9499b30a4413c8dac843b087466bc6d7181d087610e820104b9256e8258f730bde3dc2313c9f9088a27fa10ec0630c4e278c06683530a761b94071895b0fd20874503c0b92469256e06680e303b2077c5e8829b07622fac2ba83db1ebe256c18d8e871a9e48bc7498bd71ccd256e503862f19763132313c9e30a761b9402682ef05c6256c37286d70ae219a4171857317a214dc3134cd3937a330612c8a8a865b32f415c832d12d532f64a2832b140131b603682228c4f278c066829b06a60f6c07181ad03b20c5418d8f5f171a1d0c1b7862718da313465e8d6d046a356a65ec24d04663b72626ca01141e26546268a128c4f3e2c6b78f5b0c4e2f5c76f4cbb928a280418e89f092b7077c8b5895a97df2fbc15c82bb152d31b615e82bb0b762812630cc6118d9306e29b85352142306c0704cb783a245e264ccc991d5d32a675e82911b3d326613c8e74990b13c435c4c4d89ca1ef24f1cc4d057a0acc15d89e298f705ac1a84c6b98d63b32626cc4d14020ac44f44c7980e2088263bcd4d046a355263ad09b00f931ce76382791cf108de11b839098db39f413b8da498d709e473d4c6784f239fa613c0d1184d2fa62be8be920ca164a630c29104f2364a617c6ff03a230ba62fcebd04f239da62ec63f161d30a60db8c29054d316e62d81bd23e5316e37686eb0dca071c8f8831898b32a2c26d8a9898a7188433b8b3a98a32a441588a30989b0ae41578a228ed300c43b44c3b8bca1bb437583cd212e007461d4c438bde3f82620cc431881311e81085ef204525ee719897b1cc9310e2f985f11cc5310672585ef1c91281e36b86e5140e2c1261fcec5046a39aa61ec3b10ae930ee037918321220a9a61bc2e7062930c625491ea985f48ac92f839097f741c432d8ece97a3) (ReplayFast.packedGroup 6 0x27041c0863f02322ffc184880124c230942c5858d01d219d41054c1b8e020af436589fba24e29323b4c1d31ba61fcc411870113f227bc1918c1b02321da20f5c2bd05763c6c2ef86e503d61544899894283d71c0415e82bb1e36144c28185e50dbe173437281d30aa2414416886271ba61fbc1898fe1210a0a940da89fb06a218f40f589f524c2113c502862d0c3144ce04a82db819a038c06f81ad05b543fe08290fea24f046478f512190a60c9445f4f1ba24202540318d53216203343728f1b074a0e9c28984b707b13c6e1d383ab1e36128a890c5db00c6354c85885512237446c47782b91139446e15d82bd112143ae36b85e09df704948b5814505d2097261fcefb049a30fa874c4130bf5114e08784528f47072c3d18390a1c713ac26650c3a1863f82862c351036e341668285fa9877175436f82d521891f1e08281d106ca139c3e387a38f421e8c3a687571875437e08c863f1bf905760d6849e82b7030427e924d02ba056c0408adea1a34254102804701bd43267f081ad037a04a407180e101720202856c15f06da42b2862d0ad0696059c13650c3812a427a860c1bd01c142ce2db85faa15b175436f834d069e07e416a826d004a43c2754c4e71d51427e0de80e2a137138c4a087f1210e096c091c1df0dda1b7c37586d7219e0894034812322da071c0a280b302a204040ba50938dae1b94848c6310cd1423e257923ea11704146fe50898b4a172a83fc15f06da0b341a6507d83ea07e4189507b8b5e1a5a61dcc3b027141c62838b330cee41963f3883a8bc3303c4f145dd8bc21772830c2d50699417e37986210cc1216683d8858a0bb02542934f0b90463c2c30d9216861b113c1868618a0a3084c82842db84260c645c682db0e8541660258114826302541098131171a0c6416d874301bd20c62718830861b0b0c16a830d0e86081c5c6505185a20c4a825c09504b530361d583a7093510ce08c84330ed330343b48bfe96e70b545b9502b8dae1b94255866c9fc30b4418a4f8b89d61322785c641023e1b7c37287e10f123c2a7b8c2d122d53cd616d834c9e3f074c082912512813c6e0d680e29df730fc11f8ec49aa707dc0fa8b8c987f1b7c37586d71aa620cc77d8c3e9e2b04bc2504efb84823bea785c48923c2113c16186189df708a477a4e758c5219a2582c62b17a1262e4c58b049b1b39d45134c5f9b1a317a776c3590cf2188434f4ee58d2e09b4054916c9dbf13c42674ed78126037a698c4a11a62126a767c0a904d9399673282b1055e2812732ca27057227b26c6c28b1cc931ce6c68c729d7719dc0aa8ea98d3e39fe8b181769ceb18845124e659e3e09cc75e4e4b9cca0abc7254e6594420ae44f34e6386c60cac3e34949a37a495a49fc93f05720abc4a4493f927e0ac44a14e4b856227fa501ca0305720abc5124a0393d60ac45014d8d84e60a2c7924d539aa609046c64d5d848208a46ae4e49a2b2449a719c24d046608fc7364c61a0a23182587c45120391b2e0e98b0f0c421b2c59d44f589ea454a6fed2850cc137b61a1826a9ba71bf428e4517833e05d484485169b8317142fd4c67820a1884633406380c617ec2e280629b5b0dcc8d34dab83961bcc2728da7a37a1a8a6d2c093185935ee15d82b3127d35b608f84889ad3309c8c14d55822a0bf2684c32513e128365068a1104b226523b4c769184933e673f82771b4d018e36b8c0f00c53306844912c989b31346ca82731b59313614482771ce12f4636b86e50cd110ce08c86fb242a48642f9874f104e2ffa031cbd108663304031809319f1018e66089e3019a018c36b8d0500c615a436b86e50cd2313265ec1d9229131366aa8cc117a2020c09989e3019a10cc03980630ad21bb415c8bef197a35a408d8a0b1a1226541b08c4c9ad333ac2e48b9c9aab2f4466089e30bca033421980630dae34142b486d70dca19a46aa4d5f8dee13848964d559522020c099856b0a6a2fbc1968d55079a356e25b83d69aab1bf4376808300e634246a6c13d1379351627585209a830cac18e8a5a9a7f0a1c692c28d1b4110ce15e8cc113c603342f28bd100c615a436b86e51a0a19a415d8a030df6024c4a189f90ad615a42db86ed0b9a27fc31381d31a7234943f987ef0fb61f1469f83d700e617341da8433204a069432d91869a7f01cc5018093128627fc90a89ef01060f4c25b8771089e34244c9813d020a138c32d84809a13076468480e09a77111469cc1d30e3d34c609584649a0b1ad420a91369a03084c12a4cc1812a2f465e88cc11a62341468080cd00c60ae42b4911d01c607644ca8361197a31362e48c4c997b1b5c3728cbd0cd22fba69ac2cd127933065e880630ad21b5c37286691a622a446828d01019a018c36f8bef01be038c2e480c1082a103405981ab153226f42678367198134c615e8d309a6706d418c47218cde1c82698cbd10576341468085e500c6189c4ff85e513f203342b585cd01be038c1ed80b3039207641da8d2513261fbc3f887c5210e10cc0d085c9140a2e0459e4d2b839e0d6c89d4d29899e13240b290c4930324e49168980981b074c6064d258e021472633cdfd04e637b240fc10506b6319a3c5c6fb023248ac40f878b0be61d3c6068139020a26ea68bc4ed099d342629e853b21253036606922a9a0b278c680c0630ada09724a7c94f0566))) (q (q (ReplayFast.packedGroup 6 0x5d637e817483d707ac8c282bd02620acc66b8a25065a0c9416d8a14865b04c466b82b3057a07ac1968999057a0acc45388a50bd2056c4f1432d8262335c15982bd1442289437d817485b717a44f186e5025a0af415988a7114a025416d41eb82621b5c0f58c0f17e907ae66b82b302620af436b81eb144e44dc84c84d309d636344cc8a1f03960d9c082920f02aa39fa0f5c5e902620acc15e86e519ae278c5108a27114a229c04a81eb064a285409682db940e037a0f5c5e913c6025415982bd0df6037c060899906ce21ba0bac1d309c621bc08289411e3e0a343f8819f210e05d2098c5db03d6154409882db12d6261c15c905d12890b6e098855103d60aec15e894320ba25a2098c131230a1c742a881eb0bb6018c5668a910572283c04a832b0dfe354c2ed891d2162177c37281d1019a038c16d81d914b2275c08c8361020a2b42168c361020a13743d141318aa2176c09887f50bb61b5c2a8871d02620cb415c832b247e41742528527173a282c03982d0865b176c54c85db152e173436b86df0bca1bcc53e850903ce033491f905d094a0384292832d0c422a1c205863d242e209c41087e324c248ec531844f17f2439a098c71d0aa207ac2ed85df00c61b94566891d12362b3c54886f321620d8c15c832b03a2283c1c887a110461bcc310905f242e18fc55f813114b11c7638e918500c6354c15e855103d623ac8588a93057627fc38e85df0dca033404a82db01be038c52380c1017202fc0e481ab064a1e2c103918312ca24f2418d2850cc51c7615e82bb0aa207ac36b871d213227fc0ec80cd24011fd682e8bee8e3b018c0f5855105760af438e87f520ba28123fac06303d6154415d82bd0e3a033436b87f506a641742dd8c5b0d691fd62a880630bb642240f582bb057a1c742dd86d70fea41745c747f5a08a3eba38ecd530bbe1b9454989bb11d627fc54a81cb21620d9c082862109ce2cfc41a88370e9a1d5c0bb819f027204dc192807305b6291a316c6d72131189e37981cb020a188486f45ad839645ba28bc67721f90c66192832b14910b4608d8cea83d7176c2ef86e51e3603340f582d1131a15444b582b9128a025416d80e312b2076418f893906130d8427187bc85a307ac0668f1b0bb61b942a882d1152e2fbc382809520a2296c6a0811901c6076478f89da85a315440f58f1b0bb6189c04a832d05a2025436f86d70dd620cc5c68063011608142ed832d010601cc066854f0a9a177c376830901b2030405c8743032600ac16a816305ee495449e8353022e04ac6774309812a1b7c36b86eb10662e3403185db0116081406685df01c2145c21981d92386172c35b836f04de42e4011841907aa045461f8e111efa36fc0b8899485a30b4403185db012a022c102808300e603342a7854d0a26179437686df0dd61b943fa80d9018202e4015905701ee1c7418c86190b5a0a94316908909fe0c223fac6fd019a176c07081d90fea0ae46a647f58dfa20c2313c55103d63c6c2ed86e512aa414431383251a822922313cf1b12aa037c0668513017202fc4b2825d04b6153c2a685db0bc6179436f86e5054a0854015862705e21fd2313c0630c4e42244b7c96f051e09d4781496f9dfa09e47a649658a9e153416b82d523ce00aa4aac6fd0aa207ac06685db00c60cb407180df03b242544c58831940226541b0886e8feb186422d895f096e0f7a313c62d061917d682690b48a2f0a1c1468d948867489c9124309882e0f5463941eb85760af40f58309128e45c44b6430983d61c0415e8f1b0a9e15342ed85e50aa22fbc53f8095088a0c240ad89bf0c5a037c059830d06de29940a9810510610c3636f86d70d76105435e4309857a15440f58f1b0bb62fbc2f28a7f088a02540e980cd0dbe2a6c2dd8bd9137e0d9c2728b5721b22a3433c8a6505aa05ac12d82a506a107ae38082bd0576033478d854f0a9a17942e681eb061215444aa8963128618fc2228095086617d44b7815b1262073c1c085030b9a14743f987ef0fc21e24400862d019a177c36f86e50a2e037c4b2811f061a12222fac5f50c4d1da61b689fa8beb16ec3808367164a2fec3fa865b0be910ce15d8309057a15444a180950bca258c22281eb12aa1c040668f1b0a9e1534219815b1262073c31f83810a061b7c2e6851d0fe61fbc785880112ca145e07181ab0ed2259c33d851712b91da622b84f1099910ce4aa896f0866189e5ec89308867073c62e430983d61c0415e82bb019a144c2f28551061217cc2228627148602541928bff01c6209c0ec87b3128226da184c55103d60af415d8f1b0a9e15342ed85df0bca0a6c3b4809506120c94219835304b62dcc51d835d06b629340ad89a688670c9415e854f0a9a018c219815b134e43fc0a881531476145e16a893c88670c9404a85cd211229342dd8d3904ba3ebc1788c0686130a6c2f282bb057a07ac2a8876903a61c0478d854f0a9a1b7c36b83090c5a056c21989a710de0d4c14686bd09a63c7c08285168867074c6e987f310461c04219415b86f2056a439c2e304b921be78f819f21fd0c2604a8701057a033430185db0bbe018c36f85cd211221bc1a9828f04ea21cc18481d901b627ec3a18f0293f70b545fb487386ce27ea437c2bd019a180c2e68c1b17b20c260e98dd30fe6208c3c487ef0e02140c4d3887310de) (ReplayFast.packedGroup 6 0xf32098c4ad23d5048e06d86d7213a048a092d0cf0449048e06d8091223e048c15882bd01b602440ef81310dae41043728c51116222cc0cf82bd056204c451a88b31162036c50b831f08a60c244cf412381b602440ef86d720821b9409181eb1802049483e8315114e05d20f5c12301b6024436b904103d6447c51041eb81b6048c0f580db012204c436b90411446289445388a50df6114c4cc81cf213507ae048911e8247036c04881df02621b5c82086e5056623b44778123033f049418a8175828a03c407180df0096491a091c0db0536067c36b904102620acc54b8c510dfa140c47788ed070629240ba863f1532114c4de891b039e139453181230a31067e2d78ee482471b5c82088ed11de114c4de80910dbe17343f787f11002421c33b81231516094c0b58b1502fb0b8c1a84175856604c436b80db208229240488c2d0dae036c820813105662a5c14d8c510dfa05d404881df095a41520bac29b012205d42f385af0a8e3d9415986d7208229f406388ed11de114c4de838303be1b7c543811f0f162a2c69484d302fa20f458a85de82fb0d4c1bc836f137a298c271875482eb160c12d415b85163c4a098c0db0dca077c0488efb0bae176c048911d0196089412d40db8262036c0ad86d7181e253a0adc13101b6056c66b893e82b704c42ec8063012a2b9c06f83e107b602fc05c8acb074e175c37686e50792124c12e81f321e200ac16b90af04b5036e09886d702fa17840be82db056207ac36b8c0f11da23bc0ba815b02ea05f416d82b103d604c436b8c0f152e2a6437981d90dbe18843168a9103a613844ed912d14c61fcc0af836d241a41fc3a685af0632036a0bac2db0dae303c0be82b103d62a5c4de819f0dca2a440ba83190d462a643cc881f14c51e66166893d036a0c522efc15314c5067e15886d7181e26f40cf91851531067e08281cb0de60d9c31084e71d7644dc2758a8a82fb04c40cf817d0bbe36b450145dfa31205f60cf82db056204c403186d70f32303c4df8095039604142fd80df0b8e02cc54d85df09ce10540be9253210e2a4c3f886f712811e666078a028bab008c08a419fa2fe067a25cc1ab2375067e36b8c0f033e0b6c1588131097239948c489c08973067c16d82b1055e04c403184b903ce17548fe83830dae426437985d90dbe173437289b7132621c443a86210a1243c486189a7064a18fc33088211002498433b89ad0fea26e225cc4b906ba0d4c16d82b1033e0abc098806312aa21c443a89ad187643c225cc19f05b60ac4157813100c612e44aa89bb18a626e225cc79905b6067c09886df23ba46e425c833704c21f1c786837b03b203040b08db303160a241778e788f8f04c416d82af0562067c3cc86df23ba46e425c8337116a266c8c484e1137512e625c82b1055e018c36f87c7107e43c43fa89391359266e09887990dbe47748dc819f05b60ac41578063096e266c19b8261116a3c3c8c4837a933712e436f87c7107e43c43fa8ab513591e660cf82db05620abc09880630f3213fc4aad0ad1273462445ace4b13ea18844ed47998baa1b7c37284f310e221d44dd86cb0c4243c419289db134e26b47f087f5035a47f20cfc6d7181e067c92981e70396176416d82b1070604c403186e50f3223d44798e65150243c428480c7020a430c5268325023204e43a4872902aa13ac54747f585aa31ea3ccc2db0562018c09885df0396067c92984d30de61e640f385d523fa0abc27587f5116a067c0f381310baa47f40b68063161a18d487881f3004e045463348b58de6072c47381050c423aea3fac1e70dca27ec45a8627864a189a3ccd19702a61fd43cc8291227122d64fa90c3147520fe1d583a911ce2fe4468419f80c604c416d82b119ae177c0cf47c783ee07e44728c7b119d177e2ea85d706a60d6c1b388f511e6299c61d8552833f335c0e582db056204c403186df0dca067c54a88e911d6392c37984e70c4243c40828ebb1512177c9438a8508ae02542fd80df082a25522efc8eb11d20c948648a46833f1bf40e581051282138c87f87f30fe2067c3a69087026e1f1c0be42db8bbe04c40f582db133e335c8c489e28f8f01cc41f42db8bbe07ac09887c7146e46140f581310bbe28d466b82db0656288a3e3c1eb0262177c51a896519ae288a2efccd722fe04c403185df14061f1c8c489a08f8f28e451288b7116a43c437287c7116a22dc18e90c914311da60d690c08bbf24e409885df24a6463c26984eb134626644cd86f303a20d8c73186210cee2da22efc9390262281c3b485df1cc9281e098899d2312392a3b4c9390262018c3b4832b06c61b2a3b4c6df114a229c6c6899921e2276c3b48a1a93b719e41ae8b3a927304c449c89db24a6134c2758a07144e28bc168c6ff06560b42503c3670de6072c082862112ca3aec50f49fb8dbe1b5c16a90c493b72884519896586561f1a49cc1311272289c195817492ab1034264493983961bf4272912d0ff61e9473187f1210e0d9c6c68dab020a0a440bd491b89ca465c3fa879905221d5c69547f586ce465c04492568d47074c379836709ca44b43f89087102e0414310817b05221a8a3d1c50317ca215a3d0c32518b91e2e26c81551079036e37686eb04da029406481c701b6045c039813a8e3b0eac92489188bbf46244d1432d89ca330459e42db9462)) (q (ReplayFast.packedGroup 6 0x1f3c3e087a9088e0ebc2f6800307da316a295c5390a12140c29584470bda340c5ca8d1b24d232fa295c5390aaa142428287cb0f9a41b43d583af00060fb4633852b081633249348ca6962314e42848503162e15b45a985ed088e1f2c83583bb08f611bc5884c6b877a31762f98bf497c714242828be2877b20241de8c5c98cf102c5bf4b1196822c4459a9269168d31765818c5d18c711d46934c5d8aaa11bc67f8539169e436c23d8b90969f142428284c519aa1fb43d4906d18aa0fb469b809d082a2d3a295c4751a2233d42958ccc98471eac3e68ad58be2111a1decad500b2019c28485070a0611243e5906b077a32e256ac5550a12140c56a8c23075d316e6968b530816336a56ac03f007600b429e853b0a022b545a78b9101b2035c83980b90055315e053802a983702940154b9988ea11ec65a8b7b1617050c02548099a7a202460d8b0a90131424281844918c620245cc81350faa1cf4124807a98ab1424282859d07d5314e03b873d0fa931163db87cf0891306e62287cb20d6306c65183bb07a233121ddc5090a0e0eea622cc451a79306e4048b99007e306a628c3af188f1eac61fc7cd187d2f8e04e83ec9013202469e4b598bda111a404c80919462f8c6708b590f9631162848503187f17cc2234b598a12141483683eb07da167404e8d4308262d6261dc0f300552f8e5f18c3b1a4125861d283b112c130ee6a188091946142428385031a7a17b41ea83cf088e2c2c66287cb20d649b2616c32b1bf930962528a9c97c720242028ca2901320245f185090a060b1c611c7ab18231f342244bf58a12140c5fa48098a121414283850303e601446118b591a7a156c6088b0b0be6111c3e587cd20d641b43eb87ab075e000c002880907da331467083a700ce029c01580f301e2342c622860908a9308e01d8c1b8a12140c22487cd0f56474469e4c118a12140c22487cd0f562c1c69e414d8c120b2203fc07f02993026380851a980f0e2432486ee9803176c5744bff86f21b025fdc0630bfd2fe667c828904e636e25fbd043044918561a391f68c27185430986ee97eb0b1c5f28446811302241a04bef8de619e48ca80890d3d2f963e787ac97b3183430586ee822719dc26d869a821b043408991128c8b315c62a81c68c871914321855297af1c4c83b45bf8e1e16fc3218e74973b191c5c9c3c3108a06f42204b8f8e2a17fa5b9c647094101f622e84d080f701f4000807a96d3128418480bb20912d5e2d48400967f4974015911300ca0ab2114c229047a3b7259ec54d0a9e49540154a418ad229042e54b3b87520e942a4853b0b96105a594c5d110012c9627c81dd0962148a58ac5350a7e172a081c103006d12ce0f184b3161b1c443004ae98e1e17fa540c05d0bde155c1268cfc94bf26dc52f835f150126fe1ac89dc907f26fc41f4221854a08824dcc4e309aa26e24e9c4e309aa274a568c1df021e49140c4419789aa065a519c5671465012e0c1804a95971a0468b4ab58c9a3f8254dc64d20a12a562e9917495271c448474a8f8c9a3dc227ac68109e92a362c48c7895171a245944a8786e247ea105c1f104151ade35b86b105fd2a160238a66844301941104a718ace2ba2007c00f0169299e2b6820494cb0dd48d64a619352442451e49bb891a03fa4d8c9b11375296e0ea81cf1325293604f8c1080bf0dd47ba401180be0042523c12121f1290e84980da94773d7c1ed4a399c0e38642378e0e946b38cc6ae8c76946715842ad8ecc8ac715742b185671ff108862c18220845f08bc0208c08892f125c2684a2f84762f5a513ca2708f611c47bd4a279eba11cc7a94a23894612da025c04b1079288622881051c85287e15889e49437155c2b08fee83d70a940f54a178fda00d463a4955a07a11bc81740f983f203e230bc61712a9282e1ad8a3a9377282c4dd425399520a2c6ec8289195107360e6825294170d6c53049ab83e607fc01548b1864a437a2f3c8b11355094e2f38252940f0d841aa89b291630cac49746ed8dda22c4195912093f7074409b49c194b20c744c34767820a1d9a4d8c36106aa26c249bc0b919d90f661d383a507b107362f381d1039a24da4dfc9bf06b20d944d849bf94e20d5c4ec49ad8cf2054c73f86a0935726ac18e893a8ddb1bb443049a38c4213848f449a180be08424cec11b18d6485a4cdc4e72285210e379884292c343942a9495d9bea0a746fd4959a04a196c81040f981f200aa4aac0fd08c9254e08790cc929306ac29249399b520a746d9492f92620c7c49748b592ba0c7c4a948b1a2420c7c42746ed91e20c74465457589ca252207cc6ed0dd603d407c416782ce15d2381c703072100f6020803d1c61229637f8390907f26ec530835f152920f607981148b0316041e6481f8bde3eb23fac7f50be617bc6c447f59b0e17c46c847c9819e10f23e3c959063e25aa3aacd4112c11a8e62385f30be240e22f3c1d50bcd18b65488c2f14b1179e0e781d3126104b609692328bc33bdc14e8f24833f067c4dd45df835a308a2d7ca99137a0d7c5314453825a0b72184cc0d1e290b6e0d6909e85af1f24885425392d2072c4dd419f93ae0adc4ce41258ac22e4a091c6ed0dbe1bac36b812481b7036c0918093033e447c87541eb8b5e09b20cfc0db1dae077c0498da50bae038c06585fb082605d61ed83e1095a) (ReplayFast.packedGroup 6 0x141c2578ab68097202428285070a06012c0578ab709ee2af431084af157502be28485070a0613ac1fa8a9e814f2a8c3108aa4813f0f3c0538c968097027c25284ad077a05cc205804b00e62b7a025c5050a0603744bf83bd02e606d40168809033a069c364804b01f6119423d81370e9e209c2558ac710322ad452b404b81ba012c1de8173015e10040db81b507890ef606e85090a0a140c0d681af0a3e2a9c1de83c5878a2f4c22043c58dca10dc25143bd81ba142428285030a3e2a9c0d7848d0882202425585050a06147c563862114862b220b9c0dd02e6185c26988090a0a06740d38503094a11ec25684ab12fe2b1c3108ac909fa24f44e88a6f077a04e4192908514ad0ef628281a3033a140c3a5908702ee44041a98f75151105ce01680a7101103760168809013e1314053c46f19fd027e0168403192d006600c8027022901ae00a85d480970fec02540518e1217f2025c8090a12141428183f7154e129c27b8aab0c422ab2016c06b00a22024025802d013e2cbc5dd85ed15a9027e148804a80d7027c1e7806a80a3027c03583cf1012012c0168c911012012c0168693013e01ac2f685590762142428184470faa1f343e983d30eda204c4068aeb0f0a16f45d784790a5a2ddc2c98051044e081204fc809009600b42f685090a06029c04f8c7c814f012c2f68ad5014e01ac40485090a0a140c1ea84470f961f4483587eb077632d45778ca70d2611e45a9840709d22dec5da8b3502e60bbc63440a79012012c01685ed15aa037402585ed077901ae025806b014d027e1dd809f0f6d037663e8403194d029e2f685090a06111c3e5906b0a7101ae404804b005a01ac64680a71a2211ac67a40a7809617b456a84031999027e3e7844680d701ac404804b005a32342f68ad5199a31442018d1080d72024025802d191a0e9c2f685090a0e140c02980f307a22bf456a852b16a633345a38bcd050a07cc61085b3016200ac1e483c504da015482e8a9e805b17b42ac8b5917ea2b543e587cd20d61eac1dd847b0e621fb423a846f005a00ec58585a30752029c0358bcd19622e2457e809f19e901ae23784750fda01ac06e840b19f5037605383a908ea1fb423d840b16222e2c57f809f83e603cc033802a80d711bc6568b9915dd012e404855915b201ac64e8d1b08ea11ec2378d2d172a340c025848d197e0eec83580dd0f52336c1d7803b188d012e07985070a06118426284eb09e2106c561804b096a1884560406b80d6105456c8c4507e632442068c8110121424282809f0b36151c1f586950aaa1efa04fcad9188a01ac1f98415081a3204284850318aa305c04f8c110f7d0fce2068415101211d461f8cd081bb14242828b1680d7311456c88090ab21424282806b083211241f980dd07761edc83587c10f520ebc001803b07da2ce21f9c8090ab211bc57985090a060ed424683f30bd2111c3e687ab075e1fb401d8b0a87e720242ac846f15e630fc404847b07620fcc5bf85cb01e613c42304af3968230a46644449965e316c64040dd966a30a4653406b988a2b64404840915e632442358c8908f22ddc07985090a0e140c22487cb20d60eec63e848d24d211842a083f507a62a7c0f380dd00d60f32579c55908ea2d2c01d83af15e61eaa622cad91012319c6228409191a11d46884c458ab23112633c40d191a30fc6664c45991a2d1c6148ccc95b33114209840515b22d1c6668c5b97c61efc579c7cd18b52b6662d87cb20d641b45798be315b12bce1ea850718ce2bca56cc3d50a0e2b6493683cf1669319e93683cf194d316e28485030891315628485050a0e140c3a18697228a1fdc54e84a5154d311668d85090a060f3c65f8c450775314623c8b88988f0f8c62d4c3f8ab214242818c510a121414281800307da30fc3df4c2980762f8c84183ae87e711ec23783f296172cd456c83d3168d168e59c8cd119922bcc6668b0b16fd0fce2a385a91992329c666926916fd027e2848505013e168c1f94bd38a1214142838503156e0f0c5534bc5816e30a25a9c5ed0a12140c22387d50eda1e1256ac5090a06315422387cd0f7d14e61dd8cb08a5714242818407088e33343e5906d18a90ef61dd87b70f9e1424281844687630ec429583bd15aa14e42048c808a7315b45d78539192d2b5629583bd0a12140c64e8b53178a1f2c56a4bc5a0da31545ddc40b19012d4e1de8b2f05223272295c3bd192e0ef429588088d2b11ac23c8c8924d22dda295cc8d192214ac2358c888aab1ed41dd8c7c8a73142428285030be6111c3e587d320da20341f5852d0d2914ae29c8c910a5632742b68baf08f22ddc9348c7d0af60eec83588070d2914ae28485030bda11ac2238c890f9641ac1dd8c7d08f22ddc9348c8c877b20241de852b16a6155401f84750a7234b45c58b590f96344483583bb196a11bc9348cfa8aab2d4c2aa83af0f561f345ac84751a592d66284850316b12d4e2b685090a06311c588c2c708ea2f4a295c3bd101214e42aa85090a0631ac295803b08de0ebc3d487ab20d641b43e683bb17c6111c2f68b530ada2f145da8bbb16222f325a9cd03197e336c68d8b11898a123422f452b901211bc40483bd18d62c4420a852a962f1edc83587c10f520fb400183ae8a5720241de8c6b1622134c58b83bb08f614aa58bc5550a12141428187b720d6))))) (q (q (q (ReplayFast.packedGroup 6 0x64604f85090a0a140c55384f3005a027c28485050a062a9c2838a9f06420cfc367819d034e1b2447d88fd088e0ef454585530c9e0ecc1e3819109422da41798ada832323ec1de88fd1516154c8828975088e186c255863515621a0427a8379080a06448528101185a29ea223ca8b077a101c02780bb09ea04bc31a84ab12c10cfe060802d013e14242828503154e108419f8a69088e0db40c844478d1a058417982ed06990cfe28385030a12027c54f88fb005a141455383bd064223f454585530c9e058436681a3033a1b2419f82f324990cfe2db861b0316064456d81d703b60d4c359897514f62acc34e882f10721e543d2833f07220b0c18e831514a50f0e17882eb06990c86016856f0ae215a41908d37193a31745ee43218be2027c01685690a12140c2fd8aae856f189c4ba415d9d520d3441f40a78e1e1c2431a409f813e029c36b84e8826f07941c9409f814e1b5c28285070a06027c55b83c301f5027e28380a70e2a141409b8ab90be200b404f856908ad027e053870b02ba195c04f863500590576053815d0a0a141c2818ab70e222aea0aec137014e1b5c01685050a062b1c3328b9c826f029c25282b6813f029c36b86d5005a186c308860f02ba0c84388870b0e32027c09b433386660cac18f89568667259c1928a44826f1b543678505033a1b242838abd15062aec22383330a0e14145418137063e45ac52a44478a0a141c1a9836506b227348238a6a88831a7c3cf88a486430574016860f014e1b5c36a85050a0e140c55b809f8786027a0aec02d0c1e029c36b86d307ea10ec0ae8772813f027c22041378a0a141c541832b12f1029e09b9137014e13dc09b40a7826e426409b80a7088e0c8222bc5f31a6d111e09b8763005a115c09b80a70c361b3428281a3033a1b242838abd088e2a0c84e8979078a0d4c851444792ca42744bc43218a0a141c3b189cc826f115c32b80a7005a14142838503156e147c1908137139e0ef431a856f0ad20fd420b43bd8c1a183c57241378a0e140c561850109ce2b4c09b85d917b2111c31a41378a0e140c2828ab70d9a068c0ce8abf1586186c1fa9147026e29b4307835f0c6a14e42b78bec8643029c28385030a3e2b0c2828ab708ae195c016861b0d9e1b340ce86c909a60c842db927d0d36180c306860f106a20bc4118795092e273c1fa840f082a13440b981b714da44ac1af9165135a2cac55f83bd08e2197c664858d1851125e30685050a06141c24b4321814e141c281851f1586141455b802d0c361b340d1819d0a5615bc83c8abf09a60fd4279841b139e02cc29c835306be29b40b58173064213ea29cd1d5215514ae26984570cae00b428f80a70a0e140c5618505156e186c31a860f07ea452c27981731456273c536835f04c22fba28fc5050a06141c0538ab7005a13c428285030a0e2adc34083f51a52183c09b44fb8d1a0d3222bc0a708ae1dac2818507005a242c31589090c6617742828ab709d30fd4253c0cf0ee5125e5918ab688af029c91f85050a0e12bc3b18aba88930d941e240a7819e029a223c5690bed10e64e08a90886f14f42a78634878b139c8e7899a814f029c25583c301b611021dec5050a0e32046448b2f01d611543ec8be2814f00b41de91c1078a183c1e180a6878b1b941e18d30877b414c36f83bd036a0fd424b843c877b1b9442242b78dae1b545c9404b82ca00aa016c02d009634520aec1b708721342053c49d093606f4372844080bf2c34323815c8097202428485050a0e140c02580a700be2adc55387f7145a0f14246843b087a1b5c2ec81af158a12ac5638621056e2b241de8a88878b012c05385090a0a140c02f8aa70a0e2adc5e983b1887610f4372809f837a128a02fc04b005a202402f83b1013e10ec21e86df036e13421d8c05f00960f1421d804b00be0f141f984f107610f160168809079e0f4c64b8b030aca11d45a78d268763017c053804b005a0ec440485070a0610dc56186250f920f3c64b83c518c510de1d584570956177448f862112450fee34084d087e710ec21e86df239504de26484cb0dbe475a02fc0a7101214242838503153e017c5598621026d05ce0b5917280bf029c025802d09e2140c28484f5138e1a042838a9f099e06ac25685070a06142454f8975020a12ac55881730656017c53d43eb89e21322053c4af094a00b440485050a0e12c40538abb12f2188455e84fb0e162734082817306562a0c0f483bd86ea0e5a053c4a5009620241de87630a12141c05343bd8e160ef21e2c02d10120f4c04f8c97169e2c0a1dec4ed12922b2a06ec6850d12154a057c5d90ee5012e28485070a0602bc1fa80dd153e012c2578aa28097012c0168d27015e0fd428380dd0a12140c54f87f914ee202428385030a122a7c3108479154a490c4b8832b02e5037606e80af07ea142428184a5026f12ac55840dd815e0fd4025802d1012129469385090a0612b4310847508d611e409b8ab2815f012c05784a501b905ce367819d034e1b2441840dd809602bc256804b005a349c282850301ba2b1c404862108ea11ac23c8ac9026f325c67f8b91080a0ecc5ff883c81f7033c22040dd809612ac057c5070a0a140c55b87f9150600b440480af157614142818507156e1b3c0d386c90c422af492184fb12f22734082832b10b2198a057c5050a06) (q (ReplayFast.packedGroup 6 0x1b8c0e186db036206e417786bb18e212645a28bf30306307c19c86450606269224cc47b170e0bbc14c8c70892f125c24c898c89d3143c3254497892e04fe38485c7027d13363848baa892f125c49d84a1819a32f224bc499092e263224cc5510931125e250898f0aa225b41b28497131213943c186f7099a025406f80b309d2260c8598cd889d306ac2fd8b67082a103426744cd8aa225b415c8946894315444b680cd057248044a3449781b6126c24b898c8937033435a871524a610542fe4499857a25b224bd05d0576251a249c49907991166059829488af1d544c64449808a30ea223c38102321d7a220c1b506990ff628d91b509850fb602a83da87931a1c83043c58e2e484c06d85fe877b186c35e43bb8c6219aa1d9ca2714710cfe228923a829b03ac0a643318dba0d32190c41916ae1082184c5670aba3d6215bc5610ab6159481f422d864e2a5a0f6c2ad13c5051e0a38fc883c742047af41dd8c920c520d3c2cf0621052e04b814a8147028c64d829104f20cc459640a3814649dc58440a3834e319493b80a3182a09dc004820704aa08b46198c9500121b6c1c486e907160bc4624866919420c0c32d8a18834f49dc60a81a7165a43741398bac834f49dc13b8c14834739647f88471205d0676297819d0c3a16420cec5311016205430f85bc832315f418182390b2a201c82d80e504220034164404183222c0404a81a3033a01045ea8055212a14dc2dc8416834701045ea81911602011c04a8a66833b0644580842107aa344a0c8c07302d307140d980e2802307b40084041806e2efc5a68041051634ba020c18f0826324c674804115e1057637b8da6828f40242379002826313940e791e881bb136c40d409f89ba473204cc6c70d8a114424484c1011b1f9c3ef407f8716178c3774053a1e217fa024c1cf227d00b6284802d013e141402980490a0e3092016c0530092027c016861b0d9e14240ce81a70d92141c27587f9094a12bc2588a77154625c4195908b1bfa19844e181011052077457b8161031a1e9455083530e05017e173908480a70124016805f00fe13ac04c856f0a4614840d5871116c2014a03fc02d00be15bc024809f0d9a142428281a3033a1b242838a9d00fe066453c861b09ee13e455689c5011a11243008b0d12e61b5431a860f2151017e0248199013e00b430d86cd0a1214140d1819d0d92141c02f8a9d14f201fc06e8aad09f227141b284491d5225cc080812721c1037627b8048811b078c4b981dd0892271203fc04903ce148a02fc049005a023429d853d0ad2017c09881ab035a078c0a3852100a61b5436984cf01ba1164250842107c20f2403f414789d60122098c1310091017e024805f026313ac291405f805a027c2848049028e0f840398199136e141c4e1861b0d9e06740d386c90356078c49981312102017c2f38b75139504c62838049028e027c28489c308b213ac016808d00920f5c1f080670ad214f429d85210da6133c03f842081bb012404c8199013e00b430d86cd0a12068c0ce86c90a0e29dc552844912e1023602481470132066404f802d0d9a14240d1819d0d92141c04680dd14ee04c44e1414789de2b82098caa50c36139c224836512e212cc5518a8f08820c7c52740dd805a182c307860d0092127c0da90e2811b012404680998e1613b4290408d805a012431a87111a89014e26686d30a4101262848503013e141c54f808d0956191c0c8802d0d9a068c0ce86c9009225d44e3861b0c622acc33683c50e260d9453d40498a12140c04f8507153e023425586470642141455388fd11f601241e380dd079206444e3802d0c361b340d1819d0d920264080813107c2014c025863105da0bcc559906f02b904c608089c711fa23ec30d8045009619b431882ed05e61c4c0ae8ab28133023404985070a06142404f8a9f0956052a046c0490a0e140c284809f153e0f240c889c7064223f447d8505154e00b4367819d034e1b245588099035606d40258131077a05a44ba808d0222051a0b4c5090a062ac42838a9f0c361b3c0ce81a70d92041484584571712294c17690848263186c308860f0c16127c2568975067e422a04cc5090a06027c55883210a0a2a9c47e88fb0a0e2a7c02483c701ba06444e3802d013213342788ab30c6a182c09884ad092625d43138ab514a504c684090a9056e294a04cc5090a06027c1908505154e23f447d8507153e01241e380dd005a183c2a99209005a0c8430786350a06142404f850509e22a9a025c169009501fe0218c568093140c04f85090322271c2838a9f005a186c367819d034e1b24024860f0c161dc4098849b14a625d42558ab1064a422a024c503013e14240c889c7064223f447d8507153e1414553802d088e0ef40248127026212745b9863507661b7422c84f123ba01fc01540498a12140c2838a9f15f6294c4e3861b0d9e06740d386c912ea012422b908b1561012628185090a0e2a7c4ba89c711f61414553864716e604ac082849716f60f7c5c8804907760c243db809907fa1f041f68b7e892f014c08a4457864a0c745588a7b0c8e1c4c33643bd8a0e140c2848a9f0c361b3c0ce81a70d920ef2223c503013e14240c889c70642141c54f802d0c361b3c0ce81a70d920f5c1dec4ab095a18d45588975020a37f4195921114f50cfe192908514a5) (ReplayFast.packedGroup 6 0xe9c1e3812b014506a62b2855b1f1903be30382ca81d3156c5e140a3893e116c2a94045874e07d42c4851b1ebd00360028e67046a3a4a002c2410451000e01e84f505320f4c022824b0cb603a4077838f001a08342be8e6b043a00341e98045041a15f473585790a5e14b432d8ec901d237a41768e8301de197432c803d0ab61ddc3bc80e50f5e001416483050602000c5fe4005808a00f42ad8005075d000e3bb87d701ca07d41e98bc9179a3ae41e88067076a0e9c165833d06760ce440188051cf21f843cd82a30916000c75a80b108923afc22a90d70985000e3bc87af0eee41b45e48bcf179a028c1d7800300760fbc6d08429032607240d4420d808a0f4c32d80e901de092c01e855b0532164c407877b041a0e3c10ec095151a0a6c160420d808a092c14c803d0ab6164c40687af100e416c00683d30cb63b240748de905da3a0c7358303043a0842006c0450cb60f4c07480ef071e092c14c806703e6011c00682f50ae20bac56e84931bfe37d418180950aa90036022865b07a603a4077824b007a156c14c8e5b05d23ce4147903d0ada2b7477c857d0606164c403905b0422003410640ef81de088472d82ef1f6d088617a82f11c4103be7648ea105e637a2074c0450cba196c32c824b007a156c14c83d3007e03bc1108bcd1d923a841738e8301d208ac76387310f521eac3d680e50e4620542c9852d0a5e15e42de82cb0cf2498441784770d3d08ae074865b1d9200fc125855b0cae1acc1d787a90f621eac07287470e46164c29782c905960c9419b810902da036c520918d06f5088632d83d304420bac1718fb6844300f401f865b0496156c14c83d304423ce4074822b0e62083481e422b87a61ea43d580e50e46164c297857d05923be418084ee841b0f4c79c824b0ada2b7477c857d0606164c403905b01ca1a6410682c51e4e0a6c19b9190844300fc125855b07a60bc42b88f2d15ba03a4770857d0606164c403880d20b603943d78699041a0b143988f0d05360cdc8c88fb481df011401e83d300ce0e9c1a9822101de0b9402181f3005608ac32d82eb01fa0ffe23890308457011c08082fb0ae205be04a820481df0e9c0338299007a0114125822105ca07cc023802b01ce04042ad83d307fe15c41758add01de05bc87a8dbb0afa0c0c2c9880706b608aa077c067053200f4022822105ca0f4c1ff82eb03e6011c2b88add09260e3c32d8657051e0a3413a80db1bbe03bc6dd8db30606148c28f89a687ff196c1468de085cb04041e982f71a4a07e41e98067074e010c01580fd08e23afa110c03d007e0404022865b0496156c14c83d3075e1eac391828d0b2615f407780a5044209d473c422184420bac13a8f2684430bec2b88add04ea3b4a077cde11b42199c6d44045807a0f4c0228ec505d60ba4276404587a63cdc01e83d3008a03bc24c8ec520760bc47d940ef9d8a0bbc7d94045806e0a641e98067074e0d4c1c78539008a159c17c81f307fe14841188ef50b122a341728f5f0442421488a843f23be02c4015923301de0cc2290c2f90cae024c09b8a010a4217ec86e87688a43280418d85fb062215b456e43ff86a60be40f98539008a0a641e9865700ce0e9c128820101b614841888313037a415c2c2864d07fd159e29c83d305ea3b122aac3530a3e27ba29cc35305320f4c03382fb05ee07cc023857115ba124c290c38f06a63bd411883030a4100f61e883d31fde0f441e9803d1ea9148e2d585230a572f6c13580a90559148e8238a87181500f614c83d107a6019c125865b1fe600f475581f3008e0bac17885711e623e5c1c78add1dd60c0c24985218a3e02544f7451fa2461df41c990b70da61c5c0d589a9069a28f41af8a5c89270e9c1888313037a415c37285850c160ffe249855307fe1dca28dcab50aa500f61e883d30cb63fcc01e851b1e6100f632d8ff31fb6092c144828704e60a2c6e88f971e2e3fc417985ab0e8600f471883370e6a2bc407487650a5e2eca28dc2e7050e3e5a280c2bb14e113ee0508b3e89eb08f453844ef84a23d7a172ca8d1ebe445c842911485330f441e9829905ca1a8c14985e90cae3f6c4ac82f51c8a11dc80f86b114810b961e983d105320a4c35185f31fde0b946ee8415206a13bc23a903a89df0bd487942e587a60f447f782e505e20bbc276d03b093311ec72b42e5851a3eca149c297047a0a4a14ccf6d0be63dfa14bceb90be63b12149c2930be629c47f7429394e23f6a141cdbf05123a4213dd02b0b01033e06682ac815f033c05741e38b561d0a0c8c6070321070e1a98287172d06fe0f19114829712d40a541b989be33620d8c7132231028e0d880a303722d145f98c1f04f2104c68c41b984ee307c93b82911a3106c60d88d1924ee307c0dc827518e106e60dc82f105de347c23d8b8683730eb40e181bf03720bcc04241b983722f2a0dfcbcb18e20a4c5e58c71036234641c581bf1689070e5e58d1f03722f2c0d88d19168a070c63882e508ea343a0e1c1b11a320e2c0dfd20304f6307a0dcc1b11a3249dc13e8c1e836306e460f81b11a3e06fc5e5828305e231c20dfc1b904fe307a0dcc1b918e22fcc14c8b44837306c468f8bf3168a0a5c1788bca836306c45e581b9183e2fcc14b8b44837306c413f8bca836311bc6798b1b187211ec5c384751a1e186c2db8009037e))) (q (q (ReplayFast.packedGroup 6 0xd3c3699076845b16dc20b41dd859a0772115c649062a06b4780421d843a3b041258e8e843b090411e8f78837f0d644d140ed8ad2019a00bcbe50895003675282351cd1000e1ac92568003000c1e980010e1e08742ff40018002000c1e983ba8003005c0068001017703340e4400d93c6484c001c00301da005c00680ba815702ac4f14003802e441c06d918d0005064608c83252431000e0018a0281db005c055800107a62a1414b8273051203b42f98dd724063c72076cddd24063c8a055c0db019d01ae15191a917b5019e85885530b560aaa01cca0f128a1d9c4ca4017874e019c0fa8c030b121cbc04580951ebe2a34066804500020f4c01c81e5181e428436b840d22821fdc00b81be808b46ac0ec81c701c202dc82b4039800202545428a8d044203347af808b0126019c0fa83d107a60e9c11580ab00d603c40768003246601140ee84970daa1b942ff803905260642115c001012a2a147af808b07a6019c115822d0c922bd2116c06707a600040458095150a08ac5468f5f0b121cbc0fa83a701b64504116802b17b6058c69a422d9ebe2a342c48263016202b48ef843f037e421430b86810d6e133a115cf5f151a07d41d3822d0cd6036c8a0822b210a420407e802b04c60dec17f422d951a08840668f5f0b1207d41d385690aa6172c326860f225e0b740df80b1015d08ae8a085890e5e0e9c88a843f23be02c45b182fc8453131427f42218b4a16ac8a0419d85720af4507412b9d420a246e540ab80562f1408a40278b5e009c4d9836514e5009e1ab89be80030254013812b000217ec11080ab00060672110c3d30d46009c2fd80ba8423036c8a04027812a009a0f6cbeb0a020662055cbeb047a256a013c12b0bf6009c06689e2804f07b40fa8027015507b604a822103da162410841ed87a6087404a812b03d908461e9821d0cd60e9c54682ab0b660842110c3d3043a0254110812b00ce0e9c3b98229079a191c0f68f5f011648ca0f6c5fb03d908a62fd858903d908861e883a7002a008c0558589151a20ac05087e90555087637286d70cd9084631586330aa507ee2b18a331d5e155c75641a38c5218bc2a94199833217cc62141999fbe17c47fc412b87a606641c283a7011602540f28c0f0daa1b5c36c870d0e2604ac0fa8a8d1ebe03348509141014232dc0fd412b811617ec1e983a7001a02ac011802722ee1a8c04a812b1422283c50989f102df074c3d040018bf60f4c1d381f3008e02540b78001181e1b543898551151a0034055812b1422008c8bb89f1064a00e4102400182de024c2fd800112d60ae4095400182de02542fd8003000228440cec2b9152d00062fd816f033a0f441e9866b0ae22b747c08f7f143600020cec0950126011c0f983d300ce000c0c8866b0ae20bac56e8493001a32ea0c8c22d142105be1e986a2802f03dc0fd80e0800f1b4c1a74001815600341e883d30002001c07880f31dd63fc47f28f310afa0e8c3048593100e167c78b80f31fca03c479886090746008c0738ad6800f3fc4775828f1f2e3d541788ff3104a196c07e81911e61000605583d1000e0f4c00b81a301fa00340018599100e203482d87af075e000401f8df71c06385c2be83030421005e05583d301e60bd44aa400787a6003405583d1043a164c403880d20b61ebc1d7803f044209e4834829b045203cc14d8593101a1ebc1d78007100e008c0ce802305ea005c29b826d1e4d005e00b816e833b0e74237819d04563c82114c3af007e001c1ce802307a608a40ce8dfb04571ff42cd826c8453008c1e98e5b1bf60bc4136826905d616c40b1834c84430884115828f045108ae17a8ef8843b0f4c006821d01560f440c7857d001208840018599101a1ebc1d7803f051e36a43b782299bf20bc46f7422188de37cc0798ef0843b00ec1d787ab0e46164c2be82911ded04ae04a8093128902ee0018a1081570f4c35180ab0256087405d8ec70512377c0fd8c728177156c00683d305160a447358da117860a740fd8e78815702ac04b8221074e019c0f9804700560874095800d07a20f4c11482910bde156c1158731007e08c45e18da91bea02ec08a4231927202ec08a895c845717bc3d5872304f2164c2be8ed28157088409585ef074e019c0f98047005617ec00683d1076a02ac05c841b0842038435a83e301620fe426981e5141e0a9c5048a0113d20b5c21a422983f61fa2110c3d320460f4c77b812b0be60e9c03381f3008e00ac10e855b001a0f4c2be8593101a1ebc5ae8ddf014a17845e1421d843a0f441e98ff0843b04ac2fd800d07a20f4c2f7828b052209e4147821d19323c14178866b1dfe0254508421d87a2019c1d381f703f6366402387e9005507ee0fb8067074e010c60d412b825607ec5a8812b00ce0e9c0218221005607dc10e4221814a087614582731e5504ae00683d107a608740958221014a40e413c8f228257019c1d3812b03e6493a110c6a30bf6106c058809513d23bd414e8f22843b0e9c10e812b03e6011c889421d855a1b0c033827b01b504ae7668067074e09e45a88e7b008602940fb802a801b0f4c0068ef504963b6a006c231046a3dfa002c12b001a0014736420d8e1e014a006c23100190726156907500c64222095c24b001900f62d5852a8007000c01e83d30116025401c82051efe0ee474840a38b82) (ReplayFast.packedGroup 6 0xf8c08a84a5078116061d283a71c7611bc7144579883e463c441829312061c5422885790afe041484e88608aff0e9c1d483ab1c7a390c2128e368af3107c8c787150052006c250452b88f637540c18e3c89530f8c08a441f8af213dc254892b06ce15fc0cd88b7070615e427b892b09d6245c33b85050a5612a42698927083e14ec2a483a5074e0ea42e585bb083647d40598837105e06e43cd880103962ccc31b88611862243a2bfc2bd124d15e68c28b3a8ae3036c21d4567874e0ea421d45658dfa215a2b1c37f0706228a278c3a7075618f427844b387520eac40092610cee12ca2aac54d0a7615242a183a7075618f431f87b90ee2213a29cc3a9075620049308677114605cc456452d9b5a0b0a1dac3a7075618f431f83b48a571bd437989268a47141c28289068a43463c494451fa4a62cea1e6c3a907560f3217dc369059a0bea003c369004a15241c9877d04da06ac003451b874e0eac460877111ed0eee223811b0776232a280c17311bd13d61d383ab023604641b842438dfa0e9c1d58661048613c631f837089df0e9c1d588a10ee222aa276c88310ce21ec440833d070619dc59444d9874e0eac44a877111150cf61d383ab0c7a18fc19e44c5920e1dc4462437786ee0b0a14ac87d052a2362261c37d0706066c45744b3922605cc46c44ad8b9e174447e80d5115d12a627c88828943427408a449f852624a224ed1ad1219126e2e88900852f0e941d5849b052e11b423b8fe489370e941d58e311c9e11a472a44998c920c4a24bc15f0691124e1a9838f03c20b0a245c6f706591166389877c88830b3418983110dba110222ac4590585107e2e885cf1206035445b43ff874a0ea41d58fd308de40421ecc4bb17e10f1e2bf89a087830e941d58ee91fe60ffc72d43bb8ee2243a1b8c8cd0ee22442172c38107062282161c3c111d6140c16188f50336229c1c183a507520fec47080c706e20b9421f8875039e107c1ec841b11c602cc16e83c70776214a21fc2d7004a0e9427e80c106410f66172843f0fde0f62172c2c311ea00941fd82d711ce0f0447583a509a61364172832087b30f0447583d910a6046c1b882c311ea0b5c473809922590f6616188f505ae239c1e088eb01260f6425a88f109aa146221fc3fb06e2066c45388e1018e0f044758503070610a4394811b10a50dc616188f505ae239c0a8815502b221d446884fd06e24932214c02107f60e942a1809302e90fee1d383a90f910f1e1d383ab0ee20b7421443c18586461447a42c58b8e0b12176c3a907560fea172c0c110e90b0e16188750336229c8c482af11210a4627c8290858b0e941d4841685870b140cd88a707060b0c47882e50de60f041e388eb05da10fc41d8797232d10fe282850911ce1d8c47042ed878e23ac17681cb10a610fc47183e3824e0f8a21fc2c311e21bcc1e0819b114e0e0c17283ab075223440b9907111cd0bb616283ab075223440b988e702aa0b0c47886f305ca066c45383830782141436883c711d60bb43af843f20e2238a21fc117074e0eac3b883e3085322fc08c8852858b0ea41d5867905890f1e1e082c311e21bcc172819b114e0e0c1d483ab0a06073c272912d0fde1ecc402926105890f060cd88a7074e0ea42e685d308762382181c3a5074e0f5a176c19b114e0e9c1d480c70f922382161ca9311d613940e786f7033600841d2854307520eac176817311a2054c1af8679225a47a43f787f10f2a421c595899b07820b0c429810108e611ec8868f53044a22fc1818df085db2a4c47588e705da0bac47142ed89ca073c37b8b33236a44b2149c3a707520a4a0cdc3c70942154447a819b08520bb447780d511c214ec2a483a707520dec2e585bb086b3e8c7d484251f5d066e21483c70942154447a82ed11de1bd406a88e10b9e142443a853b0a920e941d483ab02e6239c0aa867709be172c2dd91f5106e20bc3ab841b016605e466c88eb0336072c400885305ca12cc478442989420f1c2a888f506ce21d2176c3c70942154447a887506ce12841e3855110ea0cec47581cf227a097c47a83a90756300447888430fde1e54176919511ce05cc46842ed839e210c3f8881709ca1bdc1d283a904b202cc176433b8bb6126a182c305067622121e3d211078e107e1d283a70b8e446c1f4c09507b50f1e8c283c7016623ac250887509c6073c06a88e1074a0ea420b84f111ce107c1f490870fe214644788c0111de1114604441f819a128443a83a5074e0d4c1ad88d114860ab41ed80290042150c00d8095012644441118115059a0bda1fcc3a507520fae06084fd083d0f8e1d383ab095212721e6c85b02e621421e3c3a50752106a1ddc75d236d0ed6463877112150ebe37e851486cb1e24915434f869e24843808926869f1bec37e891c86770cec492433d90d21dc443c433b89b22462182c30509be1394489430590fa135c43d42ff89ce138443e42eda4a247d2175c4ab0c8e3032172c3a7075618fc31e88bf0ee2238a16ec3a70756049c256849c85af0ea41d5868107d50b26279816081ab179406a42c591a219dc0b988e681ab0e9c1d480d5088506b60da81ad03190a661d283ab05310a9e1d383a90bb2110a14cd02d1fda11bc81b4297874a0eac8168fed08e23952149c5d9087505860b091e28523463c59d427b927a1a0c17686bc8463)) (q (ReplayFast.packedGroup 6 0x20bc0cd8795231613ba098c523013205e41ae81970c7a1884379867913461a7c0ea882f033649841fd88ad0ba623e204cc075009205e41d383ab110a02643b88911052224940cb82c9123102660248075110a026404fc2911249026604f804900ea221404c817909e20dfc28186fd02ee246426a81971222026c3f7880102f6241406a813082f7174c45c83550335027e0248075110a0b2404f4177809201d41648884813f01244668075110a05e40bb89251232027c37d8520813f05ec45c809f0a0a0264278837f100a1f8c1968911094a0c0a0bdc4f101aa066c482831f02f61e741c881d1164a218a0bdc50501320dfc40085cf0a4105de02489190a0a233403a8885013205e4278837f0dfa13540cb891101361fbc3fd880102621e940cd831f0f4d04c604f88b8813714640e982dd10c502661d483ab0ce219ec51f891880eb01d4024817b058605e404c8925039e1bf404d912d0fde1fec3d281310ce20ea41d5867b123213440d5817706a60e4a0bbc075009205e404d8099124a073c37e912d0fe2421c1d587ef0ff61e940988671075219ec48c84d1036a054c0bb90ff020243ec431417b82f2012403a8099124a073c37e809b225a1fbc3fd87a5026219c41d483ab0cf6246426887f1210e0d5c88487a72202218c194810113e6025c44f41318f2a1bf428184f102a60dfc400809f1172066c1ab87a7063e0d0419488cd04be471c44f409f8ba6174424f8904813305e41bf804900ea026c0a983a7075604c404f86c90df61bfc494819b05860a4c92988b9120a13ac0638919013224443b883e3119a218c19284f5039604143ad4099813213d492d886282630ea41d586710cf63e2c48c409f82f20dfc0248075013613c41d383a9075604c448280d505261d8c45c89290762148c48c85d1013e2442098c179009201d404d84f1026224a492984eb123205ec19d88b882f714240a9837f074e0eac2e980c70da220143cd881b12221dc41f188cd10c6072c22341318a1205e41bf804900ea026c27883a70756173c36888050ea21e6c28f84eb1232206c488877107c62334431832509ea16b2075c4b10605026e1d483ab09a6137427189190136249203ac4e700e9026e8f184c903561b4c292407586be05e4379867902da153429d80490c6a0cdc01483a500360eac310869f026220bc3ca8075022a026c71340758a9a14ec024863502f201d41d2835f0c420eac71386f30cf21a7c4178795026205b419b809b81360e341bd409b83360b0c1cc9197115d01d62a6853b009218d433c81790de60d7c3108bef0d3e20bc3ca8b2b106e1d5c41a87db0202120c240817b220203ac161807505de078203ac07502860c0a03ac03b013604cc0f7839b074e09f46ac8eb300ba1c8403a404985ae012204fd065103501268c28179013e0a5448986fd074a0ea42e3841b07f2105c059887b09a6054c1ad8048852b027c0bc82c5076a171c33d85050e120cdc1bf83a50752105c20d84d309fa02cc2d186ff052a0c843a942c58b8e0e941d483eb09aa05e40cb86fd0526171c33d85050e120dfc162833d10ee21e41a7819b10ce174c40087ef0a32074c16e8848869f1bf488587ef0643455c40042c589aa05e42b287f1210e171c1d283a914ca0c8204fc179074e0ea41d5834f013e247448a819709aa24343b888c9058a0fa40cd88b30ba60ec448043e9863e0d543de42c5874e0eac0cb890d0ee2232431f837f07521e8c44083b1087d027e1a7809f12260b141cac3fb11f10b16281837f074e0eac22282c510f6073c0a989410ff60af40cd82c3115a0e54063885b16ca111c26242c5857a0dda04fc34f06fe05e41d383ab0a0a19ec16283b5095a20143cd83fb083e231c3b8890b08a2027c1f4441f8a0a0d3c2568179076a20143f188010e920cb448583e905ba217419281190b590fa621f887c865b11446b642c5869e05e41fd82c50b9e1744454819709aa066c28d831f22161fcc2f58984858b0d3c162844507f619ec282837f02f2065c26a85150fde200431f843f067a0cb42c784d907770e941d383e8865b073c28a87f1210e0e941d4871f0b6e4844190c45508350b161fd837f02f2065c28d863f0f4610fc43b42318b9e174c4594179846222dc0bc82b3124d08c60bc8927057a066a0bcc41f12420ea41d5817902e60b5c46e892b0dee08c42798883039e25041af81530fde15d41968795050a4652118c41f124205e416b892b0dee0eac1d4817311ba0e940b08883039e0d7c116857482f30a4c20f8921004a0e941d4891709aa05e4162892b0dee19dc1dd819b05860c8420b85b7240608c441b87b3128203044414231883e248437b86a106a60d9c1ae888311ba057c11843bb858a24ac0bc841f1242245c26a83a5075208b42c242c5858a05e620f8921122e135414989030a060e9c1d5859f09fa220c0e781550b5e1fbc3fd817903360b0c45b83950706031c43083bb0e5105e620f892109aa05542d787f1210e171c20f8921074a0ea420d80b306c205e22d7c41f0b5e24822c0c4250b0116be88585a394ca0b0a2cfc41f122e13fc495841f124213541d283a90182106c2db852d0b0b1bdc1b1910b214e47d22bcc3a507563f6423d901c89ef39342378e2c883f153429d841f24a613dc2758635122e16142bc890e8b0b107c8c780290036) (ReplayFast.packedGroup 6 0x26e27883a70756074c27a85190fe61d343f0813909120c941b8403b89f2037404c854d0a7618d40bc83a707520eac04d9031200e109401d809d096e12141d8851b120a23f40b78854813b00fc08083a70756401c212816d0a7615241d283a9076605646ed841b013a02d439f87cd0b9617a422541598756061c2498fb0807703741d3854d0a7618d41d5809b200e341c818816d09e613e42698099074a0ea472981831bb6106c04e803b0b6e056409981431b1601745d0409b89e613e406e80990a9a14ec31a817908e2026c1ca8451032d026e27c84d3074a0e9c1d48425198638ec0c1818508363e942db809b1232244c2228915235a05861b182c28137109c01684bd08a20584278892512221bf4846809a82c300b41d383ab0de6044c41b882f0f66200431f83b5088a442c16191ad093a1dc446440dd81ba0584279816101ba02642a6853b0c6a05e41d283a7075606fc310891903963f1c0f4c42503ab0fec48241cb8c42134c1d383a9075611cc2288911076204c42c08904837f153429d8635074a0eac7f580dd02c20ea41d38fcd072a114427c819782f20fec0cac9050a3623dc47e816f05ba21520b0c0dd02c2065c0af836d2499037604c854d0a7618d40bc83a5074e0ea41d580dd032a065c0df8621110a1c7426e8fe71f9611442128911076224120dfc3a507563fdc7f584bb10f6139c38e41978a9a14ec31a804902f20e9446f88d70c42136c7fb41958a9a14ec31a804902f20e941d383a9075605cc1f988df11a618847e640dd8a9a14ec31a804902f200a41d2801b07520eac06e8feb1fca188446f888502e613fc258811510c6041471740dd8a9a14ec31a8049074a0e9c1d483ab01ba3f340ca84ff02e60fec4694195874a153429d863501ba3fcc1d483a71f9a01240bc8029003613ac0bb819708a221ec2588115032a0f320cbc3a51fe61534014853b0a92150c00d8879096204543dc8195820a38d20bbc3a707520eac24283b107c6146c48288770c4e215206ec0990a9a14ec31a804902f200a400d83a707520eac310847311be05cc48c84ff08a224441d883e3120a04542c040998a9a14ec31a804902f200a41d2801b07520eac06e8fd11fae1884235847311be02647158173123211444888131095213fa098c3a707561dc446684f9021e2494431809b03a613d4192912481bb153429d863507520eac09880dd202a11a404c84f30a9a14ec31a83ab0752037480a8469013204c427c854d0a7618d41d480dd02620eac80a8469013211c472081851f56060c1d38ffd19be405c1d2841b0b6e05642498f6a82b300b40bc83a707520eac25b8771076205643798195076a244c0bb88fc832b05e43798195109e23140e98113214e14620cac1790de600b4024863f02de21541e681778856145c0894159924a218c46686fd03a622c206ec1310a9a14ec31a8179074e0ea41d586210c4611d41ff846f08f602647fd8e3d09f20374087892516ba218c25b87a9090a1dc404d906b119a1fcc39583648263153429d86350052006c1d483ab026205dc23a83ff08de11ec04c81591c7905de098854d0a7618d4014801b07520eac80a901708d211c404c8e4102b3022427f41318a9a14ec31a804902f200a41d2801b074e0ea41d5817311be188480a901708e23904093c11502860f6a06ec3a9075611bc2954099874a0ea41d58fd5202611bc80c408d874a0ea41d58fcf08de4032044c4b1022901d61d383ab11aa1dc445d40038006429c885404980920224148808902f202643798075067a0234161835901ba212419581d1046e417a06ec0490a9a14ec31a80dd09620f0206ec099011a0b0c1ac81790c42153429d80490c6a0cdc014801b022a0dec2588fb6811b00a400d87190942153429d80490c6a0f0425880750a9a14ec024863502f20e941d58849011a21a419283b2811b01d41c6819b03d202640bc86210de619e41d383ab0ee221e4851850706a61fe426984eb14a21a7c276882e8113023403a8179013221f431082ff0de619e406e835d13461a7c0ca808881bb01d40bc809910fa04c40cd826110cd023604c808d02c2049c48984db01b9049e046816102f202642a6853b009218d419b8029004a15241d283a9075618842708131219605dc0cd82e104e23cf479483391f7a060420c408d89a613cc046817901320e9c1d5862101ba056431b84a3024e276c2aa415989a6056428186210de619e41bf8801105e0d7434f41598262066c1d383a9075605641d8817b8462126c454415982620f1416141318cf207540df40dd813205e4310808d02ee19e42a6853b009218d41bf83a7076a244c463850502b203748a78131123a0a4c47e817b085a109c800417b8de619e41bf8801105e3bb42964131876a1bcc256880310460b7482f832510b903761da86210de619e41bf87e50f3620bc4028eed0d3e12b41618353235a2472046c177013205e4098890b076a244c463832d011a0372098c09902f2188433c854d0a76012431a8549074a150c1d5813106ba276c4d187b903aa043c16183731c4d05de1d383ab0ee2148c0bc80990de619e42a6853b009218d41bf83a90c4205dc48583b512260374228879b202a401c402842d095a23f4149891c82ef02640bc8621074e0eac3b883010de619e4098890702b20d744d1869f03aa)))) (q (q (q (ReplayFast.packedGroup 6 0xc7c1958329118e217444c82cd042643ba01dc1790c421bcc00880990a12001c2a6853b0c6a0e9c1d486910606023401d84c3076a231c04d885d064a417c410900f200210b4259409b82c200441d583a9009223640b9891302f20ed426186f3013214241c6819b115e174c40287e3065a0b74485403b8606129401d408d874e0eac3b8808d007712c401d408d874e0eac3b881790c420044003854d0a7618d402483a911b2242c0b98b0f122500462898011016a026c0cd83a7075605e4003809d09c20ebc3f98823011a153429d863500920e9482f832b01ba19dc1e683031fc640741ed84710286393206ec1790136066c04e800709c20ebc37e808d0fe2205c1b1869e813705e437e8007013a13841d787f3104602342a6853b0c6a144c00880b50cbe026c1be87b301320124012854907520eac06e8173059a03ac27f815f06da09b41a440eb8a120e941d383a907563fdc805903320323cf42ad857b085a07c45b585a11009037615888a2813700440bc8007013a13841d787f31046144c04d80b520bd026e161801102f2001c04e84e1075e1fcc411808d0dfa144c2a6853b0c6a012405a865f0136443c06e82391ddd037644683690881026e2a6853b0c6a144c00880b505860e9c1d587710052006c113809b24b6294425b81db022a0f0205ac3a707561dc402481790c6e18f446a8303059a45ac25b409b874e0eac00887710602144c04d832f026612dc181409b82f21bf4003809d09c20ebc3f98823011a197c04c842302f6004418087ef0f8a1dd43d985090a9a14ec31a83a907561e343c7905b20da026c0b980b50a7220140638431152a19dc5f883c7054102d61d583831a0e22b422884ee813701240bc839b108e158c46d88050b1a162c33a86730ffd00460bc8007013a13841d787f31046012400888bb0c7e05bc82f8851063e066c16188a324b60acc46d401182f2001c04e84e1075e1fcc41187b30dfa0264284804900220e0431f816f20be0c7c0cd82c3016a201433b809b079902d62e9823124b62132008c3ab075205cc0bc8007013a13841d787f1102e023437e88c50cee1a7c0088363033500462a6853b0c6a02340bc86fd013a001c27083af0fe2205c08986770fde1f143f987db0f661fec04c850900420e6c2a183a707560b9411288a10ba6031c2188a95100a0f9c1f286370c7a18e431d88c305ba128c427811703a61d7c25f815708fa12047798561007e004204ec08d02f2001c1d583a90092237c0b9891909aa0ebc3f988230486153429d8635074e02744668771161e244204ec325063e218c161809b86d20782046c1790dfa144c04c8509000e01241d283a707520eac31086230c3a237c2788173123213541d787f30f661f8404683e5013623341c0832d1222027423784bd1f8a10b4402409d87560ea402488df02e60264003854d0a7618d40bc901b0af213fc098857e81370eac1d488df02e624641cd83a70ee20b3448884511ffe122479983b7023a082a04cc099000e153429d8635009205e41d283a90756026c7f1901d204a11a4238902909ee027437980b511a623f40b983af11f213fc3f88183102e106c2db8112816b0e9c1d483ab087a10ec1d881b7037a1b7c25b84d10286254c27f409d874e0ea41d588df120a05cc1d8891908a2244204dc1790c42075204cc17901120a440bb408981d600ee003804902f200a400d83a9075600ec31088df1222218c0b982911232045451088848077001c2a6853b0c6a00a41d2801b07563f8c80e847108d213dc81484f90229001e2a6853b0c6a05e404c80dd0076026c04e80b5024e13ac044842502ee03ac0248179028e23e446b887b12320f3406a8965000e0b0a0a3c029003604542a6853b0c6a01240bc85490a86114448888d510f21ee44b2862705860bec461408988e200a41d2801b074e0eac0a380891c75049e06e80b508e2027404d803b0132153429d8635009200a41d2801b074e0ea41d584ff02e60fec4698425028e049c71d40b5813a026c01d80990a9a14ec31a8049074e0ea41d59007084a02d427f81730f92234a05ac179016a03741d3809d0a9a14ec31a83ab200e026421290310076026c0bb84b1075600a400d81151ca600fc28981790de60e9c80384251a0e134c02484eb02b219dc0aa84c10fca20bc0898c230e61056643d810507990556379802d074e0ea40aa867710ee212419e8879087648ec2e6919e816b0e9c04e854d0a7618d41d5900703d2026204ec03b02f218841d583a90092237c0b9809b09fe037423d846f0132153429d863500520e9400d83a703aa10942bf8089028d026e06e80990a9a14ec31a8179074e0ea404d8425013a18843e48904813b00ec06e854d0a7618d405a815907560274819415980920ea41d5830505fe140204ec0dd007602642a6853b0c6a026c21280b5009205e41d483ab02b2234c0b9809c82b30e9c1d48570816b153429d863500520e9400d83ab016a056423482990112432a0acc02900360eac819903108ee022472940b58a9a14ec31a802900360eac23a846f08f60a640448e5081370e9c1d5809b08ea11bc802409b874e0eac8038469201500ee01d809a813b065422888f881370e941d480c1083100ee06e804902f2134c27c803b0c4211bc23d88df124a057c1b6809b10c6075c08780c10311) (ReplayFast.packedGroup 6 0x1934229409b8dfa21ba04cc6f7123502462e78d3a80eb0c746174019a22e257a003c0190182006400384fd163a493200cc01904ea09cc05a401983f207dc00390f7003201d404d88ce8033001c89181f703e600641ad8e73000e00a415882b3051623b42e38f1280eb448c003401980520064159887e803300a48d682b110e1001e04c807509a6001c06280290032494c048826109ce21aa048c53d0a96172c04881f303ee035200cc09900ea031400c809b10e21394474409b856200a204cc091013101d60038019005201d415888ce80eb024401481f704c23c3c04d80751e25026e0fb81f3012200a4130828b1ce501d620a8074800f00a415881f7012207cc0fa80c7000e026c04881f303ee027406ac15b1ce5027614e8028800f07e40fb834902be02cc00c8871018a001c47284df013a22f40d5815106961b4c338809100520e0c0fa84150a4a3cbc7878ee311d20c1c14f86f70eb1031e03a8091818a00640fc81f706c60d9c048849710e103160148019056223ca05ac02903e607d40fb8e73053a39a204fc88f005102760fc81f503ee0d2c1a486dd1a65026e7688e6904fe3b9a04cc0c100e900660f981f905f210dc5eb81f903e606c400c82f6812323cc1ae88ce8053354c014408d8a7a152c2e5407583e607dc01d80499b2e09dc739403b84e60a246d7402983e607d40148255110d00a60f981f50009001e0b580068043000c0488a4680370d341a485b10d2d004626e84e709c62b22003c1f903ee1a341a840038006001c15e801a80070eec0088003000e00a4010803b119202342148a93121a217c48e811f03a604ec3a487870616082445982b9033500ee003870f0572303c1614021804200442a182230052227444583810006001c1d38b21220e224c4448509018e02342148a93112a212c44c811b0c8248640e987490e9a1f7439487f3065a05446af889705da227a014c073009100461d383ab0ee200a4486842910be046c1dd80110606000c00384af123a1c1478f888103b2452400381bd019a443c01d4029877600440038c01221e444400282b11111004600382c30e261924334822b05ce0042001c3bb0052001c0018429109601d460082b5109901d6001884b057e217a014c0290585006e90982c28007012400d8133000e484c161831d064e2a4c1fd8095217e01d426c888d1132192408d87050132227404485fb113e16dc270800281331c140e88073088a14743f987f10e9a205c4fd870503a2001c1d283ab0112227c1ac84e10cf247a492b85ef1fd10236175800681131c1c8484075863a0c9c4454049874a0e9c1ed4025a0da293200dc01b063a0094193807500920af44644075911600842a182252095009600d81d1064e00941dd8007059a077408b86490f320eac1be83a902e6225c44f86f90cee01d444c878b09ae21941b6911105f20d8c30d91e880eb2a4c003402580360c7419380250776222a024cc01000d0096099801b063a0744193802501aa0e340038649059a1e6424c8213217e227c37c8c01074e0eac3b88007059a12641098895075205cc44b86490f32227c44e85cf0cee06940d080071526226426b844507fa1144217814f090d009600380490c921e6402483ab034203141d48173004a02241538075011a031c1dd8892811b22b427784d722161fbc3f2913080eb001c38780c500ea34144574075818a0a9c00380c7152623f2012c007004a22e406381dd059a24140da8075093102260248007004a0af445981dd059a031c0da8499120201d62b386df03d60d42024c8a1018e0fec460403b8c920c5a014d213000d006e161836900231164003c179011a0124003832b0075001e1d583a9009205cc04d808d0132074c0bc86fd0266004401483a500360e9c0038115067a022428c87f30e9a1e2441186630cc23ba425b877110d248ac0c8823b07762192003c0492176001a024c09b011a02640e981790dfa04cc008800700920e9c1d5886d013a0b5c27e88d709aa14643f9874d1046027c09c8101052e12dc1bc8485035a01d4251863f0daa1b741de8660813f0234003817906560dda04dc17901321bf404680070092026c4a082d70fe6235c3f0809d1e3e0c9419f8074813b02340248119023601d204dc179011a00ec195817901321bf404683a5074e46cc09e403b8076001a04cc011000e0b5c489808d009223640bc90bb10fa0b4400880070092236401dc03b0585023600883a5074e0264046885c8133001c0bc842901320eec425858f22fe217a04cc42902f21bf400383fb087e21244a087f31046073c00882d7011200a400d81150aaa0e941d383ab21da198c77484b724221dc4376408d81260f6a044c08909aa138c43d408990fa1374489403b86d6448a008d185000f00ec003801101122492003c03b011a221400889250132001c2a6853b0c6a00a41d2801b07c6218c08a810509ee15fa046c011013e00ee01d81790c42001c2a6853b0c6a026a01dc03b02f21884379801101321424003854d0a7618d402483a707520eac46c84c3076a05cc4898113200220bc259842d201d00ee1d483a50076134c116403b82f21884003854d0a7618d401d808d013702242529024811b05e431086f300220264284804907520eac46c84c3076a05cc48986770d3e20d441788230966417c2e988af0336)) (q (ReplayFast.packedGroup 6 0x4aa022c007071207640a380bd016e0484188814901c6020c0224149859e04f20a3c1d9000e1da406f8b1d01c20c44041808b03120324078802a821f076409b8a0301b6278c72485350a7e150426680c1197a399476786350c422fe2042c1d9000e0c6c087817b219a05240a383d502ae02cc06b8085020d06fe4c982b1132106ee6e090d0836b06cc11e824b1d4906ce742827305160a2477e8f4d240636f20d8c7550f8e115a0d6c0e1163a03fc09e4171826a092450b4129825203fa088c1af22f5042e0858111018d04260ef80cd020d003e0078e251e9a0f546bc802f1f5d003e0078f4c80bb01b40348106805f3ed412783cf1f460bd47e18559185605dc403802f20d6373c40e8407084a3ea2007c00f07aa35e2007c00f0e8a19bc1e78fbf1f46093c416400f806204d41e78fbf1f5e3e8c127805d105a1ccc39b906b0e821e042128fa9080e100c6e78fbb02e2003c0844079826a00c403c406f8ab615ec93582bb0b21008e011806e80d7008c03540458046011203fc02300fd06ae0118612834b008c5ec41a380462fda0c7c023180d060e011897c8273008c09c40f7804603da098c02302610186011806082d3008c867414f804620ca0a1c02320e5050601186ee820f008c0e341039b0210946c24097884a0174629844a80830d0c1668aec806f24f431a4023977e050404b83ad02d2008c5898b27048e2d245ad85f90cae00dc1408103031e08bc58c4023835605040838097073a05a40118041006e14cc140855b030610540a1905901e2068c5de81a517be2e945e7860907a6053c5db41a3963e025a0a1c1410a66025c01b828102d207140e081b30376050c5e78a71048a1912005c5310a5e0fbc00583be828300dc0d18235028200da0d1c097007e068c8e8803683471eac3918107012e00dc0c7855b1771041e6738097020e33945b68b2719e211ec5c14107820e195c0b4803707a632ac04b81a319e2040c627823916aa2f042388280834711bc04b4107812e05a42fc81ad1705025e0118041012e103c083809702d20f4401180410822100c0d18cb31a3a2d246678725084a2f3c3c987bf0f6a06c42338c04836315140b441a399ce041e04b83d502d1025e0118041012e1054598810703460a245d841a3812e2a140b44107812a05a204bcc87012e32940d18c8f02d20f4c0838c7f0362320c64f855f029f167421286eb0db2144401b85f7031e17b447f8761029e1f0c00583ee8363008c0208be7081206ac60c8c9f050a2cc204bc1b102d206d46258037020608e464783d318fe2efc59880230082105464f81ab19061bac36c8511012e321c2fb84250bda28220dac1b1177e2cc40d58c8302d2008c0208c4b191e105486a83d3193e195c63f80370206155c0c78239190e16548338c1c8363008c020816907aa10440fe41ad88e233945b6847b19e106ae011840b008106965e38b2716bd06061e4811a820f0e741cf8c7e8047008c0c0846d0dc2069436c84d3020e1afc1798532834f274c56241818dc2069436c84d3020e1afc0118b6d0302322c23b81a68303008c5b681a503021b8436c84d3020e1afc0d3c2f3170906060118181035a2db43bf83d519ca2e8c5a18407199610941e78cae820f008c5b68107034e322c2098bbf1685069e0d280230d662db40838c6f0302134c36c81b3037611dc5c2839704f6142c28689b109aa138c4dc8355135d041e23687270047069426986e10db2143c28685110d72041c5ab8405004611840d38d0d08d232920d3c46b034d06960c0850b0a1a00440d284d509b627620d2c50d0a1600444ea84e113a1041e0c081a50356041c0d6c1ad09ba06c20d5cce308d606aa0d8c50b0a1a14444e284e3154d041e212810708d611a46638d23079e32920d5cccb164e06aa083c10708ea06ac5938cf7195e0f3c64541079a1a041c66341ad8a16143428889c709aa27120d2c1a519ca2c9c67881ab88f214ca0d2c46b19e1060626981bb03660604060818a830306940c0810f05e61b643738bbf0cd243545a441a788ea322a0d2c4d3037649320d1c6050c0e322c5b88c3481bb34041098a9b03fe080406e813302cd06862e085c50235066e319862b0235065e1e2831a832b1a04642406f80de2aa20c9c4b515f1064605885b304d90616169802a82f7075c0da8189016e02f408f417984821574019817780ba304c615414fa5220efa040c007070e053c04080d901ae0b4c17b834d0dc241ca0b9d249081605ca0b7c5f300f61cf4407816d8b3214a42cb400380060832033c00300cd0116001804481db000c076416b8006068a0b3c00323c9059600184488097000c02540538006014a0b0c003167d057e00185be82b7000c321410d800604320acc00322ed055e0018ad081f3000c07c4155800624da0a8c0031355053e0018166825b000c09641478006491209ec003248d04ee00192328273000c0c94133800642c2098c003237d04be00190f0824f000c33f41218006415a08fc00302410476001812e8103000c040402b800600aa08dc0030aa5046608c82731b61046673b82771b3d045e001808b09f6038208ac7cd0895044e18d8c4c816b073c05a4101839e122a04ec54f013903ae3408ede81bb04a40d3407d82ca01f206ac0a50c29031e001829b0052444a062c3190c5902d637b8574813b) (ReplayFast.packedGroup 6 0x3b343f6824d0f621dec05482c1218e281a04dc0030016033401d80b9017e001c11080330556078c1ed809b0b1201c4076802b01e20be2054cba7044e0b041b1836113b9026e20687f709720b6c05c80bf07b60f8403891150056123416980fe80d700946f5828f1bcd014e1e78ec68067001c03180db0b4a0522005c03b0006002c883913d01b217ec2ed80a1008605841c581e300d6058c07a92070699002e01d80430006001c0058c2700650126212809a8017002c147803b00860094001838b000e019406680d9012a00049028049014a014c0158ebd1d6203dc0548eb7084a2fac50482b90aa229f2024c00300160a3c13a803b004a001c73e91410442055a01fc03f0245002e02485fb001500ce06680d9010635a4156802b02c61b7c019400b804a002c73480491d4e3a74001829b1d4a17c42ab82350afa164c07488071d2e416c1e88a4b1d31002e0128ea50076010c003802500923a9c13c8e73014a0194015800305463a742f8838b0aae036404a80f700023a7c9028e99074615ec0548e9b0256167447f844b0f9641ac836800b0ff902a605285b3217205cc2004049804a00ec00180491d49026e60e87bb0f6e1cb43e78a4b0576112a024c00d0092176c2ff86d3022e44f2006ce9d0be60a6c0068e6901d202ba024c00704420254029815e8077009405e8003019a03840ec80df01020254024813f0076365c0b5806f97020d841b18996807701242f480df012a000401280bd051a03e474c857b007602a2024c00301be025400092050106022c01280bd019a03840ec8b1d010201240378d971b3e366c2f98ba701360d8415c89948137365c0038a7d137a10941ad8d9d14c602c40c290c680df037c01280bd051a03e401280df012a00041468e990af63a742f98003019a03840ef81d901021ad42ad80a916ba0ae412587ab152225ac4de8723013601ba076c38b01d9005e00b8b0682d700941258d9481db15a407681790b95045604b8e99079e3a8203ac2c100ea05b207cce9707aa3a8201dc24b1d0900ce07c834c804b0094143828b1f7e3ebc2ae824107723e7401d8d79006605dc7d183cf1f6900ee1ea8fb4804b000c012803b220d02de0b581668077009400185db0bfe1b4c01d80b703c617a42d582870b8a10342098115022e06245388f9a8313001c2ae8a711f2635c401981771f22162408d84b90791045e05281e30716001c02180650056058c1a680f501b201aa08ac287044e090408b8f9b1f5a3e9c00082c71f421eac212811482f7001c0bd402580060334003818903920ab403180db026618a41868024831300ec0018287004a062410a8217012a089c05281e30b56001c25c818d218e02fc2e4802b05be046a0c6c3f1082610542068a710ad20f6c1f08f990fee3e7c88a848d08d63e520c4c03b004a000c02980a503c6001c05f8413081a0f6c3fb8071222a3d7c01582d92109045e120823f1aed014e05281e3054a03341c580070086036408b816300d6048407a8c6d218e2c52012c289050e000c6e680df012a15741208dc901be17cc00092051b8a28246158053101a10143d7802482f7072415685c901b604cc314830c82f31aa40d2416b81e2063205bc287051237340b58dc302f2351c1ea80b682f30a1c1448dc902f237141e780b682d70ee46e6415fa2822e340abc06301b60526844858302d60c3201dc28704e63c44120803a806b016c01a80770e661cf482d87b1041e14a43f641478062025a097c09513c504ae74d84251d31048e2ad8ae28093012413a828d1b2502f6752828d1b45021602d857d049a00d42ad8084815f104c74b40a98ab62e6a042cc130b2502060f280e080a3077c0704025858e370a001c02500060972012c003004a04dc0424003804a064400180811d3604dc0da809513c600040578e991d3a10940284081826e009400181b50102097400181b5004a04dc040808593c6037c90185fa81030a241458191012a278c00080af00a2014c901843480a7371c6e284251b91014650f89f8808b1a5c052853f017a09a2012c081000639cc13b8d9704f23a9c02281b51d4a09742068e9b1d420f541e98e971d323a742ad8c2b084a0094403403b80a200ea022c081000639cc0018ea504ee365c13c8ea7026e278c2f481b5000e011432b870f152605b45fd85ff00a6392c40386e50bae2f44307906d032610340af861b1d3e24fc74d8e6503a60f640ae408184e6000c1458f13007606d4028c41314e23c12022c13713c6000c0da808501b6280c02285ff0cb606fc38487151cca392c2728a5b02b9000e66e8051026e278c387800717f6000c2ff85410a8e066c5e8405184ea0a1c0288e7b026e278c1438275051e014473e8085071e092c02285c717010146042838f000e01448ff92770b56007405480ad04d604dc091812f028e020409541478e1e1a0c2e1815b0282175c0af412f824604dc02891ff0152021466e80db071e1334095ce6506ce32f44cc82af037d048e09b8051021f480c8b089e28103095457480070dbe018c0978f35024501461478085038648dc83d8081026e014492c89e28103070c052808104d102f6003802b044a058c16c801a8103070c040825c80a302141c78137008a278c0288b80810b06cc1438275051e0a347388e9524063652022c137010a043c02240b79a7e))) (q (q (ReplayFast.packedGroup 6 0x6e004904a802f0ab40b381b70552003c01e82d31279003e2b683f0801b256c7b98f631ade3da40a38e1680130034001800f012a002406f400f80aa4344546853522b20f6a004c003009200c404a82db009a003400380b9080e002410d8219156a011401940098092101c0188095001a005c0018bfd07be00245b7801b001e3efa00dc2791ac23c4478480711e0d002600b8095000600c40248407001a2ff403a8411018202e42fd81370972089c026820700121a5c13480450b3616c400d8b3700b201a402e83c305d2456c0f3894f00b600bc0378657015205b42ab880d10161cec40a85bd16f201e403b8e1f1c3a28a470d40759e8a35947a58f4d1e863d04038ca2915010126001804d001a02541ed8bfd000e02e4024809d0b120804096811b0ca60fdc88a4049801a02541ed8bfd0006013404e803100e201142c4800700670804096811b0dba1b942da4031800e0034001804d004b025405c840d08260f6c5fe812d0dca194c2539114801b005c001800d0006037c58e804704a20194000805521a2299c90285370bea001c20d8421016242e420084c7246200aa006c025026e0032012c04d019a081c004800700aa434429b8063014245043a18025220603640b081210065009600384b907b601c47af813b059a0cc2006c00d0bf603348ad829b000e089c04a905d042e084c01384b917c245040178049004a42e43a191df0b3616c403a8411099e00c46bb8d731aca35d40d8865702da20343e989d3089900c602485fb006206c432b809b02da3ee405482f50c62388c09a893481533ee43608fc118b224d4349831d14b9026e406880f0e761dec03d82c113820c745304031809217ec7a28f4b0aae026c30d82f51c0a00c40bb8f41079e3d1a04dcf490d823d3c349801113b901d6103800907b60f8420b9115092212ac0a081b10e361aac6b28f3f0d1e06a453a87ec809317c440f402f8bf63ebc6bc8fbf1e9a41140d8865702de05b409a880d1c4a1ebc0178b071f3900362b6800d21b9009e0318034802f005c2fd80270092014e09b812e8093005c2fd828f04ea037c25c81370092000c029813701be013425c82db004e005c2fd828f040e00240528697008a09a42d880690306006c1e1915b05d2253c20886c100d60e3c5cf806f8fea04d4620405b8bf6253c02d81b080d73e3c7c384791c2d016e15e82b312b628941928a1480a7000c06f804d0972009c00b85fb051e09d41ed8071008a04dc024cb6f1e5625bc2f9838f009203044de404986ce0d6c54c90bd14c5009e00b85fb051a0a3c13a8003019a009c6ec8db71bc602040708b1d01be17cc0ec825122062e9c02a8d351751009e06682070012000c003804d004e094488180d921a214dc03180a102c2450409087430067058c0834027819a456c00b8003000e12e45f085271f0600cc2b98055042e084c013803ba28200d606d8b050265009e20387f7000601542fd828f014a1044012826f136200d42d884cf00920e3c01d89b5004e1c1c35f4027804e297c4dc8445204d01264d885fb12b6274c7c3403b864a24bc1ad88b480670f6c1f085890066450400c84ab01b500ce1ed8f830a4e2f8425c80cd22b6005c2fd800300663d7c86885370e8634d403782bb174d00ce001804d014a0a941f083db00e207342fd828f040e00241138213006609bc85c91df136216c420b911509a6124424684ab0282488427f89b50d5614643f98789006a48ac01d8049033206c47ad4049856e285a01dc5fb0fea06c46b74035806a0af450589a6806b281c524403380060f6c2c4802584ca001c1008180802f000c003856d21a2025406f82db001a005c209809507b62ff42c48ab50341005e001856d21a2025406f8413000615b4868809501be00cc026800d05b6001c1ed83e117fa162455a811b0b52129c88a8491017204b2006c0950972037c0038221042e103408d80b908261fdc1e483db07c209bc88a84ab0421002e00f8160800700ec00b90e9009200d4024800b0006005c4208257146a00ec0f19075035e46940db85db004a04fc2ff86d3069a00340378007082a030c05b400d801a3a92024c03b002e43a402485fb002d012600180170076002c00383db0b12068489e84b90792078a00bc0030076005c02d8413080e002c012829b009235447538e691d3a08cc2f88ea50aae2fa2024c41305360a3c7378eb720c60124029405b802e01ac01ac00b004a000c14d8035051e354474b8e6900b608cc09240359d5e355c7378233006901ae01d8003002e03340bd401780060334005803b017e030425c852722b6005c20984070822002c0128beb0136354474e8ea51d36093403a883d00d600c408a40759d463a6c03a8e9e813700945f5800b051e3af46ab8ecd1d6e093404d883d00d600c404b805380a63ac204dcecb1d6e3b0c03ac4cb0976069a00bc09b001600945f583db07c201d403580a91aa23a7474b8ea5002e108c88a848d08e23a7a054c09b00ea01ac01d80b9000e02fc00583db00e200ac0128beb00063e0c25c80c1051e02a475780fd08e23b0a03ac03b0172001c05f800b07b601c4015809b03f600945f580031f0612e40608207053603cc07880a91aa23a5c7528e9f1d021fb412687a90f621eac50b80e50ef61c8c03a814c815307ec005802500060a6c1478d571d5e) (ReplayFast.packedGroup 6 0x2400080170716000c58a83f121a61ad43b480e10ad607641bd834703ba1c6c0a086531ab500c606f8017800601d42d58009053600a41c580a5082a078c209840d06860db43fb8017006a17a42ed85ff171e1bc4387803100e6000402180d902c2006c0669107020e014c07b81cd0242065c869857705fa186c01d82b9043a012401f82411eb211a47c2403f9d1a3a242128e8a807700ec5388f591c0e0e847a8403b9d263a1c01f8de4806300d42ed85ff0e1e1b542f48413081a1fdc00b800303c60d0c004829b05fa0f6c01d90750626044418d898b0082399c7498e870062353a020c30914e2359c7ac8be91db100ee7af805f222900d6209840d0fee005c00181e306860fc42b482fc802f000c0f18343014a01d4004829b00520e2c06681c9054a005c2ff86d5006a03640a18130806b0b6c18a8a3a802f000c0f180cd03920bcc0048b15006a0b6c00b81dd147500d615280cd014a0e2c0058040802f03340e482a5000603541c585270e3605041f0809b07b5002600b85db231a005c2fd80170b8e005c0228841042e002401a8067225e01a406881bd036e0a6c014800306f604340478b3d0341002600b85c700110066177825c8013005c022912f036e0a6c014800300ce0dec0868873037a210403480d1008e054407f856d0012085c01d85db053600a42ff83df0daa028c00c403b802e176c5c7829b005201144208217180200ec0d0404780060a6c0148017008a44bc033837b021a011c00b8045225e06bc0db808507c1011e001806706f60a6c0148017008a44bc08681af036e02840c588731082085c2078057008e0f6a050c4130006019c1bd8017053600a4022912f021a21cc420821707b6030c0234067802e17ec00b85db008a019c4208217225e034414d8029011e05848b481a081330b4c1a840858826103c0c5406784ba005c0228841042e44bc0db829b0052000c2b6817d0b4e1a1c08d400b8026002a024ca7f12c6267453b4045812a0974001804505de04448ad4045802e44a43878045002e2b9c1f04045802e17ec00b800304ba0804894825b042a176c5c78217053600a415180670daa1b4c17182f10c3200ec0a880a501bd00ee22d84b6806b0a6c0148251004e0aa200bc01719ba0a6c01482010075005e2a88cdd053600a41008035002e094406740178006337412d82a3053600a4100803503fe0bbc00b916d0142008200bc04919ba080414d80290006096c10b8127006a0e2c02286af0282085406e82f105c60bbc00b80850356026420891608133026433583dd092a195204cc48f032a117a042c4b922c2028404c404580923374100829b0052000c12d8217024e005c17886b90e161c1c2318215040e0dbc85c837901ba0b8c177822706a612e426780af008a4584059800d0d4606c404280a91ef900360018353079e0034001835303620af40378969126225b412c8332801b256c006808513a602f405b40af8972080414d80290c32046c133809982a201f616d80fe80f70d140bf837a80930254024406b8452106a024d1610006337412d8215042e0a6c01480dd05e2080401a82ef002e089c05081510092052c33584af00d6035414d8029030e102c27f837b00fa0262035c00305e219ac25584af0cae039c06a82e305de01ac0578407079e1fdc06084b905b60dec26780ff066e117c301809700f624d4054806f087101ee05880c500f61fd46c08d831b0a10944bb40c58e661ce439e80e50f22203c16583351e760af40b640b1820a01bc09a89c90206360a04bcc410872274c72f8e471c72352c71f80971cb902be25584af0cae039c00180c107b6105c1bd911507ea0cdc05880af018a0adc0b8847b1b1d03167ee8d7d1fea04d40b740b192f631040b68439100e274c0728e6101de3802035c00305e20b8c177829b00520d4c06084b905b6256c1bd80ff04ca046c22e806b0162101c1e780b7017a02a400889d6817b35ac7b38f6f028e3d8205bce151a9238347058e09012f28a404b40b1816202dc23b84791eb902de7ab847b1f1102c67028e0708ea384a024c00319ba096c10a829b0052080401a80a102a20b8c177825b042e417438d829b00520e2c06084b905b60dec07f8265009102be23c893508ee04d46bf4017802e4582056ce131f1211cc7bb40a993720af44e9402f8ca2193408d401799ba15b414d8029009a009c00b8251042e104c017409d853600a41c58263068a047c083409b8922445204cc265023502164c380c5159901e64e987bc808303640f1813900820bf203bce7b04ee368a029c29b00520e2c137811d00a501d61a280ad17b5014e1a28106809306ac08d4047836e06f406389bb212d00be14d80290716000c066822100ce172c33e840d0d5a0f6c1f087f7222a12ac06d84e880370e2c08f8108801306bc0de810b0289001e52190888007001c001801b026e06ec4f140078006002400d802f000e033415680630266081400a804723062b7c1e4402f8036000c02a90dd212a14dc00480490d2e00bc2fd805280b327dc4f48995141e0264509404980c6033a022c3db07c2123425b402f801201640178049008a00c478882791f7d01c651b899f143a28c402dc1530201016613a828f1daa3cac6b180311e3101266bc82791ac1011678282791f3900c651782b3010900be76882791dcd)) (q (ReplayFast.packedGroup 6 0xb5416981a100560f2c1ed400b8006000400385fb01be12e490185c716ce002c439835080170f141bd4007800e037a004c9e113da264405a89e6800f00240038c0f0daa41f40f28385017202fc09d800d02b10026005804f0166000c004800f03e6015417780b90041003e003839900060dcc1b4837500020d4c12e898b00b20acc4f0899113ce016c4f64009800e079478080db0016000c1b984b9080e0da41ba83ad016600041a980b90822104c13482db094e1fe407180cb001e015417782e302a2089c607825b01fe1bc43698bfd089e133c004801313ae2b3c4c38a590c4e2b32009c98113a6074c89687f30fb611fc05880bc80130004001835305660024496894b245a2532007c00700060dcc1b48375070a000462f825d001e28d402c8011056617c42f989e701222792005c00700160794001804d03e6000425c83db07c2038c5fe813d04b6434429a82ef05c62044246807c8017001c0018375001500466bd8944801f017410f400b801e28d406080b90016001c0f28385000212e416d89510022004c1348f0118be07b401689e9132a28244fb8a11142627c41c185d3232e19e4379863f2471004e0018369000d0046003838503ca030425c83db00460b6c4a883e1001e28d400580010006105458a87f9102205d4255836900b20acc6bd89eb1322277c31389ec801f002c00381e5070a000410f800d89720172005c0010016095a004c06f12b5001e00089e322c2000416d80b913c6096c007800300120bc402681f3000e00940068219043604ec55a80330816118a006c009009a00044f180b903e6000c00c802104b6009406084b9001e461410382f10166089c5fe83db07be101c20880eb08c60224006400f818200044f180030012096c1008873001e0bc40f9800706f612e41a886dd0da61b7c34586870d1a19a408d8589043600044f180030012096c1038019009a07cc059822701720f7c07d83db0042100420891370019003e02681f3004a096a005cbfd07b5001e00089e322c2001c0008003014a0dbc13440078002278c001800722c2064405280d50d2e41ec03d82690a8e0d0c12e801904b6421410c8151094e04a488a83db082234a422f40078002278c8b0800113c6096c00086970a8e14fc001807b20f62fcc06a80a5000e06444f18227044a2ff40d1801f019601b40c181df03ce110c4a783db003210448dc846500120bc4005819f015202b40588096801704140088c411cbe025c05b4009800209744f14007821e0006000829b0052009c8a040018aa2001c00085fa800f001c0668051053600a405280bf0036024c25c4007819a32f4004800b00020a6c01480152172290c00380d3001e037c20d805507aa413a007c003148642e48c2825f0166035405f8013001e012c075400f80060d4c00b82bd057627d44c989fd23a6003a00bc00306a6005c15c803a802f000c1a98016800f0024066800b0006005452182ad217200041c5801d01be107403286a70d5e001a00ecf5f000642e406a8743017e14fc29b90d3040a02cc8c284b907b603ac208801d0e0e18c435c401d80060d4c18d898b12b6005e506800e802b002c1b7800280271c1c0c7400b819a000c005801306f603040498b7c8027077c066838b068a027408380bf010e177a005c0cd0006002c65e837a8017033465e80130dae1b54001826306860a6c014800b01a60c5409d81550116177a005c00100060d0c1a280130dae002400a801721a2002c2198b5104a6092c2f98cba801700240008003068609941a280130dae005400b90d1019a1c443788263071602fc017800b01b2058409c805301ee0bf40b9866509fe007415c82bb21ce0872017c0b3039a002406682ad1ebe000c1a983db13161044203800f228a00bc65d800306a60af45f58a05132627f414581b8805f256c03c8a00803b1a8c01c4017801203341568f5f0a6a18cc869822307da007200ac0cd0dae0ab41c5871b0d6a079c29380612206434c09c85350a8200dc17e4013819a32f40018347068a098c132834300020a6c014838b0062004c0178141054a0c4a009c00100060d0c1328263068a0d1c018829b0052004c0ad807f033619a2009c009019a0a6c014838b00060d4c06d80ab0636005c0b4814f1ebe004c02e811b040a079c1ed81ab002a10cc00780b30822101c265895b141900c600180cd0716018c0a082ad0062063c329830f020e079c01e8c3d096e0bcc2b78035209d00f6329838b019a018c156830f020e034c001829b00520bbc101802b0252002402a800305de079c01a806b084100d600481e700060d4c05980d907b644548a5803505720aec01dca9119a62a5a01ac00306a6003c50682bd12b601bc4a140318012033403182ad0a6a088c0a78f5f07b615cc2b7801d803e004c6aa4017853600a41c58141055a00bc2c38222802b00140a7898a801f06744ff400782d2088a000c00100060024533801517b60dbc0dd800e800315442d58009053600a41c5800300020dbc35685c70d4a17245ed8007003a00f40a08169005e088a000c0bb0546005c0288035054a17fc38786d500620a8c0048017000632f43b4837b0686098c00083d5062a065c14140018ed217fc5c7800900021c3c36a85c500ca0a6c01483d7062a434c2a0803b014e0bf201dc165144500d601882a50546) (ReplayFast.packedGroup 4 0xe000400180050bf604bc1ba8009000e00040978399000e0004097808101921da40f28095001a0014045800306e60da41348c6100aa0b8c177841b084208a40d640098182001c000812f073202cc04a800306a60da400482bb055e01c2004c05900120acc2dd89ec800b00142e3800a800b003c9098004801f001c00080950016001438785ff0dca2a4c2db809300060d4c732893f1c96074c270815d0c3619a2005c005000e0004909812e800b036c0018005000e025435683750015003601482b3055e226a005c0010bfe278a002c007012a2a140498001001a0e140f283c5181e0e6458a86d50da645640028011001e1da40408317019247fc0058119189a17cc6848a10801f02342db8007012a022c041800101ae480c05c80c1005600240b1810701ea0d42004c00306a601641598008801b000400380950106022c501809301b6278c5c78e4b0bfe003c3b486d51cca2a1400980011406000c0068c370225004e00380950002278c2e08769012624fc00183531bda0c5419186ca801f00044f18b67013e000c90180b9018200ac1bd8163013100365fc800b0cb63132005c07704e60a246da400781be030400385fb01be001c1e2800b013e0004901800700062b9c2e380b9017e12e45b3837b06a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29460 : (runProg 6 (evenMask 217) (s29460,get4 s29460 0) p29460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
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
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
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
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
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
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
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
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h42 h44 h72 h86 h88 h90 h92 h100 h102 h104 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,(R Z7781 u104 104),(R u1 Z3 1)⟩,⟨(R u90 Z905 90),Z5265,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1923,Z6272,Z1923,Z1923⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z7103,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u72 Z173 72),Z4180,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u22 Z1084 22),Z5731,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R u42 Z2159 42) u44 44),Z6539,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u127 Z3153 127),Z7216,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z459,Z4640,Z459,Z459⟩,⟨Z1341,Z6016,Z1341,Z1341⟩,⟨Z2401,(R Z6664 u116 116),Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R (R Z7429 u44 44) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z714,Z5048,Z714,Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6140,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z6852,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3559,(R (R Z7680 u44 44) u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R (R (R Z7824 u44 44) u104 104) u116 116),(R u65 Z27 65)⟩,⟨Z966,Z5460,Z966,Z966⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6331 u44 44),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u42 Z2977 42),(R Z7123 u44 44),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z221 65),Z4320,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,Z5825,Z1155,Z1155⟩,⟨Z2240,Z6566,Z2240,Z2240⟩,⟨Z3201,(R Z7243 u44 44),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z539 79),Z4716,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1402,Z6044,Z1402,Z1402⟩,⟨(R Z2501 u104 104),(R Z6687 u44 44),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3319,(R Z7474 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z732 15),Z5100,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6174,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2717 49),(R Z6912 u44 44),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3616,(R Z7702 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z983 24),Z5597,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z2028 u104 104),Z6444,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3037 63),Z7151,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z4440,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨(R u24 (R Z1207 u8 8) 24),Z5858,(R u24 (R Z1207 u8 8) 24),(R u24 (R Z1207 u8 8) 24)⟩,⟨Z2318,Z6596,Z2318,Z2318⟩,⟨Z3228,(R Z7280 u116 116),Z3228,Z3228⟩⟩,⟨⟨Z602,Z4924,Z602,Z602⟩,⟨Z1471,Z6079,Z1471,Z1471⟩,⟨(R u113 Z2531 113),Z6710,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,(R Z7634 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z753 79),Z5147,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1789 u36 36),(R Z6208 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 Z2782 102),(R Z6980 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3665,(R Z7731 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4116,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1025 22),Z5659,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2131 u106 106),(R Z6490 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3094 u44 44),Z7169,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z4524,(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨Z1287,Z5964,Z1287,Z1287⟩,⟨(R u42 Z2360 42),Z6627,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3255 127),(R Z7348 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5000,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u22 Z1514 22),Z6106,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2547 49),Z6782,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,(R Z7656 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z790 79),Z5210,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6230,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u127 Z2849 127),(R Z7030 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,(R Z7752 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3794,(R Z7790 u44 44),(R u1 Z7 1)⟩,⟨Z922,Z5289,Z922,Z922⟩,⟨(R u102 Z1958 102),(R Z6282 u116 116),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2932 49),(R Z7109 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u72 Z179 72),Z4196,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z5743,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨(R Z2212 u44 44),Z6547,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3164 127),(R Z7229 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4678,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1364,Z6026,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6670,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),Z7436,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z718,Z5052,Z718,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6151 u44 44),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6867 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,(R Z7684 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R Z7829 u104 104),(R u65 Z32 65)⟩,⟨(R u24 Z971 24),Z5485,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1981,(R Z6340 u116 116),Z1981,Z1981⟩,⟨Z2992,Z7128,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z232 65),Z4340,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),Z5829,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2275,Z6572,Z2275,Z2275⟩,⟨Z3214,Z7247,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z550 79),Z4728,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1412,(R Z6056 u92 92),Z1412,Z1412⟩,⟨(R u49 Z2509 49),(R Z6692 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,Z7485,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),Z5124,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6188 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6927 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3632,Z7710,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4052,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z987 24),Z5605,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R (R Z2052 u8 8) u36 36) u38 38),(R Z6454 u92 92),(R (R (R Z2052 u8 8) u36 36) u38 38),(R (R (R Z2052 u8 8) u36 36) u38 38)⟩,⟨(R u127 Z3051 127),(R (R Z7155 u104 104) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z4460,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R Z1259 u26 26),Z5865,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2342,Z6607,Z2342,Z2342⟩,⟨(R u63 Z3235 63),(R Z7286 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z614 u92 92),Z4955,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1494,(R Z6084 u44 44),Z1494,Z1494⟩,⟨(R u113 Z2535 113),(R Z6736 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3432,(R Z7639 u92 92),Z3432,Z3432⟩⟩,⟨⟨Z758,Z5169,Z758,Z758⟩,⟨(R u100 Z1800 100),(R Z6213 u44 44),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u102 Z2796 102),(R Z6985 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3684,(R Z7736 u44 44),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4140,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1070 u86 86),Z5683,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u42 Z2141 42),Z6499,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R (R Z3119 u92 92) u116 116),Z7177,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z4538,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1322 90),(R Z5982 u92 92),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2372 u38 38),(R Z6640 u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3259 127),Z7356,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),Z5008,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1527 90),Z6118,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2572 113),(R (R Z6824 u44 44) u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3493,(R Z7665 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z794 79),Z5219,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1887,Z6242,Z1887,Z1887⟩,⟨Z2859,(R Z7048 u44 44),Z2859,Z2859⟩,⟨Z3739,(R Z7756 u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R Z7803 u44 44),(R u1 Z18 1)⟩,⟨Z941,Z5310,Z941,Z941⟩,⟨(R u102 Z1968 102),Z6290,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2947 113),(R (R Z7113 u44 44) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u72 Z184 72),Z4212,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z5747,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2223,Z6555,Z2223,Z2223⟩,⟨Z3186,(R (R Z7233 u44 44) u92 92),Z3186,Z3186⟩⟩,⟨⟨(R u90 Z499 90),Z4692,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1388 u92 92),Z6031,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6675 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7441 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z722,Z5058,Z722,Z722⟩,⟨Z1629,(R Z6159 u116 116),Z1629,Z1629⟩,⟨(R Z2668 u36 36),(R Z6881 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3585,Z7688,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R Z7836 u44 44),(R u1 Z37 1)⟩,⟨(R u24 Z975 24),Z5503,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2001,(R Z6402 u92 92),Z2001,Z2001⟩,⟨(R u90 Z3004 90),(R Z7132 u44 44),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z239 65),Z4358,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 (R u22 Z1184 22) 24),Z5833,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨(R u100 Z2286 100),(R Z6583 u44 44),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3220,Z7263,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z557 79),Z4910,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1416 u26 26),Z6064,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2518 49),Z6698,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3341,(R Z7592 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z745 79),Z5134,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6196,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2744 113),(R Z6939 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,Z7722,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4076,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,Z5627,Z999,Z999⟩,⟨(R u42 Z2084 42),(R Z6470 u92 92),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3062 127),Z7159,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4472,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),Z5872,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2347,Z6615,Z2347,Z2347⟩,⟨(R u63 Z3247 63),Z7296,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z618,Z4964,Z618,Z618⟩,⟨Z1499,(R Z6092 u116 116),Z1499,Z1499⟩,⟨(R u113 Z2539 113),Z6753,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3439,(R (R Z7645 u92 92) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z764 15),Z5183,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1848 100),Z6218,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2815 63),(R Z6996 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3692,Z7742,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1075,Z5704,Z1075,Z1075⟩,⟨(R u42 Z2145 42),(R Z6514 u44 44),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3124,(R Z7190 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),Z4548,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1332 90),Z5996,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u102 Z2382 102),(R Z6652 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3264,(R Z7383 u44 44),Z3264,Z3264⟩⟩,⟨⟨Z689,Z5030,Z689,Z689⟩,⟨Z1536,Z6126,Z1536,Z1536⟩,⟨(R u113 Z2576 113),Z6829,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3500,(R (R (R Z7670 u92 92) u104 104) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5244,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),Z6250,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u24 Z2875 24),Z7058,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3759,(R Z7761 u44 44),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,Z7814,(R u65 Z22 65)⟩,⟨Z951,Z5441,Z951,Z951⟩,⟨(R (R u102 Z1972 102) u104 104),Z6312,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2961,(R Z7117 u92 92),Z2961,Z2961⟩⟩,⟨⟨Z194,Z4240,Z194,Z194⟩,⟨(R u22 Z1096 22),Z5751,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2235,(R Z6560 u116 116),Z2235,Z2235⟩,⟨Z3197,Z7239,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z518 15),Z4708,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1393,Z6036,Z1393,Z1393⟩,⟨(R Z2477 u44 44),(R Z6682 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3300 127),Z7451,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z728 15),Z5091,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1657 u88 88) u92 92),Z6167,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R Z2673 u36 36),Z6907,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3595,Z7693,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R (R Z7846 u44 44) u116 116),(R u1 Z41 1)⟩,⟨Z979,Z5508,Z979,Z979⟩,⟨Z2016,(R Z6430 u44 44),Z2016,Z2016⟩,⟨(R u63 Z3019 63),Z7141,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4368,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z5854,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2295,(R Z6591 u116 116),Z2295,Z2295⟩,⟨Z3224,(R (R Z7273 u44 44) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R Z588 u44 44),Z4918,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1452,Z6071,Z1452,Z1452⟩,⟨(R u113 Z2527 113),(R Z6704 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3355,(R Z7626 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z749 79),Z5143,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1785,Z6202,Z1785,Z1785⟩,⟨(R u22 Z2766 22),Z6945,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3649,(R Z7727 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z4100,Z88,Z88⟩,⟨(R (R Z1020 u92 92) u116 116),Z5647,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2122,(R Z6478 u92 92),Z2122,Z2122⟩,⟨Z3080,(R Z7165 u44 44),Z3080,Z3080⟩⟩,⟨⟨(R u72 Z390 72),Z4500,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1273,Z5955,Z1273,Z1273⟩,⟨Z2352,Z6622,Z2352,Z2352⟩,⟨(R u127 Z3251 127),(R Z7333 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4988,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,Z6099,Z1504,Z1504⟩,⟨(R u49 Z2543 49),Z6763,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,(R (R Z7649 u92 92) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z5189,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6224 u116 116),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u127 Z2840 127),(R Z7020 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3701,(R Z7748 u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4168,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z5727,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨(R u42 Z2155 42),Z6530,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3128 63),(R Z7197 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4632,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u90 Z1336 90) u92 92),Z6006,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u102 Z2389 102),Z6658,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3268 63),(R Z7391 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z695,Z5042,Z695,Z695⟩,⟨(R u90 Z1545 90),Z6132,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2595 49),Z6837,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3550,(R (R Z7675 u92 92) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5260,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1901 102),Z6260,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7067,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3763,(R Z7766 u116 116),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R Z7782 u44 44),(R u1 Z4 1)⟩,⟨(R u90 Z910 90),Z5266,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u102 Z1955 102),(R Z6274 u44 44),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2912,Z7105,Z2912,Z2912⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z4184,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨(R u22 Z1085 22),Z5738,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R (R u42 Z2162 42) u44 44),Z6540,(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨(R u127 Z3154 127),(R Z7222 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u42 Z463 42),Z4644,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1343,(R Z6019 u116 116),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6667,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7432 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z715,Z5049,Z715,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6144 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6859,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3560,(R (R Z7681 u44 44) u92 92),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R (R Z7825 u44 44) u104 104),(R u65 Z28 65)⟩,⟨Z967,Z5461,Z967,Z967⟩,⟨Z1977,Z6334,Z1977,Z1977⟩,⟨(R u42 Z2979 42),(R Z7125 u116 116),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u65 Z225 65),Z4324,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1167,Z5826,Z1167,Z1167⟩,⟨Z2241,Z6567,Z2241,Z2241⟩,⟨Z3203,Z7244,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z543 79),Z4718,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1403,Z6050,Z1403,Z1403⟩,⟨(R Z2502 u104 104),(R Z6688 u44 44),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3320,(R (R Z7480 u44 44) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z734 15),Z5101,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6182,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6914 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,Z7703,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z984,Z5600,Z984,Z984⟩,⟨Z2029,Z6446,Z2029,Z2029⟩,⟨(R u127 Z3045 127),(R Z7152 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4448,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1235,Z5859,Z1235,Z1235⟩,⟨Z2319,Z6597,Z2319,Z2319⟩,⟨Z3229,Z7281,Z3229,Z3229⟩⟩,⟨⟨Z606,Z4926,Z606,Z606⟩,⟨Z1478,Z6080,Z1478,Z1478⟩,⟨(R u113 Z2532 113),Z6711,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,(R Z7635 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z754 79),Z5166,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1796 100),Z6210,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2790,Z6982,Z2790,Z2790⟩,⟨Z3668,Z7732,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4120,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1063,Z5660,Z1063,Z1063⟩,⟨(R Z2133 u106 106),(R Z6491 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3096 u44 44),(R Z7170 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z4532,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R u90 Z1319 90),Z5966,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u42 Z2361 42),Z6628,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3256 127),Z7349,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5004,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u22 Z1515 22),Z6108,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2548 49),Z6791,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,(R Z7658 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z791 79),Z5211,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1871,Z6231,Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R Z7034 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3722,(R Z7753 u104 104),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3795,Z7793,(R u1 Z8 1)⟩,⟨Z938,Z5300,Z938,Z938⟩,⟨(R u102 Z1959 102),(R Z6284 u116 116),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2940 113),(R Z7110 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z4204,(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z5744,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨(R Z2214 u44 44),Z6548,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3165 127),(R Z7230 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4680,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1366,Z6027,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6671,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),(R Z7437 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z719,Z5053,Z719,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6155,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2652,Z6873,Z2652,Z2652⟩,⟨Z3578,(R (R Z7685 u92 92) u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R Z7832 u104 104),(R u65 Z34 65)⟩,⟨Z972,Z5495,Z972,Z972⟩,⟨Z1983,Z6342,Z1983,Z1983⟩,⟨(R u90 Z2995 90),Z7129,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z233 65),Z4348,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1179 u88 88),Z5830,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u100 Z2276 100),(R Z6576 u104 104),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3215,(R Z7252 u44 44),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z551 79),Z4732,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1413,Z6060,Z1413,Z1413⟩,⟨(R u49 Z2511 49),Z6694,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,(R Z7486 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),Z5125,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6190,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2733 113),Z6930,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3633,Z7711,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4056,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z988 24),Z5606,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u38 38),(R Z6456 u92 92),(R (R (R Z2053 u8 8) u36 36) u38 38),(R (R (R Z2053 u8 8) u36 36) u38 38)⟩,⟨(R u127 Z3056 127),(R Z7156 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4464,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R Z1260 u26 26),Z5867,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2343,Z6608,Z2343,Z2343⟩,⟨(R u63 Z3237 63),Z7288,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z615 u92 92),Z4961,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1495,Z6087,Z1495,Z1495⟩,⟨(R u113 Z2536 113),Z6744,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3433,(R (R Z7640 u92 92) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z759 15),Z5170,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1801 100),(R Z6214 u44 44),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2801 u86 86),(R Z6987 u44 44),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3689,Z7737,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4142,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1071 u86 86),Z5693,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u42 Z2142 42),Z6500,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7183 u44 44),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4540,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1323 90),Z5991,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u102 Z2376 102),(R (R Z6644 u104 104) u116 116),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3260 127),(R Z7357 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),Z5009,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1530,Z6120,Z1530,Z1530⟩,⟨(R u113 Z2573 113),(R Z6825 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3495,(R Z7666 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5220,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1892 u38 38),Z6244,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u24 Z2866 24),Z7051,(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3746,Z7758,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,Z7804,(R u65 Z19 65)⟩,⟨Z948,Z5311,Z948,Z948⟩,⟨(R u102 Z1969 102),Z6292,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2952 113),(R Z7114 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z4224,(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨(R u22 Z1093 22),Z5748,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2224,Z6556,Z2224,Z2224⟩,⟨Z3194,(R (R Z7235 u92 92) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u90 Z502 90),Z4696,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1389 u92 92),Z6032,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2454,(R Z6676 u44 44),Z2454,Z2454⟩,⟨(R u127 Z3297 127),Z7442,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z723,Z5062,Z723,Z723⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z6160 u116 116),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R Z2670 u36 36),Z6902,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3587,(R Z7690 u104 104),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,Z7839,(R u1 Z38 1)⟩,⟨(R u24 Z976 24),Z5505,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2002,Z6410,Z2002,Z2002⟩,⟨(R u90 Z3006 90),(R Z7134 u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z247,Z4360,Z247,Z247⟩,⟨(R u24 (R u22 Z1186 22) 24),Z5834,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2287,(R Z6584 u44 44),Z2287,Z2287⟩,⟨Z3221,Z7264,Z3221,Z3221⟩⟩,⟨⟨Z565,Z4913,Z565,Z565⟩,⟨(R Z1418 u26 26),Z6066,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2524 49),Z6700,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R Z7612 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z746 79),Z5135,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6198,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2745 113),(R Z6941 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,(R (R Z7724 u44 44) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4080,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5628,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u42 Z2086 42),(R Z6472 u92 92),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z3063 127),Z7162,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4484,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1267 90),Z5939,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2348,Z6616,Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R Z7302 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4979,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1500,Z6095,Z1500,Z1500⟩,⟨(R u113 Z2540 113),(R Z6759 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,(R Z7646 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z765 15),Z5184,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1853 100),Z6219,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z2826 63),Z6999,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3694,(R Z7743 u44 44),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z141,Z4147,Z141,Z141⟩,⟨(R u24 (R u22 Z1077 22) 24),Z5706,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨(R u42 Z2146 42),Z6520,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3125 63),Z7191,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4550,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1333 90),Z5999,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u102 Z2383 102),(R Z6654 u44 44),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3265 63),Z7387,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z691,Z5031,Z691,Z691⟩,⟨(R u90 Z1538 90),Z6128,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2577 113),(R Z6832 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3506,(R (R Z7671 u92 92) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5245,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1897,Z6254,Z1897,Z1897⟩,⟨(R u24 Z2878 24),Z7062,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3760,(R Z7762 u44 44),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R Z7819 u104 104),(R u65 Z23 65)⟩,⟨Z952,Z5443,Z952,Z952⟩,⟨(R (R u102 Z1973 102) u104 104),Z6316,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2965,Z7119,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z200 1),Z4242,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,Z5752,Z1129,Z1129⟩,⟨Z2236,Z6562,Z2236,Z2236⟩,⟨Z3198,Z7240,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z519 15),Z4710,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1399,Z6038,Z1399,Z1399⟩,⟨Z2478,(R Z6683 u44 44),Z2478,Z2478⟩,⟨Z3316,Z7452,Z3316,Z3316⟩⟩,⟨⟨(R u15 Z729 15),Z5097,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1659,Z6168,Z1659,Z1659⟩,⟨Z2700,Z6908,Z2700,Z2700⟩,⟨Z3613,(R Z7694 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R (R Z7847 u44 44) u116 116),(R u1 Z42 1)⟩,⟨Z980,Z5587,Z980,Z980⟩,⟨(R Z2024 u104 104),Z6434,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3023 63),Z7144,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u102 Z282 102),Z4424,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z5855,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2300,(R Z6592 u116 116),Z2300,Z2300⟩,⟨Z3225,(R (R Z7275 u104 104) u116 116),Z3225,Z3225⟩⟩,⟨⟨(R Z590 u44 44),Z4919,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1453,Z6072,Z1453,Z1453⟩,⟨(R u113 Z2528 113),(R Z6706 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,(R Z7627 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z750 79),Z5144,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1786 u36 36),Z6203,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u22 Z2768 22),(R Z6966 u44 44),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3651,Z7728,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4104,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z5650,(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z2125,(R Z6480 u92 92),Z2125,Z2125⟩,⟨Z3086,(R Z7166 u44 44),Z3086,Z3086⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4504,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1274,Z5956,Z1274,Z1274⟩,⟨(R u42 Z2354 42),Z6623,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3252 127),(R (R Z7338 u44 44) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4989,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u22 Z1508 22),Z6100,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2544 49),(R Z6767 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3460,(R Z7650 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z787 79),Z5190,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6226,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u127 Z2841 127),Z7026,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3710,(R (R Z7749 u44 44) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4172,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u22 Z1081 22),Z5728,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u42 Z2156 42),Z6532,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3140 63),(R Z7199 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4634,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u90 Z1337 90) u92 92),Z6008,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2390,Z6659,Z2390,Z2390⟩,⟨(R u63 Z3269 63),(R Z7395 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z696,Z5043,Z696,Z696⟩,⟨(R Z1550 u86 86),Z6135,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2597 49),Z6838,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3551,(R Z7677 u92 92),Z3551,Z3551⟩⟩,⟨⟨Z864,Z5262,Z864,Z864⟩,⟨(R u102 Z1905 102),Z6264,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7077 u44 44),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3764,Z7770,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,Z7783,(R u1 Z5 1)⟩,⟨(R Z913 u86 86),Z5267,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u102 Z1956 102),(R Z6276 u44 44),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2920 49),(R Z7107 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z175,Z4188,Z175,Z175⟩,⟨(R u22 Z1086 22),Z5739,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2189,(R Z6542 u104 104),Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R Z7227 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4648,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1344,(R Z6020 u116 116),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6668,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),Z7434,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z716,Z5050,Z716,Z716⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6148,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6865 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3561,(R (R Z7682 u92 92) u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R (R Z7826 u44 44) u104 104),(R u65 Z30 65)⟩,⟨Z969,Z5462,Z969,Z969⟩,⟨Z1978,Z6336,Z1978,Z1978⟩,⟨(R u42 Z2982 42),Z7126,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R u65 Z226 65),Z4326,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1168,Z5827,Z1168,Z1168⟩,⟨(R u100 Z2273 100),Z6568,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3212,(R Z7245 u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z544 79),Z4720,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1404,Z6052,Z1404,Z1404⟩,⟨(R Z2504 u104 104),(R Z6690 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3321,(R Z7481 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z735 15),Z5115,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6184,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2727 113),Z6915,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3619,Z7704,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z985,Z5603,Z985,Z985⟩,⟨Z2038,Z6447,Z2038,Z2038⟩,⟨(R u127 Z3049 127),(R (R Z7153 u44 44) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z300,Z4452,Z300,Z300⟩,⟨(R Z1256 u26 26),Z5863,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2326,Z6599,Z2326,Z2326⟩,⟨(R u63 Z3232 63),(R (R Z7284 u44 44) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z612 u92 92),Z4934,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1481,(R Z6082 u44 44),Z1481,Z1481⟩,⟨(R u113 Z2533 113),Z6712,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3413,(R (R Z7636 u92 92) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z755 79),Z5167,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1798 100),Z6211,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u102 Z2791 102),Z6983,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3680,(R Z7734 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4124,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1064,Z5661,Z1064,Z1064⟩,⟨(R Z2134 u106 106),Z6494,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3109,(R Z7171 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z4534,(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨(R u90 Z1320 90),Z5968,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2364,(R Z6632 u104 104),Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R Z7350 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),Z5006,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,Z6110,Z1516,Z1516⟩,⟨(R u49 Z2549 49),(R Z6818 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,(R (R Z7662 u44 44) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),Z5214,(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,⟨Z1885,Z6232,Z1885,Z1885⟩,⟨(R u127 Z2852 127),(R Z7041 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3733,(R Z7754 u44 44),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R Z7797 u104 104),(R u1 Z9 1)⟩,⟨Z939,Z5304,Z939,Z939⟩,⟨(R u102 Z1960 102),Z6286,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2943 113),(R (R Z7111 u92 92) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u100 Z182 100),Z4208,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u24 (R u22 Z1090 22) 24),Z5745,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2217,(R Z6551 u44 44),Z2217,Z2217⟩,⟨(R u127 Z3166 127),(R (R Z7231 u92 92) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4684,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1367,Z6028,Z1367,Z1367⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6672,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7439 u44 44),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z720,Z5054,Z720,Z720⟩,⟨Z1606,Z6156,Z1606,Z1606⟩,⟨Z2658,(R (R Z6875 u44 44) u116 116),Z2658,Z2658⟩,⟨Z3581,(R (R Z7686 u92 92) u116 116),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z35,Z3868,(R Z7833 u44 44),Z35⟩,⟨Z973,Z5499,Z973,Z973⟩,⟨Z1989,Z6346,Z1989,Z1989⟩,⟨(R u90 Z2998 90),(R Z7130 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z237 65),Z4352,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),Z5831,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u100 Z2277 100),Z6579,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3218,(R Z7254 u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z555 79),Z4906,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1414,Z6062,Z1414,Z1414⟩,⟨(R u49 Z2514 49),Z6695,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,(R Z7583 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z743 79),Z5127,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,Z6194,Z1712,Z1712⟩,⟨(R u113 Z2738 113),(R Z6934 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,(R (R Z7715 u104 104) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4064,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z989 24),Z5607,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R (R Z2056 u8 8) u36 36) u38 38),(R Z6460 u92 92),(R (R (R Z2056 u8 8) u36 36) u38 38),(R (R (R Z2056 u8 8) u36 36) u38 38)⟩,⟨(R u127 Z3057 127),(R Z7157 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4468,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u90 Z1262 90),Z5869,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2344,(R Z6611 u44 44),Z2344,Z2344⟩,⟨(R u63 Z3239 63),(R Z7290 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z616 u92 92),Z4962,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1496,Z6088,Z1496,Z1496⟩,⟨(R u113 Z2537 113),Z6748,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3434,(R Z7641 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z761 15),Z5178,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,(R Z6215 u44 44),Z1817,Z1817⟩,⟨Z2806,(R Z6989 u116 116),Z2806,Z2806⟩,⟨Z3690,Z7740,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4144,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1072 u86 86),Z5694,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u42 Z2143 42),Z6510,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7185 u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4542,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1324 90),Z5992,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2377,(R Z6646 u104 104),Z2377,Z2377⟩,⟨(R u127 Z3261 127),(R Z7381 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z671,Z5010,Z671,Z671⟩,⟨(R u90 Z1532 90),(R Z6122 u92 92),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2574 113),(R (R Z6826 u92 92) u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3496,(R (R (R Z7668 u44 44) u92 92) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5221,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),(R Z6246 u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2871,Z7052,Z2871,Z2871⟩,⟨Z3756,(R Z7759 u44 44),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,Z7807,(R u65 Z20 65)⟩,⟨Z949,Z5432,Z949,Z949⟩,⟨(R u102 Z1970 102),Z6310,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2955 113),(R (R Z7115 u92 92) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),Z4232,(R u100 (R u72 Z186 72) 100),(R u100 (R u72 Z186 72) 100)⟩,⟨(R u22 Z1094 22),Z5749,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2229,(R Z6558 u116 116),Z2229,Z2229⟩,⟨Z3195,(R Z7236 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R Z507 u106 106),Z4700,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1390 u92 92),Z6034,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2475 u44 44),(R (R Z6679 u44 44) u116 116),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3298 127),Z7443,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z726 15),Z5070,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1655 u92 92),Z6163,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2671 u36 36),(R Z6905 u92 92),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3589,Z7691,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R (R Z7843 u44 44) u116 116),(R u1 Z39 1)⟩,⟨(R u24 Z977 24),Z5506,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2003,Z6412,Z2003,Z2003⟩,⟨(R Z3012 u106 106),Z7136,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4362,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u24 Z1187 24),Z5835,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u100 Z2288 100),Z6587,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3222,(R Z7267 u44 44),Z3222,Z3222⟩⟩,⟨⟨Z579,Z4916,Z579,Z579⟩,⟨(R Z1420 u26 26),Z6067,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u113 Z2525 113),(R Z6702 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R Z7616 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z747 79),Z5136,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,Z6199,Z1765,Z1765⟩,⟨Z2750,(R Z6943 u116 116),Z2750,Z2750⟩,⟨Z3644,(R Z7725 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4092,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z5638,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2109,(R (R Z6474 u44 44) u92 92),Z2109,Z2109⟩,⟨Z3068,(R Z7163 u44 44),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z346 79),Z4492,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1268 90),(R Z5943 u116 116),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u42 Z2349 42),(R Z6619 u116 116),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3249 127),Z7305,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4980,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1502 22),Z6096,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2541,(R Z6761 u116 116),Z2541,Z2541⟩,⟨Z3452,(R (R Z7647 u44 44) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z768 15),Z5186,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1859 100),Z6220,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u127 Z2834 127),Z7010,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3696,Z7744,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4148,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u24 (R u22 Z1078 22) 24),Z5707,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨(R u42 Z2153 42),(R Z6524 u116 116),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u63 Z3126 63),Z7192,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4552,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1334 90),Z6000,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2384,(R Z6655 u44 44),Z2384,Z2384⟩,⟨(R u63 Z3266 63),(R (R Z7389 u44 44) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z693,Z5032,Z693,Z693⟩,⟨(R u90 Z1539 90),Z6130,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2593 u116 116),Z6835,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3536,(R (R Z7673 u44 44) u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5247,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1899 102),Z6256,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2880,(R Z7063 u44 44),Z2880,Z2880⟩,⟨Z3761,(R Z7763 u116 116),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R Z7822 u104 104),(R u65 Z24 65)⟩,⟨Z960,Z5451,Z960,Z960⟩,⟨(R (R u102 Z1974 102) u104 104),Z6326,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u42 Z2968 42),Z7120,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u1 Z201 1),Z4244,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1130 24),Z5823,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2237,Z6563,Z2237,Z2237⟩,⟨Z3199,(R Z7241 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z525 15),Z4712,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1400,Z6040,Z1400,Z1400⟩,⟨(R Z2479 u44 44),(R Z6684 u44 44),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3317,(R (R Z7469 u44 44) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z730 15),Z5098,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6170,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),Z6909,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,Z7695,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R Z7848 u44 44),(R u1 Z43 1)⟩,⟨(R u24 Z981 24),Z5595,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z2025 u104 104),Z6436,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3024 63),Z7146,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u72 Z284 72),Z4426,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u24 (R u22 Z1197 22) 24),Z5856,(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2312,Z6594,Z2312,Z2312⟩,⟨Z3226,(R Z7276 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R Z591 u44 44),Z4920,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1454,(R Z6076 u104 104),Z1454,Z1454⟩,⟨(R u113 Z2529 113),(R Z6707 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,Z7629,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z751 79),Z5145,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1787 u36 36),Z6204,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2774 u38 38),(R Z6971 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3661,Z7729,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4108,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),Z5651,(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z2128,(R (R Z6484 u92 92) u116 116),Z2128,Z2128⟩,⟨Z3089,(R Z7167 u116 116),Z3089,Z3089⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z4508,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨Z1277,Z5960,Z1277,Z1277⟩,⟨(R u42 Z2355 42),Z6624,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3253 127),(R (R Z7340 u92 92) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4991,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u22 Z1509 22),Z6102,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2545 49),(R Z6776 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3462,(R Z7651 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z788 79),Z5191,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6227,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u127 Z2846 127),(R (R Z7028 u44 44) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3716,(R Z7750 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4176,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u22 Z1082 22),Z5729,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R u42 Z2157 42) u44 44),Z6535,(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨(R u127 Z3151 127),Z7200,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4636,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z6011 u44 44),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u102 Z2394 102),(R Z6662 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3270 63),(R Z7423 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z697,Z5044,Z697,Z697⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6136,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z6844,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3553,(R (R Z7678 u44 44) u92 92),Z3553,Z3553⟩⟩,⟨⟨(R Z888 u26 26),Z5263,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1906 102),(R Z6266 u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7081,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3765,Z7775,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3793,Z7786,(R u1 Z6 1)⟩,⟨Z917,Z5287,Z917,Z917⟩,⟨(R u102 Z1957 102),Z6280,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2921 49),(R Z7108 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u72 Z178 72),Z4194,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z5740,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨(R Z2211 u44 44),(R Z6544 u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3163 127),(R Z7228 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u42 Z474 42),Z4676,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1356,Z6024,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6669,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),Z7435,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z717,Z5051,Z717,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6150 u44 44),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z6866 u104 104) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3572,(R Z7683 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R Z7828 u104 104),(R u65 Z31 65)⟩,⟨Z970,Z5463,Z970,Z970⟩,⟨Z1980,(R Z6338 u116 116),Z1980,Z1980⟩,⟨(R Z2987 u26 26),Z7127,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z227 65),Z4328,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),Z5828,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2274,Z6571,Z2274,Z2274⟩,⟨Z3213,Z7246,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z545 79),Z4724,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1411,(R Z6054 u92 92),Z1411,Z1411⟩,⟨(R Z2505 u104 104),(R Z6691 u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3324,(R Z7482 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z737 15),Z5116,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6186 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2731 113),Z6916,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3620,(R Z7709 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3926,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,Z5604,Z986,Z986⟩,⟨(R (R Z2051 u36 36) u38 38),Z6448,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3050 127),(R Z7154 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4456,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1257 u26 26),Z5864,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2329,Z6600,Z2329,Z2329⟩,⟨(R u63 Z3233 63),(R Z7285 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z613,Z4935,Z613,Z613⟩,⟨Z1482,(R Z6083 u44 44),Z1482,Z1482⟩,⟨(R u113 Z2534 113),Z6720,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R (R Z7638 u44 44) u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z757 79),Z5168,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1799 100),Z6212,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u102 Z2793 102),Z6984,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3683,Z7735,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4132,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1065,Z5662,Z1065,Z1065⟩,⟨Z2135,Z6496,Z2135,Z2135⟩,⟨(R Z3118 u116 116),(R Z7176 u92 92),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z406,Z4536,Z406,Z406⟩,⟨(R u90 Z1321 90),Z5980,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u42 Z2367 42),(R (R Z6636 u44 44) u104 104),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3258 127),Z7351,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5007,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u22 Z1520 22),Z6112,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2551 49),(R Z6819 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,(R Z7663 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),Z5218,(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨Z1886,Z6234,Z1886,Z1886⟩,⟨Z2855,Z7042,Z2855,Z2855⟩,⟨Z3735,Z7755,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R Z7802 u104 104),(R u1 Z12 1)⟩,⟨Z940,Z5307,Z940,Z940⟩,⟨(R u102 Z1967 102),Z6288,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2946 113),(R Z7112 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u100 Z183 100),Z4210,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z5746,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2218,(R Z6552 u44 44),Z2218,Z2218⟩,⟨Z3177,(R Z7232 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u90 Z497 90),Z4688,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1387,Z6030,Z1387,Z1387⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6674 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),Z7440,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z721,Z5056,Z721,Z721⟩,⟨(R u24 Z1617 24),(R Z6158 u116 116),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2665,Z6880,Z2665,Z2665⟩,⟨Z3582,(R Z7687 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R Z7835 u44 44),(R u1 Z36 1)⟩,⟨Z974,Z5502,Z974,Z974⟩,⟨Z1990,Z6348,Z1990,Z1990⟩,⟨Z3002,Z7131,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z238 65),Z4356,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 (R u22 Z1183 22) 24),Z5832,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨(R u100 Z2285 100),Z6580,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3219,Z7255,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z556 79),Z4908,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1415 u26 26),Z6063,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2515 49),Z6696,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3333,Z7584,Z3333,Z3333⟩⟩,⟨⟨(R u79 Z744 79),Z5133,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6195,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2739 113),Z6935,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,(R Z7716 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4072,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z990,Z5626,Z990,Z990⟩,⟨Z2083,(R (R Z6468 u92 92) u104 104),Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z7158 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z4470,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u90 Z1264 90),Z5870,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2345,(R Z6612 u44 44),Z2345,Z2345⟩,⟨(R u63 Z3242 63),Z7292,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z617 u92 92),Z4963,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1497,(R Z6091 u116 116),Z1497,Z1497⟩,⟨(R u113 Z2538 113),(R Z6752 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,(R Z7642 u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z762 15),Z5179,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1846 100),(R Z6216 u44 44),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2814 63),Z6990,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3691,(R Z7741 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4145,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1074 u86 86),Z5698,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u42 Z2144 42),Z6512,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R (R Z3123 u92 92) u116 116),Z7186,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4544,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1331 90),Z5995,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2378,(R Z6648 u104 104),Z2378,Z2378⟩,⟨(R u127 Z3263 127),(R Z7382 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z688,Z5011,Z688,Z688⟩,⟨(R u90 Z1533 90),(R Z6124 u92 92),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2575 113),(R Z6827 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3498,(R (R Z7669 u92 92) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5236,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R Z6248 u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u24 Z2872 24),Z7057,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3758,(R (R Z7760 u44 44) u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z7811 u44 44),(R u65 Z21 65)⟩,⟨Z950,Z5440,Z950,Z950⟩,⟨(R (R u102 Z1971 102) u104 104),Z6311,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2958 113),(R Z7116 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u100 Z187 100),Z4236,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u22 Z1095 22),Z5750,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2230,(R Z6559 u116 116),Z2230,Z2230⟩,⟨Z3196,Z7238,Z3196,Z3196⟩⟩,⟨⟨Z512,Z4704,Z512,Z512⟩,⟨(R Z1392 u92 92),Z6035,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2476 u44 44),(R (R Z6680 u44 44) u116 116),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3299 127),(R Z7448 u44 44),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z727 15),Z5072,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1656 u88 88),Z6164,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2672 u36 36),Z6906,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3591,(R Z7692 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R Z7845 u44 44),(R u1 Z40 1)⟩,⟨Z978,Z5507,Z978,Z978⟩,⟨Z2015,Z6416,Z2015,Z2015⟩,⟨Z3018,Z7139,Z3018,Z3018⟩⟩,⟨⟨(R u72 Z275 72),Z4364,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u24 Z1191 24),Z5853,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2291 u106 106),Z6588,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3223,Z7270,Z3223,Z3223⟩⟩,⟨⟨(R Z587 u44 44),Z4917,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1447,Z6068,Z1447,Z1447⟩,⟨(R u113 Z2526 113),(R Z6703 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3353,(R (R Z7624 u44 44) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z748 79),Z5140,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1782,Z6200,Z1782,Z1782⟩,⟨Z2753,Z6944,Z2753,Z2753⟩,⟨Z3645,(R Z7726 u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z87,Z4098,Z87,Z87⟩,⟨(R (R Z1019 u88 88) u116 116),Z5643,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2121,(R (R Z6476 u44 44) u92 92),Z2121,Z2121⟩,⟨Z3071,(R (R Z7164 u44 44) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u72 Z380 72),Z4496,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u90 Z1271 90),Z5954,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2351,(R Z6620 u116 116),Z2351,Z2351⟩,⟨(R u127 Z3250 127),(R Z7332 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4986,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1503,Z6098,Z1503,Z1503⟩,⟨(R u49 Z2542 49),Z6762,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R Z7648 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z785 79),Z5187,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z6222 u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u127 Z2837 127),(R (R Z7017 u44 44) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3697,Z7747,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4160,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z5726,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨(R u42 Z2154 42),Z6528,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3127 63),(R Z7195 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4628,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z6004 u104 104),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u102 Z2388 102),(R Z6656 u44 44),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3267 63),(R Z7390 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z694,Z5033,Z694,Z694⟩,⟨Z1542,Z6131,Z1542,Z1542⟩,⟨Z2594,(R Z6836 u116 116),Z2594,Z2594⟩,⟨Z3545,(R Z7674 u92 92),Z3545,Z3545⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5255,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1900 102),Z6258,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7066,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3762,Z7765,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R (R Z7823 u44 44) u104 104),(R u65 Z25 65)⟩,⟨Z964,Z5459,Z964,Z964⟩,⟨(R u102 Z1975 102),(R Z6330 u44 44),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u42 Z2971 42),(R Z7121 u104 104),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u1 Z213 1),Z4252,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1142,Z5824,Z1142,Z1142⟩,⟨Z2238,Z6564,Z2238,Z2238⟩,⟨Z3200,Z7242,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z531 15),Z4714,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1401,Z6042,Z1401,Z1401⟩,⟨Z2493,(R Z6686 u44 44),Z2493,Z2493⟩,⟨Z3318,(R Z7472 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),Z5099,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6172,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6910 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,Z7696,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R Z7852 u116 116),(R u1 Z44 1)⟩,⟨(R u24 Z982 24),Z5596,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2027 u104 104),(R Z6440 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3025 63),Z7148,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4428,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨(R u24 Z1200 24),Z5857,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2313,Z6595,Z2313,Z2313⟩,⟨Z3227,(R Z7278 u44 44),Z3227,Z3227⟩⟩,⟨⟨Z593,Z4922,Z593,Z593⟩,⟨Z1470,Z6078,Z1470,Z1470⟩,⟨(R u113 Z2530 113),(R Z6708 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3373,(R Z7633 u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z752 79),Z5146,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1788 u36 36),(R Z6206 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2781,(R (R Z6977 u44 44) u92 92),Z2781,Z2781⟩,⟨Z3663,(R Z7730 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4112,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,Z5655,Z1023,Z1023⟩,⟨(R Z2130 u106 106),(R Z6488 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3092 u44 44),Z7168,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4512,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1280,Z5962,Z1280,Z1280⟩,⟨Z2358,Z6625,Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R Z7341 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4997,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,Z6104,Z1510,Z1510⟩,⟨(R u49 Z2546 49),Z6777,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3463,(R (R Z7655 u44 44) u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u79 (R u72 Z789 72) 79),Z5209,(R u79 (R u72 Z789 72) 79),(R u79 (R u72 Z789 72) 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6228,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u127 Z2847 127),(R Z7029 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3718,(R (R Z7751 u104 104) u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4178,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u22 Z1083 22),Z5730,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R u42 Z2158 42) u44 44),Z6536,(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨(R u127 Z3152 127),Z7201,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z455,Z4637,Z455,Z455⟩,⟨(R (R u90 Z1340 90) u92 92),Z6015,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R Z2397 u106 106),(R Z6663 u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3271 63),(R Z7424 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z705,Z5047,Z705,Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6139,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),Z6847,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3555,(R (R (R Z7679 u44 44) u92 92) u116 116),Z3555,Z3555⟩⟩,⟨⟨(R u90 Z904 90),Z5264,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1913,(R Z6268 u104 104),Z1913,Z1913⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7102 u44 44),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3767,(R Z7776 u104 104),Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29460 ok29460)
