import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s33861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 909804095509299212) (lf 57349)) (node (lf 6509830169) (lf 1135020368882270286) (lf 6509830169) (lf 6509830169)) (node (lf 118210990497927) (lf 864786791067549742) (lf 118210990497927) (lf 118210990497927)) (node (lf 138554573168874) (lf 12818251812) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 9740205143286557491204) (lf 3252619) (lf 7305757411287486660628) (lf 9740205143286557491204)) (node (lf 25841409253391) (lf 7600878292670588829712) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893198023) (lf 7379562420672666271798) (lf 13893198023) (lf 13893198023)) (node (lf 16443547829) (lf 122608163455032) (lf 16443547829) (lf 16443547829))) (node (node (lf 1224988445433233416) (lf 963859940656201752) (lf 909835981346619428) (lf 1224988445433233416)) (node (lf 134702859460757) (lf 9297942723055982067736) (lf 134702859460757) (lf 134702859460757)) (node (lf 794697) (lf 8855446071655795523656) (lf 794697) (lf 794697)) (node (lf 1007679) (lf 1062977068226936936) (lf 1007679) (lf 1007679))) (node (node (lf 31337759301641) (lf 864791194952532022) (lf 8560181060790966075442) (lf 31337759301641)) (node (lf 8389140541) (lf 1135002771930857500) (lf 8389140541) (lf 8389140541)) (node (lf 7315693637) (lf 1004384090159480844) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 7305757404690416893960) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3539279) (lf 8707745985290935238668) (lf 1597575)) (node (lf 1368227) (lf 1135039058432458864) (lf 1368227) (lf 1368227)) (node (lf 4899512329) (lf 8265069182209072152622) (lf 4899512329) (lf 4899512329)) (node (lf 16040911055) (lf 127556167467044) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 3383707) (lf 765703198936973348) (lf 2885787659)) (node (lf 1581201) (lf 900799095412162576) (lf 1581201) (lf 1581201)) (node (lf 131956429406408) (lf 8265006138411358617658) (lf 131956429406408) (lf 131956429406408)) (node (lf 1056885) (lf 134153237332024) (lf 1056885) (lf 1056885))) (node (node (lf 3422724115) (lf 107215269134364) (lf 801731996895559718) (lf 3422724115)) (node (lf 135801968320663) (lf 7084387477402337886232) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 1135030259721961548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445859000902036996286) (lf 7453115184498247565320) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 87971199090824) (lf 1008913531397734458) (lf 1098981670956531768) (lf 87971199090824)) (node (lf 1564735) (lf 927843783054671900) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 891789698409218060) (lf 6912794663) (lf 6912794663)) (node (lf 3260711) (lf 6567707499954620760076) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 747678904554389524) (lf 4630683653)) (node (lf 1368201) (lf 837748699420655632) (lf 1368201) (lf 1368201)) (node (lf 58829174317131) (lf 7896044232040197341236) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177961) (lf 1044957720237375526) (lf 16175177961) (lf 16175177961))) (node (node (lf 1946296333) (lf 837759150552727568) (lf 1044928579017981988) (lf 1946296333)) (node (lf 133602945179827) (lf 9298086833846011674640) (lf 133602945179827) (lf 133602945179827)) (node (lf 14430134419) (lf 7896107289032050409536) (lf 14430134419) (lf 14430134419)) (node (lf 16980599027) (lf 945863680263340100) (lf 16980599027) (lf 16980599027))) (node (node (lf 29139004465171) (lf 810743601377476654) (lf 846770192461004842) (lf 29139004465171)) (node (lf 1531963) (lf 7896107267041817853976) (lf 1531963) (lf 1531963)) (node (lf 1585337444088922144) (lf 630578720997998600) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17248952513) (lf 74770549080072) (lf 17248952513) (lf 17248952513))) (node (node (lf 10477894764999764770828) (lf 1080971125838446656) (lf 7748515319844572790844) (lf 10477894764999764770828)) (node (lf 17248559293) (lf 1135017065582231580) (lf 17248559293) (lf 17248559293)) (node (lf 15638241481) (lf 860280997248581652) (lf 15638241481) (lf 15638241481)) (node (lf 3162419) (lf 945832893064970252) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 8707628896098669903892) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 8264925050528321617936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928551710789) (lf 9298059832039456702516) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662515) (lf 1062972119015325738) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154239499) (lf 1134996725959720976) (lf 115454224302116) (lf 3154239499)) (node (lf 64324987412517) (lf 900803493189877784) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839151127) (lf 8855446067257749012544) (lf 5839151127) (lf 5839151127)) (node (lf 14020102025498824900668) (lf 1062958370959122502) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 3691192343) (lf 1008913530592428078) (lf 846774590507515954) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 9298122867041077215256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 891787499385962504) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 801715504221143048) (lf 3293449) (lf 3293449))) (node (node (lf 1564833) (lf 117653516156963) (lf 7748542345840383574084) (lf 1564833)) (node (lf 11953940561512599404548) (lf 6715425586424339398702) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9224444023324234301610) (lf 945860935041040404) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3350935) (lf 7305676342096147333132) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3162443) (lf 1098955282677432332) (lf 155655)) (node (lf 10805780625) (lf 1135024766928781398) (lf 10805780625) (lf 10805780625)) (node (lf 7896134315035445444742) (lf 9298023799943902789678) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211051) (lf 107764957872164) (lf 7584211051) (lf 7584211051))) (node (node (lf 10268778631) (lf 3473785) (lf 8707709960891962720276) (lf 10268778631)) (node (lf 11142328850567594819598) (lf 7379535378184181071888) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893165199) (lf 8855301946572114755638) (lf 13893165199) (lf 13893165199)) (node (lf 974935) (lf 108864469516344) (lf 974935) (lf 974935))) (node (node (lf 9731956877) (lf 1008895936929988632) (lf 1044946171204288548) (lf 9731956877)) (node (lf 1098981675319574676) (lf 810731500911099928) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1549291054145536024) (lf 981897974504865868) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 2105595) (lf 1099005867393450088) (lf 2105595) (lf 2105595))) (node (node (lf 3825410069) (lf 963877534855512118) (lf 9002920932959310135346) (lf 3825410069)) (node (lf 68723570810909) (lf 98961147199516) (lf 68723570810909) (lf 68723570810909)) (node (lf 6778560549) (lf 860278797688422412) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 7305793433487435923464) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3277139) (lf 8560181039900245147660) (lf 1335443)) (node (lf 1368103) (lf 6715299469142098378768) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 9298122879135705120814) (lf 128106595147973) (lf 128106595147973)) (node (lf 1974385) (lf 129757338239012) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 3506559) (lf 882796790993436708) (lf 10403029131)) (node (lf 131954281660560) (lf 8265042144118633463824) (lf 131954281660560) (lf 131954281660560)) (node (lf 1080987069697294480) (lf 8265042167208377647162) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1056873) (lf 909830485197799484) (lf 1056873) (lf 1056873))) (node (node (lf 5570256915) (lf 13086851100) (lf 1062940778772758566) (lf 5570256915)) (node (lf 1107989974220062870) (lf 8855274908481676066840) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2072801) (lf 8265123247394833252438) (lf 2072801) (lf 2072801)) (node (lf 8658067553) (lf 666607514057605128) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959660571) (lf 900827140743299136) (lf 1062957271447273528) (lf 3959660571)) (node (lf 516143) (lf 900825483422728220) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 945832893937762316) (lf 15638257831) (lf 15638257831)) (node (lf 3326251) (lf 7453151215494289850380) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 846758097832935444) (lf 13221568645)) (node (lf 1400875) (lf 927820693310242832) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 7379562419573154644020) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105585) (lf 860285396771553322) (lf 2105585) (lf 2105585))) (node (node (lf 81000833945388945089052676) (lf 900827137522073616) (lf 846774590507466788) (lf 81000833945388945089052676)) (node (lf 8929043885775664726162) (lf 9298122862643030704144) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728661) (lf 9298059838636526469184) (lf 1728661) (lf 1728661)) (node (lf 16846315707) (lf 1044957722250641476) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182836929063844724740) (lf 837765199141748782) (lf 1044928579018096682) (lf 10182836929063844724740)) (node (lf 94905178124558541550600218) (lf 927825091357147160) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 74773166325768) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 909801896485879816) (lf 3187075) (lf 3187075))) (node (node (lf 10478020867438799912972) (lf 109964249628744) (lf 7453376421863937851452) (lf 10478020867438799912972)) (node (lf 581699) (lf 123151745384476) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 1004400583371014164) (lf 7315742795) (lf 7315742795)) (node (lf 3326259) (lf 6272640659568023879692) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 7231925398996240449556) (lf 13355835527)) (node (lf 4093992973) (lf 6862999522521609830416) (lf 4093992973) (lf 4093992973)) (node (lf 1495237412451287052) (lf 1080962874132234292) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16846315699) (lf 105015306289202) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 107212584484888) (lf 882808885621522468) (lf 9731956875)) (node (lf 64325524332597) (lf 1008889885857382424) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116164807) (lf 963880277192048712) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249050813) (lf 1044946177043005514) (lf 17249050813) (lf 17249050813))) (node (node (lf 10268893331) (lf 819754099167117364) (lf 945853783786061874) (lf 10268893331)) (node (lf 35738222026781) (lf 8855446045267516456984) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 945860934235734024) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 7453286321284087955464) (lf 3408145) (lf 3408145))) (node (node (lf 1564827) (lf 123158389325900) (lf 9003056050843736145988) (lf 1564827)) (node (lf 1026930679425286276) (lf 810743595539005486) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389501035) (lf 1044916484390510612) (lf 8389501035) (lf 8389501035)) (node (lf 3473729) (lf 8707628891700623392780) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 7748479264659274694668) (lf 1106053)) (node (lf 15100813457) (lf 1080983770423492698) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 8043681231726390607918) (lf 1646665) (lf 1646665)) (node (lf 7449960527) (lf 108858027065380) (lf 7449960527) (lf 7449960527))) (node (node (lf 110511187370117) (lf 3375485) (lf 8560172037099036901396) (lf 110511187370117)) (node (lf 16040452263) (lf 8855274904083629555728) (lf 16040452263) (lf 16040452263)) (node (lf 13893181585) (lf 8855337975369133785142) (lf 13893181585) (lf 13893181585)) (node (lf 16577880279) (lf 115461539381304) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940489) (lf 1134996726496591896) (lf 1098993765584617508) (lf 9731940489)) (node (lf 31339772796951) (lf 9297969744653746339864) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626072629275) (lf 981902372551442508) (lf 67626072629275) (lf 67626072629275)) (node (lf 2056439) (lf 5460866824533992112136) (lf 2056439) (lf 2056439))) (node (node (lf 84626873552489231146975240) (lf 1135014320695902262) (lf 9003056040948131495986) (lf 84626873552489231146975240)) (node (lf 139100906021045) (lf 1080962874132037660) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443613413) (lf 860285394758287372) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 8560181037701221892104) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3178841) (lf 8560199054298754662412) (lf 872488965)) (node (lf 10847144912193109418018) (lf 684626313297985552) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128106595147913) (lf 6863008549512073887796) (lf 128106595147913) (lf 128106595147913)) (node (lf 13577380161132323242088) (lf 860280998456541222) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624270987) (lf 89619861569552) (lf 1044926379994693668) (lf 13624270987)) (node (lf 63225878470707) (lf 963849490866470928) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033618214931) (lf 1135009369000869946) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056315) (lf 1098983325056270396) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 119857706909724) (lf 7305793449980110340134) (lf 10403094675)) (node (lf 3825655861) (lf 7600923333064909127704) (lf 3825655861) (lf 3825655861)) (node (lf 778331) (lf 9298239994716249522262) (lf 778331) (lf 778331)) (node (lf 1056833) (lf 6936642379230459625480) (lf 1056833) (lf 1056833))) (node (node (lf 12550627475) (lf 107215269232704) (lf 1098987168514752568) (lf 12550627475)) (node (lf 1564847) (lf 1080969471201902620) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 1062954524816015372) (lf 16577781927) (lf 16577781927)) (node (lf 3506477) (lf 747674506507878412) (lf 3506477) (lf 3506477)))) (node (node (node (lf 882786900221427845) (lf 3539297) (lf 1044916484390027284) (lf 882786900221427845)) (node (lf 102816082649227) (lf 1134986279256293392) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410416439435) (lf 8043645206227906461748) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679219) (lf 882810541734133802) (lf 7852679219) (lf 7852679219))) (node (node (lf 9664831626) (lf 927848735286345744) (lf 945853783786012708) (lf 9664831626)) (node (lf 33538930286643) (lf 8855446040869469945872) (lf 33538930286643) (lf 33538930286643)) (node (lf 2007237) (lf 1008911876090331200) (lf 2007237) (lf 2007237)) (node (lf 9298289549712696230074) (lf 1099000917779185732) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268876947) (lf 900827139535339566) (lf 8560136020396645777450) (lf 10268876947)) (node (lf 103916399583387) (lf 1080947480969445400) (lf 103916399583387) (lf 103916399583387)) (node (lf 942187) (lf 105012487716872) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 1098953083654012936) (lf 3285391) (lf 3285391))) (node (node (lf 778273) (lf 981894683016511560) (lf 8707773033276978577468) (lf 778273)) (node (lf 1630403) (lf 1008919572671741980) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 860290892853379092) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 7305658327697637818380) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 8707664924895688933396) (lf 7305658333200028598407)) (node (lf 7315365925) (lf 7896017190651223769104) (lf 7315365925) (lf 7315365925)) (node (lf 1695823) (lf 8855364995867386429492) (lf 1695823) (lf 1695823)) (node (lf 68727329415221) (lf 891817741525762098) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13892706443) (lf 837759151089598488) (lf 1062952873400696868) (lf 13892706443)) (node (lf 33538661720085) (lf 6715398552731947221016) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951382) (lf 1135017065582264392) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980484285) (lf 1062960575552520266) (lf 16980484285) (lf 16980484285))) (node (node (lf 12282159251) (lf 98966985867316) (lf 9002857882564526833714) (lf 12282159251)) (node (lf 68723570860085) (lf 837765192095219740) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 1044909887320743944) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 9002812823478508863496) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140627507527822) (lf 138551552344140) (lf 8707908146763358076998) (lf 8191210140627507527822)) (node (lf 56630687883271) (lf 7084369475098456277038) (lf 56630687883271) (lf 56630687883271)) (node (lf 8389533805) (lf 1098983322371915796) (lf 8389533805) (lf 8389533805)) (node (lf 3178821) (lf 7231925394598193938444) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 7305793435686459179020) (lf 1597573)) (node (lf 303139) (lf 1080987066810892384) (lf 303139) (lf 303139)) (node (lf 7047028807) (lf 981880382318805038) (lf 7047028807) (lf 7047028807)) (node (lf 16175194319) (lf 122609103093796) (lf 16175194319) (lf 16175194319))) (node (node (lf 13490069641) (lf 3473789) (lf 8707773011286746021908) (lf 13490069641)) (node (lf 1581231) (lf 7600923328666862616592) (lf 1581231) (lf 1581231)) (node (lf 16175079625) (lf 9298140897932261146678) (lf 16175079625) (lf 16175079625)) (node (lf 16577650871) (lf 127558314950712) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187981) (lf 107214463729692) (lf 6567806593440074252326) (lf 1187981)) (node (lf 93696104730989123407757334) (lf 7600878297068635340824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14698569931) (lf 1008926169741606988) (lf 14698569931) (lf 14698569931)) (node (lf 2023647) (lf 630578718380752904) (lf 2023647) (lf 2023647))) (node (node (lf 720660063086346376) (lf 102265520750650) (lf 909830483788398648) (lf 720660063086346376)) (node (lf 1135012671898730676) (lf 100060658843676) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1892455) (lf 860290892316508172) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 8707908112678497615880) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 9002956940865608237068) (lf 1409392645)) (node (lf 12282290311) (lf 8855121781696298680336) (lf 12282290311) (lf 12282290311)) (node (lf 15638012041) (lf 8264961099116549947444) (lf 15638012041) (lf 15638012041)) (node (lf 1657395039200706664) (lf 860290894061338662) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 7453250302387237781643) (lf 810737552788455440) (lf 846770192460890148) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 1134986279256686608) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512451469747699730) (lf 9298167921729048674362) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255332443) (lf 1004411581708681284) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013756563) (lf 131952334995484) (lf 801734195918815274) (lf 12013756563)) (node (lf 35737953542169) (lf 8855301930079440338968) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827035) (lf 14965792804) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 9002677715489687502856) (lf 17249050865) (lf 17249050865))) (node (node (lf 33537051025429) (lf 981891934036115520) (lf 1062977062656868408) (lf 33537051025429)) (node (lf 96718788228421268288241696) (lf 963880277192015900) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584161893) (lf 105013292859412) (lf 7584161893) (lf 7584161893)) (node (lf 3440943) (lf 846753699786424332) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4764852231) (lf 3309923) (lf 7231871355800711905300) (lf 4764852231)) (node (lf 837765199679471754) (lf 7379481334988652527632) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981897982089117834) (lf 900818886621462580) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111830139851395719213236274) (lf 1044940128319766570) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1140973579) (lf 1008895936393117712) (lf 103358120001572) (lf 1140973579)) (node (lf 33538661834789) (lf 810731499300290584) (lf 33538661834789) (lf 33538661834789)) (node (lf 134154513055892) (lf 9298086860234290741312) (lf 134154513055892) (lf 134154513055892)) (node (lf 114852675792889672658419772) (lf 1044943978019749958) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12147957909) (lf 963865988708352046) (lf 9002902914162754109482) (lf 12147957909)) (node (lf 7010609527555859234970) (lf 8265069170114444247064) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 882810539452432392) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 6936741458422261956616) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 1080973874818842696) (lf 9003074060844199149628) (lf 86441664369572614215221262)) (node (lf 11953940561512800755778) (lf 1008926169741606940) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040943787) (lf 891817739512496148) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 6567806579146423091212) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852274697) (lf 3178869) (lf 1044916484390191124) (lf 40133852274697)) (node (lf 1351139264657915916) (lf 9297969740255699828752) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 12322848423038629232654) (lf 8855446060660679245876) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16443662517) (lf 1062954527366152242) (lf 16443662517) (lf 16443662517))) (node (node (lf 7600842263877932630150) (lf 900809545872900120) (lf 945863679390810148) (lf 7600842263877932630150)) (node (lf 93091568025198314593337364) (lf 7600842268271616311320) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510272537) (lf 8265105225299742343240) (lf 6510272537) (lf 6510272537)) (node (lf 1056863) (lf 1044950569250971730) (lf 1056863) (lf 1056863))) (node (node (lf 14429905047) (lf 1008905283517022260) (lf 8707746006181656166450) (lf 14429905047)) (node (lf 4362575925) (lf 927837185984806940) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 1098983321566609416) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 1044909887320424456) (lf 3277077) (lf 3277077))) (node (node (lf 4362346525) (lf 1008919579315667022) (lf 8707908153360427843666) (lf 4362346525)) (node (lf 98531217821732469624815622) (lf 8264979110216524578862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110016824881924623630630988) (lf 105014769303588) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3293509) (lf 9002812825677532119052) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 945832893065134092) (lf 155653)) (node (lf 4362346513) (lf 981902379597906006) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 7600923345159537033262) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554371817700) (lf 14965735460) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9740205143287027277830) (lf 3408249) (lf 7453331363877431509012) (lf 9740205143287027277830)) (node (lf 61026049810471) (lf 7896026197850478526480) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040714443) (lf 864791189114060854) (lf 16040714443) (lf 16040714443)) (node (lf 1135041812513980596) (lf 107764957872184) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1224996691971784716) (lf 963877532842246168) (lf 1044943972181000228) (lf 1224996691971784716)) (node (lf 103366241173652) (lf 6715425574329711493144) (lf 103366241173652) (lf 103366241173652)) (node (lf 6510157849) (lf 9298167929425630068808) (lf 6510157849) (lf 6510157849)) (node (lf 974959) (lf 1062977062656868447) (lf 974959) (lf 974959))) (node (node (lf 31338296188949) (lf 878307492667850806) (lf 9002902918560800620594) (lf 31338296188949)) (node (lf 68723839311901) (lf 819754091852234780) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 105012755988492) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 8560136001704948105224) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3162451) (lf 9002893890470824935436) (lf 1204363)) (node (lf 1400995) (lf 684626310076760080) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 9298086850338686091310) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 127550328922148) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 3408255) (lf 801731996492808228) (lf 5033271307)) (node (lf 1974465) (lf 7600959357463881646096) (lf 1974465) (lf 1974465)) (node (lf 123159128375440) (lf 8855301948771138011194) (lf 123159128375440) (lf 123159128375440)) (node (lf 958569) (lf 134155384815672) (lf 958569) (lf 958569))) (node (node (lf 5570207763) (lf 109962102112284) (lf 846767993437749286) (lf 5570207763)) (node (lf 855784546461073558) (lf 7379535382582227583000) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843419) (lf 1135039055815114828) (lf 1843419) (lf 1843419)) (node (lf 2105473) (lf 8559919828922833928200) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 1080966176089964602) (lf 891820483057057848) (lf 1269787)) (node (lf 532543) (lf 1008908577555300380) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 909832137485139980) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 666609714423037964) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 765693303332306964) (lf 4630814725)) (node (lf 1908903) (lf 864770297587531792) (lf 1908903) (lf 1908903)) (node (lf 50033081278475) (lf 8264979113515059462196) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175177961) (lf 1062954526560845862) (lf 16175177961) (lf 16175177961))) (node (node (lf 42333143965709) (lf 864780748316999696) (lf 1062942977795899428) (lf 42333143965709)) (node (lf 133603213615283) (lf 8043744265628499492880) (lf 133603213615283) (lf 133603213615283)) (node (lf 8929206034056095482002) (lf 8043681241621995257920) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599019) (lf 1004418178778546244) (lf 16980599019) (lf 16980599019))) (node (node (lf 29139004497941) (lf 878300895061114926) (lf 882798990016839722) (lf 29139004497941)) (node (lf 33539064487979) (lf 8265042148516679974936) (lf 33539064487979) (lf 33539064487979)) (node (lf 2105569) (lf 860268901815189512) (lf 2105569) (lf 2105569)) (node (lf 17248821441) (lf 846751500763168776) (lf 17248821441) (lf 17248821441))) (node (node (lf 10478020867438799962132) (lf 1135012670153392192) (lf 8560172059089269456956) (lf 10478020867438799962132)) (node (lf 1153027620231151776) (lf 113254932774940) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175145161) (lf 765693306889125908) (lf 16175145161) (lf 16175145161)) (node (lf 3195187) (lf 1044912086343516172) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 9002776801278559600660) (lf 11208302727)) (node (lf 4093992997) (lf 8855220860888101011472) (lf 4093992997) (lf 4093992997)) (node (lf 42336231399437) (lf 963869282075770932) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880275) (lf 1098983323848310826) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723147) (lf 1134986279256612880) (lf 127550328602660) (lf 5301723147)) (node (lf 64324987412501) (lf 83567984214040) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839052823) (lf 9298167925027583557696) (lf 5839052823) (lf 5839052823)) (node (lf 16980599021) (lf 1098987173548294214) (lf 16980599021) (lf 16980599021))) (node (node (lf 3691175955) (lf 1080959579020197934) (lf 882803388063350834) (lf 3691175955)) (node (lf 1548349) (lf 8265123213309972791320) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1004411577682149384) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 6936777487219280986120) (lf 3326217) (lf 3326217))) (node (node (lf 1826977) (lf 117660831105100) (lf 9002920942854914785348) (lf 1826977)) (node (lf 15369576645) (lf 6862999539014284247086) (lf 15369576645) (lf 15369576645)) (node (lf 1941613) (lf 945837291984273428) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 7453250294686092181516) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286727) (lf 3244363) (lf 7231970430594467725324) (lf 286727)) (node (lf 12953329817) (lf 1008926174237950042) (lf 12953329817) (lf 12953329817)) (node (lf 8486430125394151096454) (lf 900815588086579246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211047) (lf 107758515421220) (lf 7584211047) (lf 7584211047))) (node (node (lf 110511187370119) (lf 3539321) (lf 9002857866071852417044) (lf 110511187370119)) (node (lf 11745452199) (lf 837748700628860944) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092016033906830) (lf 9298023804341949300790) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974903) (lf 122608834625592) (lf 974903) (lf 974903))) (node (node (lf 9731956873) (lf 1008889885857701912) (lf 1062960569982205988) (lf 9731956873)) (node (lf 134153036538004) (lf 7896017195049270280216) (lf 134153036538004) (lf 134153036538004)) (node (lf 1794139) (lf 1008919572671742028) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 1099008064269221996) (lf 2105591) (lf 2105591))) (node (node (lf 31338296188937) (lf 1008913531129298998) (lf 8560235103986494619698) (lf 31338296188937)) (node (lf 8389107741) (lf 927840484519739420) (lf 8389107741) (lf 8389107741)) (node (lf 15906709733) (lf 1004393985764278284) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 7453367386077380771848) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3293523) (lf 8707754992490189996044) (lf 1597587)) (node (lf 30239724199943) (lf 6862873421732043227152) (lf 30239724199943) (lf 30239724199943)) (node (lf 110514274869385) (lf 8855446057362144362542) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856946281) (lf 134153237332004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476770955) (lf 3539327) (lf 891803990382395428) (lf 11476770955)) (node (lf 1466419) (lf 8855337954478412857360) (lf 1466419) (lf 1466419)) (node (lf 131956429357200) (lf 9298059835337991585850) (lf 131956429357200) (lf 131956429357200)) (node (lf 8657903673) (lf 1044940129527726140) (lf 8657903673) (lf 8657903673))) (node (node (lf 5570453523) (lf 113260637044764) (lf 7231970444888118886438) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 9297996766251510611992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16913268954) (lf 8855419057754612645974) (lf 16913268954) (lf 16913268954)) (node (lf 8658067521) (lf 6272559592575707807752) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 105558217064483) (lf 1098986069003108408) (lf 6107144219)) (node (lf 1581247) (lf 105558217064476) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 1044940126306500620) (lf 16040911047) (lf 16040911047)) (node (lf 3375405) (lf 8559955859918876213260) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 882786895388770324) (lf 10000375941)) (node (lf 3959808043) (lf 981863889643995152) (lf 3959808043) (lf 3959808043)) (node (lf 99740291233316286277107722) (lf 864790089602433076) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990771) (lf 105014769418282) (lf 1990771) (lf 1990771))) (node (node (lf 79174300680324) (lf 89619861962768) (lf 882803388063301668) (lf 79174300680324)) (node (lf 8929061900174174208146) (lf 8265123208911926280208) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443400389) (lf 927847081589702720) (lf 16443400389) (lf 16443400389)) (node (lf 16846250203) (lf 1062957277017636932) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182836931262867980292) (lf 864786796906020910) (lf 1062942977796014122) (lf 10182836931262867980292)) (node (lf 103916399648939) (lf 963853888912982040) (lf 103916399648939) (lf 103916399648939)) (node (lf 827459) (lf 122604673597448) (lf 827459) (lf 827459)) (node (lf 3195139) (lf 945830694041714696) (lf 3195139) (lf 3195139))) (node (node (lf 270363) (lf 927851487487967304) (lf 8560181066288524214332) (lf 270363)) (node (lf 614467) (lf 131948912148508) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 105013293023252) (lf 7315742763) (lf 7315742763)) (node (lf 3424565) (lf 747674507715854348) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 7305712375291212873748) (lf 11208417415)) (node (lf 7315365931) (lf 7084360451406527102992) (lf 7315365931) (lf 7315365931)) (node (lf 12249124496039062568972) (lf 1135006070465986612) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16309182643) (lf 122607492333618) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 783715955561054232) (lf 891816085010481188) (lf 9731956871)) (node (lf 31339638464533) (lf 1080947480969052184) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 981894675969966152) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549869) (lf 1044946171204460618) (lf 16980549869) (lf 16980549869))) (node (node (lf 10268893319) (lf 837768497676632116) (lf 1044932977064607794) (lf 10268893319)) (node (lf 68723839311931) (lf 9298167903037351002136) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 945830694914506760) (lf 1925315) (lf 1925315)) (node (lf 3440913) (lf 7748434226463977652232) (lf 3440913) (lf 3440913))) (node (node (lf 1237135) (lf 131952334995532) (lf 9003074065242245660740) (lf 1237135)) (node (lf 1630279) (lf 8264952088618760306734) (lf 1630279) (lf 1630279)) (node (lf 7315742797) (lf 1044957719029415956) (lf 7315742797) (lf 7315742797)) (node (lf 3506497) (lf 9002776796880513089548) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 8560136003903971360780) (lf 1138821)) (node (lf 15101075617) (lf 1135026963804553306) (lf 15101075617) (lf 15101075617)) (node (lf 4899528773) (lf 8265042160611307880494) (lf 4899528773) (lf 4899528773)) (node (lf 7449731119) (lf 122608834625572) (lf 7449731119) (lf 7449731119))) (node (node (lf 13490004101) (lf 3391869) (lf 8707745989688981749780) (lf 13490004101)) (node (lf 96218744414351) (lf 9297996761853464100880) (lf 96218744414351) (lf 96218744414351)) (node (lf 16175079631) (lf 9298059833138968330294) (lf 16175079631) (lf 16175079631)) (node (lf 16577880247) (lf 115455096930360) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731940489) (lf 1135014318682636312) (lf 1062977062656868388) (lf 9731940489)) (node (lf 31339772698647) (lf 7084369463003828371480) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765570287405265141786) (lf 1008923970718318668) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2056431) (lf 630578717038575624) (lf 2056431) (lf 2056431))) (node (node (lf 84122774184073) (lf 864793393975787578) (lf 9003074055346641010738) (lf 84122774184073)) (node (lf 139101174472885) (lf 1135006070465789980) (lf 139101174472885) (lf 139101174472885)) (node (lf 15906676933) (lf 105012756152332) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 8707754990291166740488) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 9002920912068589207564) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 7895891089861657165840) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638012101) (lf 7084369478396991160372) (lf 15638012101) (lf 15638012101)) (node (lf 1657386792662171752) (lf 1004396186532397094) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476885643) (lf 107212047613968) (lf 1062940778772611108) (lf 11476885643)) (node (lf 63225878437907) (lf 981863889644388368) (lf 63225878437907) (lf 63225878437907)) (node (lf 63228026183699) (lf 9298122885732774887482) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389615723) (lf 1099000917242314812) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013707411) (lf 119859854393372) (lf 8707755006783841157158) (lf 12013707411)) (node (lf 35737953558553) (lf 7896071238244798824472) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 8855446081551400173658) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 7231790284410349322248) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627467) (lf 927847087293972544) (lf 1062960569982206008) (lf 12550627467)) (node (lf 1581121) (lf 1135012667535654940) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 1062926485121916940) (lf 15503777959) (lf 15503777959)) (node (lf 3522861) (lf 765688905285795852) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3162467) (lf 1062930883167944724) (lf 1105927)) (node (lf 129205167055019) (lf 6641611572038928285712) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206509461643) (lf 8265006135112823734324) (lf 129206509461643) (lf 129206509461643)) (node (lf 7986896979) (lf 882798991828877354) (lf 7986896979) (lf 7986896979))) (node (node (lf 9463480452) (lf 963877532305375248) (lf 1044932977064558628) (lf 9463480452)) (node (lf 31339638579237) (lf 9298167898639304491024) (lf 31339638579237) (lf 31339638579237)) (node (lf 1613973) (lf 1080969471202000960) (lf 1613973) (lf 1613973)) (node (lf 2072701) (lf 909835989198389318) (lf 2072701) (lf 2072701))) (node (node (lf 12147925139) (lf 95668450983982) (lf 8707709972986590625834) (lf 12147925139)) (node (lf 138001394393259) (lf 1134990677303197720) (lf 138001394393259) (lf 138001394393259)) (node (lf 942115) (lf 74773166489608) (lf 942115) (lf 942115)) (node (lf 3293443) (lf 7231871349203642138632) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 1008916278633300040) (lf 9002920938456868274236) (lf 221199)) (node (lf 1663171) (lf 1080977167783411740) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 1004406080929234964) (lf 15906726091) (lf 15906726091)) (node (lf 3473719) (lf 7453232280287582666764) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1122313) (lf 3506545) (lf 9002812830075578630164) (lf 1122313)) (node (lf 7315169293) (lf 8043591143241168617488) (lf 7315169293) (lf 7315169293)) (node (lf 61028197556295) (lf 8265105214304626065460) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389566517) (lf 945860937054306354) (lf 8389566517) (lf 8389566517))) (node (node (lf 11745222791) (lf 878304192119652376) (lf 1098981670956531748) (lf 11745222791)) (node (lf 64325524299813) (lf 7084333434206809341976) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108007568553853078) (lf 7896134315027861192776) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445872513900345131196) (lf 1062960569982378058) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14429642899) (lf 927848737702264884) (lf 7305793456577180106802) (lf 14429642899)) (node (lf 4094124061) (lf 864786790262095900) (lf 4094124061) (lf 4094124061)) (node (lf 8929278100447367282850) (lf 1044957718224109576) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522835) (lf 846751500763332616) (lf 3522835) (lf 3522835))) (node (node (lf 1318945) (lf 963883583041880142) (lf 8707809069770579001418) (lf 1318945)) (node (lf 98531217821735768226848834) (lf 8264961095818015064110) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584194637) (lf 1099000914557960212) (lf 7584194637) (lf 7584194637)) (node (lf 3195205) (lf 7305712370893166362636) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 7453367388276404027404) (lf 1138823)) (node (lf 319523) (lf 1080987063388209219) (lf 319523) (lf 319523)) (node (lf 4899528713) (lf 1008901980485681198) (lf 4899528713) (lf 4899528713)) (node (lf 16175194287) (lf 115461539381284) (lf 16175194287) (lf 16175194287))) (node (node (lf 13490135177) (lf 3506557) (lf 8707908119275567382548) (lf 13490135177)) (node (lf 1433745) (lf 8043645186436697161744) (lf 1433745) (lf 1433745)) (node (lf 15101141137) (lf 7379562422871689527354) (lf 15101141137) (lf 15101141137)) (node (lf 1112522164304265398) (lf 129755190755384) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1187977) (lf 107214597963804) (lf 765703199876530214) (lf 1187977)) (node (lf 100617327796375) (lf 8264961083723387158552) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569883) (lf 1080983764853276748) (lf 14698569883) (lf 14698569883)) (node (lf 2023615) (lf 6936606350433440595976) (lf 2023615) (lf 2023615))) (node (node (lf 87971199107220) (lf 963877535123947578) (lf 945859281344233528) (lf 87971199107220)) (node (lf 138551351550138) (lf 864793387331960860) (lf 138551351550138) (lf 138551351550138)) (node (lf 7047274567) (lf 882810539720867852) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 9003074032256896827400) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 8707908114877520871436) (lf 2483134469)) (node (lf 15503646887) (lf 9297843639466133225488) (lf 15503646887) (lf 15503646887)) (node (lf 1044945627757707400) (lf 8855256909476329340980) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507192107241) (lf 1004410480183771174) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1155085) (lf 878300893047848976) (lf 882798990016725028) (lf 1155085)) (node (lf 92487031319405306755432466) (lf 8043708236831480463376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12470512453668770955282) (lf 9298239979323086733370) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255332411) (lf 909834889686761540) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161240211) (lf 131954482479132) (lf 6936777505910978658346) (lf 14161240211)) (node (lf 4362543157) (lf 9298023787849274884120) (lf 4362543157) (lf 4362543157)) (node (lf 1827031) (lf 122606687084582) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 747672307484622856) (lf 17249050849) (lf 17249050849))) (node (node (lf 33537319477269) (lf 1008911880586788928) (lf 1099005860212703288) (lf 33537319477269)) (node (lf 11806492703664705601568) (lf 981894675969933340) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584161865) (lf 81370236092436) (lf 7584161865) (lf 7584161865)) (node (lf 3457327) (lf 882782497342259212) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 6567806583544469602324) (lf 4764917767)) (node (lf 1053944579064422562) (lf 783705505100316688) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1053955576127045770) (lf 7896107282434980642868) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577896691) (lf 1044928579018416170) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973575) (lf 1008913528579162128) (lf 107756703383588) (lf 1140973575)) (node (lf 33538661834773) (lf 819738698689249304) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761367) (lf 8265105220901695832128) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227619388) (lf 1044943972181205062) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12147925125) (lf 963877534318641198) (lf 9002956957358282653738) (lf 12147925125)) (node (lf 9224227824150620029098) (lf 8043744270026546003992) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 882780300131205128) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 7305676339897124077576) (lf 3178761) (lf 3178761))) (node (node (lf 1319067) (lf 1135017070347386952) (lf 7453376426261984362564) (lf 1319067)) (node (lf 11953832472922519257092) (lf 1080987063388209180) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16846250187) (lf 891794096455729172) (lf 16846250187) (lf 16846250187)) (node (lf 3473723) (lf 765688906225369100) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9739988966106397196292) (lf 3277173) (lf 1062930883168108564) (lf 9739988966106397196292)) (node (lf 1351139265865924620) (lf 7084369458605781860368) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 12322920488879339945998) (lf 9298167918430513791028) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980549861) (lf 1098983324385181746) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187857) (lf 89620398833688) (lf 1044942872669356068) (lf 1187857)) (node (lf 103915996995733) (lf 7895990173451506008088) (lf 103915996995733) (lf 103915996995733)) (node (lf 712777) (lf 9298122893429356281928) (lf 712777) (lf 712777)) (node (lf 1007735) (lf 1044957723190165586) (lf 1007735) (lf 1007735))) (node (node (lf 7896026202252887867526) (lf 1008913530995081268) (lf 9002893911361545863218) (lf 7896026202252887867526)) (node (lf 35738221977629) (lf 963865983540641820) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047258181) (lf 1099000913752653832) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 1062924286098341896) (lf 3293461) (lf 3293461))) (node (node (lf 6509830173) (lf 1080977171206242382) (lf 9003074085033454960744) (lf 6509830173)) (node (lf 118211393167559) (lf 8855274920576303972398) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135039063399416036) (lf 122606955348004) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342661) (lf 846753699786588172) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 1044912086343680012) (lf 286725)) (node (lf 6509830161) (lf 1008923977362178134) (lf 6509830161) (lf 6509830161)) (node (lf 118211393151111) (lf 8043645202929371578414) (lf 118211393151111) (lf 118211393151111)) (node (lf 138554573168868) (lf 105015977410596) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9740205143287027277828) (lf 3424633) (lf 7748479269057321205780) (lf 9740205143287027277828)) (node (lf 11142328850567594852390) (lf 8264961079325340647440) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13893197967) (lf 7600923349557583544374) (lf 13893197967) (lf 13893197967)) (node (lf 2023543) (lf 107758515421240) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971784712) (lf 981891931351760920) (lf 1062958370958917668) (lf 1224996691971784712)) (node (lf 134153036538034) (lf 7084360455804573614104) (lf 134153036538034) (lf 134153036538034)) (node (lf 794649) (lf 9298239987019668127816) (lf 794649) (lf 794649)) (node (lf 909407) (lf 1062977070374420584) (lf 909407) (lf 909407))) (node (node (lf 31337759285257) (lf 900827140072210486) (lf 7748542335944778924082) (lf 31337759285257)) (node (lf 4094074909) (lf 837768490630152220) (lf 4094074909) (lf 4094074909)) (node (lf 7852564549) (lf 76972189581324) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 8707709954294892953608) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3195219) (lf 7453376395475658784780) (lf 1335435)) (node (lf 1466531) (lf 6420151563962208682000) (lf 1466531) (lf 1466531)) (node (lf 7047028745) (lf 8265105211006091182126) (lf 7047028745) (lf 7047028745)) (node (lf 16040714415) (lf 127558314950692) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033517067) (lf 3441023) (lf 91263223513124) (lf 5033517067)) (node (lf 1974417) (lf 7896107262643771342864) (lf 1974417) (lf 1974417)) (node (lf 131955221397648) (lf 9298023806540972556346) (lf 131955221397648) (lf 131955221397648)) (node (lf 7852597305) (lf 882810542942093372) (lf 7852597305) (lf 7852597305))) (node (node (lf 3422740499) (lf 109964249595932) (lf 882796790993584166) (lf 3422740499)) (node (lf 1107989974220161190) (lf 837753098675372056) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980386011) (lf 8043744299713359953998) (lf 16980386011) (lf 16980386011)) (node (lf 1056893) (lf 8707493781512778776584) (lf 1056893) (lf 1056893))) (node (node (lf 1946378259) (lf 1135009371618508858) (lf 909834881834975288) (lf 1946378259)) (node (lf 516155) (lf 1080966172666970140) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 909804096918732812) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 6936642381429482881036) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 801722100888141844) (lf 9463472261)) (node (lf 1908873) (lf 900799095143366672) (lf 1908873) (lf 1908873)) (node (lf 99740291233317385855918146) (lf 8855274923874838855732) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1974509) (lf 1062972118746890278) (lf 1974509) (lf 1974509))) (node (node (lf 5167521805) (lf 878307490117713936) (lf 1098971775351734308) (lf 5167521805)) (node (lf 6863008549520194945170) (lf 8265105194513416765456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728709) (lf 8265042170506912530496) (lf 1728709) (lf 1728709)) (node (lf 16980598971) (lf 1044942878508122180) (lf 16980598971) (lf 16980598971))) (node (node (lf 29139004465157) (lf 819750800632234030) (lf 891806189405798442) (lf 29139004465157)) (node (lf 94902964506261946789871642) (lf 8855337958876459368472) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843361) (lf 1004384089891045384) (lf 1843361) (lf 1843361)) (node (lf 1157563658807279808) (lf 882780298319003656) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10478020867438799962124) (lf 1135014321366990912) (lf 8707746011679214305340) (lf 10478020867438799962124)) (node (lf 1597507) (lf 117653516156956) (lf 1597507) (lf 1597507)) (node (lf 1080992019110461640) (lf 1004396185324437524) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277107) (lf 1062926485121433612) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355786375) (lf 3309933) (lf 801722101290909716) (lf 13355786375)) (node (lf 2885984269) (lf 9297942718657935556624) (lf 2885984269) (lf 2885984269)) (node (lf 59928551710733) (lf 981883680853688372) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880243) (lf 1098971775352168490) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 83565232750616) (lf 129749620293668) (lf 5301723143)) (node (lf 33538930286629) (lf 963853888912588824) (lf 33538930286629) (lf 33538930286629)) (node (lf 7986667543) (lf 9298239982621621616704) (lf 7986667543) (lf 7986667543)) (node (lf 16980598973) (lf 1099000917913403462) (lf 16980598973) (lf 16980598973))) (node (node (lf 3691175943) (lf 1135002774548742190) (lf 891810587452309554) (lf 3691175943)) (node (lf 35738222026805) (lf 8855419023669752184856) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892547) (lf 909832137216704520) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 7231925392399170682888) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 119859854393420) (lf 8707809066472044118084) (lf 1269911)) (node (lf 13490495621) (lf 7084360467899201519662) (lf 13490495621) (lf 13490495621)) (node (lf 7584194667) (lf 1004418175557320724) (lf 7584194667) (lf 7584194667)) (node (lf 3408193) (lf 7748398199865981878284) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3260747) (lf 7305757406889440149516) (lf 155659)) (node (lf 15100813465) (lf 1008926176385433690) (lf 15100813465) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 7600959373956556062766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 122608700391460) (lf 7584211023) (lf 7584211023))) (node (node (lf 13490004103) (lf 3187075) (lf 7305793440084505690132) (lf 13490004103)) (node (lf 11745452175) (lf 8043618164838932889616) (lf 11745452175) (lf 11745452175)) (node (lf 15101190345) (lf 900819986133090358) (lf 15101190345) (lf 15101190345)) (node (lf 7986896951) (lf 111063492804664) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731956873) (lf 1008913529116033048) (lf 1044950569250865188) (lf 9731956873)) (node (lf 1499191) (lf 8264952076524132401176) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 1080977167783411788) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105583) (lf 1099008059235991647) (lf 2105583) (lf 2105583))) (node (node (lf 2214797321) (lf 1080971125167358006) (lf 9002956961756329164850) (lf 2214797321)) (node (lf 106115557187765) (lf 981883680853491740) (lf 106115557187765) (lf 106115557187765)) (node (lf 16443580645) (lf 860280996711710732) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 8560172030501967134728) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 9002902897670079692812) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 7084234350616960499728) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012103) (lf 9298167915131978907694) (lf 15638012103) (lf 15638012103)) (node (lf 70926084186217) (lf 134148203995172) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624254603) (lf 89619861889040) (lf 909818389160312868) (lf 13624254603)) (node (lf 32439284441139) (lf 9298059812248247402512) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 1008908577555447866) (lf 1728595) (lf 1728595)) (node (lf 860217) (lf 1044957721713770556) (lf 860217) (lf 860217))) (node (node (lf 82814444134824463330082835) (lf 113262784528412) (lf 7305757421183091310630) (lf 82814444134824463330082835)) (node (lf 35737953558581) (lf 7379562404179991855128) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 8855446079352376918102) (lf 1826911) (lf 1826911)) (node (lf 1056881) (lf 6567707497755597504520) (lf 1056881) (lf 1056881))) (node (node (lf 3959644179) (lf 105564055633984) (lf 1044943972181000248) (lf 3959644179)) (node (lf 1564859) (lf 927847081589604380) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 1044912086343999500) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 8707529812508821061644) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 891794094777729044) (lf 13221601413)) (node (lf 7181033515) (lf 1008885487810871312) (lf 7181033515) (lf 7181033515)) (node (lf 99740291233317385788735498) (lf 7600923348458071916596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255348851) (lf 122606955462698) (lf 8255348851) (lf 8255348851))) (node (node (lf 79174300680324) (lf 107212048007184) (lf 891810587452260388) (lf 79174300680324)) (node (lf 8929061901273685835922) (lf 8855419019271705673744) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14161584277) (lf 963875879145537600) (lf 14161584277) (lf 14161584277)) (node (lf 16846250171) (lf 1062957271447494724) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182836931263069331460) (lf 878307492130979886) (lf 1098971775351849002) (lf 10182836931263069331460)) (node (lf 103916399648923) (lf 981868287690899480) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 860280996443275272) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 1044909887320260616) (lf 3219847) (lf 3219847))) (node (node (lf 270351) (lf 963880277192015907) (lf 7748542341442337062972) (lf 270351)) (node (lf 680003) (lf 138546787221532) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 81370236256276) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 6936723446222775697420) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3441009) (lf 7748434233061047418900) (lf 13355901063)) (node (lf 7315218445) (lf 7379508356586416799760) (lf 7315218445) (lf 7315218445)) (node (lf 1495254455082893324) (lf 8043708256622689763380) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2007157) (lf 860290894866645042) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 878297595049787416) (lf 909830483788398628) (lf 13892722831)) (node (lf 64325255864357) (lf 1134990677302804504) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951430) (lf 1008916274136842312) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664527037) (lf 1044957722653294666) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12282175639) (lf 864790095440904244) (lf 1062947375842525234) (lf 12282175639)) (node (lf 4094124085) (lf 9298239960631389061144) (lf 4094124085) (lf 4094124085)) (node (lf 1925283) (lf 1004418174752014344) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 8560090965708674318344) (lf 3457297) (lf 3457297))) (node (node (lf 1564823) (lf 131954482479180) (lf 8560199086184591867974) (lf 1564823)) (node (lf 47834058006599) (lf 8855247898978539700270) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194661) (lf 1062930883168428052) (lf 7584194661) (lf 7584194661)) (node (lf 3522881) (lf 801717703244398604) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 8707709956493916209164) (lf 1204357)) (node (lf 1008911880453030032) (lf 1135026965952036954) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 57729259987013) (lf 8855337970971087274030) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194347) (lf 111063492804644) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268844169) (lf 3416479) (lf 9002893894868871446548) (lf 10268844169)) (node (lf 131403384971431) (lf 7379562399781945344016) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101190289) (lf 963870381587398710) (lf 15101190289) (lf 15101190289)) (node (lf 16577781975) (lf 122609640030264) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 95668450738204) (lf 1099005860212703268) (lf 10805715085)) (node (lf 30239992635415) (lf 7379517368183718068248) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844703002650) (lf 1080981565829988428) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056383) (lf 6272523563778688778248) (lf 2056383) (lf 2056383))) (node (node (lf 88520954912905) (lf 878307492936286266) (lf 882808885621522488) (lf 88520954912905)) (node (lf 105565801365684) (lf 864791188308672540) (lf 105565801365684) (lf 105565801365684)) (node (lf 16443547845) (lf 76972189745164) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 8560199052099731406856) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 8560235083095773691916) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 8043465042451602014224) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490495625) (lf 7379517383576880857140) (lf 13490495625) (lf 13490495625)) (node (lf 1657395039200723052) (lf 1004400584578973734) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624369291) (lf 783715955024183312) (lf 801734195516096548) (lf 13624369291)) (node (lf 92484965266054652776169490) (lf 1008885487811264528) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12470512453668972421186) (lf 8265123232001670463546) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615707) (lf 891820491177246788) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 123156241842204) (lf 8707773021182350671910) (lf 12013723795)) (node (lf 4362543159) (lf 8043645190834743672856) (lf 4362543159) (lf 4362543159)) (node (lf 778319) (lf 9298240000213807661152) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 7305577260705321746440) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698373275) (lf 927848738507571264) (lf 1062964968028782648) (lf 14698373275)) (node (lf 11806208975238779568160) (lf 109956263641116) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9076870068535266164902) (lf 1098983321835044876) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359023) (lf 801717702841630732) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 1098959680723779604) (lf 2617319431)) (node (lf 129204361715851) (lf 6862972500923845558288) (lf 129204361715851) (lf 129204361715851)) (node (lf 129207314768011) (lf 8855301945472603127860) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255332403) (lf 891817740988891178) (lf 8255332403) (lf 8255332403))) (node (node (lf 9664831620) (lf 981874338628845584) (lf 1062947375842476068) (lf 9664831620)) (node (lf 31339638579221) (lf 9298239956233342550032) (lf 31339638579221) (lf 31339638579221)) (node (lf 2007189) (lf 1135012667535753280) (lf 2007189) (lf 2007189)) (node (lf 68727329366077) (lf 945864786217418822) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 99516071190661) (lf 107214061273134) (lf 8707746001783609655338) (lf 99516071190661)) (node (lf 138001260109995) (lf 7896134288639582126104) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 122604673761288) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 6567806576947399835656) (lf 3318163) (lf 3318163))) (node (node (lf 188431) (lf 1008916280780783688) (lf 8707908141265799938108) (lf 188431)) (node (lf 1728707) (lf 1008923970718318620) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 882810540257738772) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 8560036924712169029644) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13745036271623) (lf 3539313) (lf 846758097833099284) (lf 13745036271623)) (node (lf 7315365901) (lf 8264952072126085890064) (lf 7315365901) (lf 7315365901)) (node (lf 43435743043599) (lf 8855401024664405458996) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936101522781798452) (lf 1044940128856637490) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892706439) (lf 864780748853870616) (lf 891820483057057828) (lf 13892706439)) (node (lf 64325524299797) (lf 7379481339386699038744) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798001593970114710) (lf 8043708267617806041160) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056891) (lf 1098989372571549770) (lf 1056891) (lf 1056891))) (node (node (lf 12282159239) (lf 963877534721294388) (lf 7453367409167124955186) (lf 12282159239)) (node (lf 8389107771) (lf 900815587817930780) (lf 8389107771) (lf 8389107771)) (node (lf 1876069) (lf 1062954524547579912) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 882780298319167496) (lf 3178773) (lf 3178773))) (node (node (lf 2214830105) (lf 981897981551394894) (lf 8707908148962381332554) (lf 2214830105)) (node (lf 98530627489893313900199942) (lf 9297978763947629002798) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389501029) (lf 105014500835364) (lf 8389501029) (lf 8389501029)) (node (lf 3227973) (lf 8560090967907697573900) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 7748515293456293724172) (lf 1204359)) (node (lf 352291) (lf 1080987068958376032) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 1080959575597350958) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943823) (lf 115455096930340) (lf 16040943823) (lf 16040943823))) (node (node (lf 7379382255801213173892) (lf 3539325) (lf 9003056024455457079316) (lf 7379382255801213173892)) (node (lf 1974447) (lf 8265006115321614434320) (lf 1974447) (lf 1974447)) (node (lf 16174882961) (lf 864793388137316410) (lf 16174882961) (lf 16174882961)) (node (lf 974953) (lf 129749620613176) (lf 974953) (lf 974953))) (node (node (lf 1319057) (lf 102265520603164) (lf 6936741474914936373286) (lf 1319057)) (node (lf 135801968418983) (lf 8855256894083166552088) (lf 135801968418983) (lf 135801968418983)) (node (lf 16846119115) (lf 1135026961187029068) (lf 16846119115) (lf 16846119115)) (node (lf 1958111) (lf 7231754255613330292744) (lf 1958111) (lf 1958111))) (node (node (lf 84122707067016) (lf 981891933633462330) (lf 1044938474622779448) (lf 84122707067016)) (node (lf 138551150198964) (lf 900822184887795740) (lf 138551150198964) (lf 138551150198964)) (node (lf 7047274535) (lf 882782499154460684) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 666609713080860684) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 9003056020057410568204) (lf 4630618117)) (node (lf 127005875364007) (lf 783705503086903312) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 7084387492795500675124) (lf 1663051) (lf 1663051)) (node (lf 16175194349) (lf 1004413778718703654) (lf 16175194349) (lf 16175194349))) (node (node (lf 15944059559947) (lf 819744752043212816) (lf 891806189405683748) (lf 15944059559947)) (node (lf 102816619602099) (lf 8265069165716397735952) (lf 102816619602099) (lf 102816619602099)) (node (lf 14698602707) (lf 900825483691229248) (lf 14698602707) (lf 14698602707)) (node (lf 8255266907) (lf 909834883244310596) (lf 8255266907) (lf 8255266907))) (node (node (lf 14161436819) (lf 138549404860444) (lf 8707664936990316838954) (lf 14161436819)) (node (lf 3825639449) (lf 900803493458673688) (lf 3825639449) (lf 3825639449)) (node (lf 1827023) (lf 134153237332063) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 765686706262540296) (lf 17249050817) (lf 17249050817))) (node (node (lf 33537050976269) (lf 1008913531800387648) (lf 1099008059235991608) (lf 33537050976269)) (node (lf 11806492703664705568800) (lf 1008916274136809500) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282160193960349040712) (lf 122605478903828) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506479) (lf 891789696731217932) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 765693304271880212) (lf 4765048839)) (node (lf 1053937981793255562) (lf 7600842263873569800208) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1053962173196812426) (lf 8265042163909842763828) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846332147) (lf 1044957720505810986) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 1080953530431176720) (lf 108856349229092) (lf 3154255887)) (node (lf 64325524299827) (lf 837753097467166744) (lf 64325524299827) (lf 64325524299827)) (node (lf 5839151175) (lf 9298122889031309770816) (lf 5839151175) (lf 5839151175)) (node (lf 14020102025499227553852) (lf 1044957722384859206) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 810731505810817156) (lf 981891932828155950) (lf 8707908131370195288106) (lf 810731505810817156)) (node (lf 9224227824150620029082) (lf 8265105198911463276568) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 1004410478170505224) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 8707628889501600137224) (lf 3211529) (lf 3211529))) (node (node (lf 1319063) (lf 113260637044812) (lf 8560181070686570725444) (lf 1319063)) (node (lf 97926681079912863791333380) (lf 1135030259721961500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846250155) (lf 1004411578487455764) (lf 16846250155) (lf 16846250155)) (node (lf 3506491) (lf 6936741460621285212172) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760533807327459983364) (lf 3309941) (lf 1098959680723943444) (lf 79791760533807327459983364)) (node (lf 1351139265865875468) (lf 7379517363785671557136) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 12322920488879339913230) (lf 9298239976024551850036) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104664461493) (lf 1099000916571226162) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10035172900632860393480) (lf 107212584878104) (lf 1062957271447273508) (lf 10035172900632860393480)) (node (lf 134702859460787) (lf 8264925054926368129048) (lf 134702859460787) (lf 134702859460787)) (node (lf 5839069209) (lf 8265123239698251857992) (lf 5839069209) (lf 5839069209)) (node (lf 1007727) (lf 1062964968028889170) (lf 1007727) (lf 1007727))) (node (node (lf 1253401) (lf 1080962877555081268) (lf 7453376416366379712562) (lf 1253401)) (node (lf 68723839311925) (lf 1008901980485435420) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258149) (lf 860268902083624972) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 1098953083654176776) (lf 3326229) (lf 3326229))) (node (node (lf 2214797329) (lf 1080977173353726030) (lf 2214797329) (lf 2214797329)) (node (lf 113812943986823) (lf 9297996778346138517550) (lf 113812943986823) (lf 113812943986823)) (node (lf 1135039063399416036) (lf 105015306240036) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162439) (lf 882782497342423052) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 1062926485121597452) (lf 90119)) (node (lf 6510092321) (lf 1080981571400237142) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489772093634) (lf 8265006131814288850990) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 122608163455012) (lf 1957999) (lf 1957999))) (node (node (lf 84122371432583) (lf 3449251) (lf 8560136008302017871892) (lf 84122371432583)) (node (lf 11142328850567594852366) (lf 9297978747454954586128) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040714439) (lf 8265006136212335362102) (lf 16040714439) (lf 16040714439)) (node (lf 974963) (lf 122608700391480) (lf 974963) (lf 974963))) (node (node (lf 1224996691971768328) (lf 1008889885857439768) (lf 1098987168514752548) (lf 1224996691971768328)) (node (lf 134152566751380) (lf 7379508360984463310872) (lf 134152566751380) (lf 134152566751380)) (node (lf 598041) (lf 963883575726948428) (lf 598041) (lf 598041)) (node (lf 115457138689183988937637950) (lf 1099005865245966440) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1677893641) (lf 107214598144054) (lf 8560199075189475590194) (lf 1677893641)) (node (lf 8389107765) (lf 864790088797028380) (lf 8389107765) (lf 8389107765)) (node (lf 7852564517) (lf 122604942032908) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 9002857859474782650376) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3227987) (lf 7748524300655548481548) (lf 1597579)) (node (lf 10773348927598900822020) (lf 6641512492847125954576) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512069) (lf 8855401021365870575662) (lf 13490512069) (lf 13490512069)) (node (lf 8855513644349823500462) (lf 129755190755364) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9597722763) (lf 3473791) (lf 846767993437601828) (lf 9597722763)) (node (lf 16174817425) (lf 8043681215233716191248) (lf 16174817425) (lf 16174817425)) (node (lf 131956429406352) (lf 8043681238323460374586) (lf 131956429406352) (lf 131956429406352)) (node (lf 958521) (lf 891817742196850748) (lf 958521) (lf 958521))) (node (node (lf 5570224147) (lf 10939367452) (lf 891803990382542886) (lf 5570224147)) (node (lf 1107989974220161174) (lf 8264979098121896673304) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2072795) (lf 8265105228598277226574) (lf 2072795) (lf 2072795)) (node (lf 8658067569) (lf 9002641686692668473352) (lf 8658067569) (lf 8658067569))) (node (node (lf 1946378251) (lf 900825489529700416) (lf 1044942872669356088) (lf 1946378251)) (node (lf 516151) (lf 1135009369000722460) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 945860934504169484) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 7231790286609372577804) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 81367618846740) (lf 10000343173)) (node (lf 15570616456) (lf 79169937702928) (lf 15570616456) (lf 15570616456)) (node (lf 99739700883462732043010058) (lf 9297996781644673400884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974505) (lf 1099000915765919782) (lf 1974505) (lf 1974505))) (node (node (lf 5167620109) (lf 900809545336029200) (lf 97860293378084) (lf 5167620109)) (node (lf 8929061901273753084066) (lf 8855401004873196158992) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2007251) (lf 8855337980866691924032) (lf 2007251) (lf 2007251)) (node (lf 16846315739) (lf 1044942872669577284) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182728842672787832836) (lf 878301994572759086) (lf 945849385739550762) (lf 10182728842672787832836)) (node (lf 94905178124558541550665754) (lf 9298059816646293913624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 105012487553032) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 891787497707962376) (lf 3162371) (lf 3162371))) (node (node (lf 10478020865789331144716) (lf 109956263641123) (lf 9002893916859104002108) (lf 10478020865789331144716)) (node (lf 565315) (lf 119852807847964) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 860285395295158292) (lf 1925227) (lf 1925227)) (node (lf 3309875) (lf 1098955282677268492) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 6936777493816350752788) (lf 11208351879)) (node (lf 7315218469) (lf 6715425569931664982032) (lf 7315218469) (lf 7315218469)) (node (lf 59928551661581) (lf 1008905279020564532) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315731) (lf 1099000916034355242) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 89620398440472) (lf 134148203675684) (lf 5301985295)) (node (lf 33538930286613) (lf 981868287690506264) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038389123694614) (lf 927851479636213832) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249050861) (lf 945866978798223434) (lf 17249050861) (lf 17249050861))) (node (node (lf 5838921751) (lf 1135014320159031342) (lf 909824986230226994) (lf 5838921751)) (node (lf 4362575931) (lf 9298140881439586730008) (lf 4362575931) (lf 4362575931)) (node (lf 1892515) (lf 909801897895477256) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 7305712368694143107080) (lf 3375377) (lf 3375377))) (node (node (lf 1269903) (lf 123156241842252) (lf 8707908145663846449220) (lf 1269903)) (node (lf 15369543813) (lf 7379508373079091216430) (lf 15369543813) (lf 15369543813)) (node (lf 68726792478797) (lf 1044940126843371540) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440961) (lf 8560054939110678544396) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 7453331359479384997900) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 1080983768276009050) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 7896107279136445759534) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 108864469516324) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268778629) (lf 3219847) (lf 7453367392674450538516) (lf 10268778629)) (node (lf 16040452267) (lf 8264979093723850162192) (lf 16040452267) (lf 16040452267)) (node (lf 16174932169) (lf 8265042165009354391606) (lf 16174932169) (lf 16174932169)) (node (lf 7986667575) (lf 111057050353720) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187983) (lf 1080971123154092056) (lf 1062964968028782628) (lf 1187983)) (node (lf 31339772796967) (lf 8855247886883911794712) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033349713947) (lf 1135020364117164108) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105535) (lf 1099008066416705644) (lf 2105535) (lf 2105535))) (node (node (lf 3825410057) (lf 1135007172595253302) (lf 8707908135768241799218) (lf 3825410057)) (node (lf 139101174472891) (lf 1008905279020367900) (lf 139101174472891) (lf 139101174472891)) (node (lf 15638241477) (lf 765688908842614796) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 8707745983091911983112) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3424599) (lf 7748542315054057996300) (lf 1089541)) (node (lf 10846928735012479320070) (lf 7379382255796850196496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512009) (lf 9298239972726016966702) (lf 13490512009) (lf 13490512009)) (node (lf 13577380161132323242088) (lf 134155384815652) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476787339) (lf 878285499884830736) (lf 945847186716147748) (lf 11476787339)) (node (lf 63225610018867) (lf 927820693310636048) (lf 63225610018867) (lf 63225610018867)) (node (lf 63228026216531) (lf 1080966172667117626) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528069060857757752) (lf 1062954528037240892) (lf 13872528069060857757752) (lf 13872528069060857757752))) (node (node (lf 10134659219) (lf 117660831105052) (lf 8707709970787567370278) (lf 10134659219)) (node (lf 31339772813337) (lf 864774696439644184) (lf 31339772813337) (lf 31339772813337)) (node (lf 794719) (lf 9298167937122211463254) (lf 794719) (lf 794719)) (node (lf 1056865) (lf 666607515399782408) (lf 1056865) (lf 1056865))) (node (node (lf 6107389979) (lf 105558217089088) (lf 1062958370958917688) (lf 6107389979)) (node (lf 1564855) (lf 1008911876090232860) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 1044957718492545036) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 9002677717688710758412) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 945837291111481364) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 1080943082922541072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314800843) (lf 7896071253637961613364) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 860290894329774122) (lf 7852679251) (lf 7852679251))) (node (node (lf 79174300680324) (lf 927831143100301328) (lf 909824986230177828) (lf 79174300680324)) (node (lf 1482805) (lf 9298140877041540218896) (lf 1482805) (lf 1482805)) (node (lf 16443400341) (lf 981890277923455040) (lf 16443400341) (lf 16443400341)) (node (lf 16846119099) (lf 1098986074036666436) (lf 16846119099) (lf 16846119099))) (node (node (lf 99516071190675) (lf 900815593925050414) (lf 7231970447087142141994) (lf 99516071190675)) (node (lf 138001394393267) (lf 1008889885857775640) (lf 138001394393267) (lf 138001394393267)) (node (lf 942183) (lf 860285394489851912) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 1062924286098178056) (lf 3260675) (lf 3260675))) (node (node (lf 516129) (lf 963880284506996808) (lf 8560199080687033729084) (lf 516129)) (node (lf 1614019) (lf 963883575726948380) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 122605479067668) (lf 16040960235) (lf 16040960235)) (node (lf 3408183) (lf 7231871351402665394188) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 8560090972305744085012) (lf 13356032135)) (node (lf 4093943821) (lf 810727102864588816) (lf 4093943821) (lf 4093943821)) (node (lf 1495254455082844172) (lf 8265069185507607035956) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 7852679221) (lf 882810542271004722) (lf 7852679221) (lf 7852679221))) (node (node (lf 11745222795) (lf 878301993096364056) (lf 1044938474622779428) (lf 11745222795)) (node (lf 64325255864341) (lf 6641611576436974796824) (lf 64325255864341) (lf 64325255864341)) (node (lf 999917328870719638) (lf 1080973869248512072) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549821) (lf 1062960569982206015) (lf 16980549821) (lf 16980549821))) (node (node (lf 14429659287) (lf 900827139937992756) (lf 1098976173398360114) (lf 14429659287)) (node (lf 33539064504349) (lf 810743593928343580) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990851) (lf 1044940126038065160) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 8707664918298619166728) (lf 3490065) (lf 3490065))) (node (node (lf 1826967) (lf 138549404860492) (lf 8707773038774536716358) (lf 1826967)) (node (lf 56630151012359) (lf 9297969756748374245422) (lf 56630151012359) (lf 56630151012359)) (node (lf 68727060930637) (lf 1062972117538930708) (lf 68727060930637) (lf 68727060930637)) (node (lf 3547567) (lf 6936777489418304241676) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 9002857861673805905932) (lf 1335429)) (node (lf 1335331) (lf 1080987063388209187) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 9298059828740921819182) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194343) (lf 111057050353700) (lf 16175194343) (lf 16175194343))) (node (node (lf 110511187435657) (lf 3441021) (lf 9002902902068126203924) (lf 110511187435657)) (node (lf 8781505959233624260750) (lf 864770298393133072) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174932113) (lf 1008906378532192310) (lf 16174932113) (lf 16174932113)) (node (lf 16577781943) (lf 127556167467064) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 98966985670684) (lf 1099008059235991588) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 819738700165857304) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696389844702937114) (lf 1135024762163740748) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2023663) (lf 6567671468958578475016) (lf 2023663) (lf 2023663))) (node (node (lf 720660063086346376) (lf 900822190994817082) (lf 891816085010481208) (lf 720660063086346376)) (node (lf 1135012671898730676) (lf 900819985864507420) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1099008067021611204) (lf 122604942196748) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3260709) (lf 8707773004689676255240) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630585349) (lf 3342681) (lf 8707809035685718540300) (lf 4630585349)) (node (lf 12282355879) (lf 8264825971336519286800) (lf 12282355879) (lf 12282355879)) (node (lf 128106595131529) (lf 7896026217641687826484) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657395039200723048) (lf 122606687027238) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624500363) (lf 878297594512916496) (lf 93462246801444) (lf 13624500363)) (node (lf 92487031319406406334308386) (lf 1080943082922934288) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12470404365078690807826) (lf 8855446063959214129210) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615675) (lf 891820484734795844) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 123158389325852) (lf 8707908129171172032550) (lf 14161207443)) (node (lf 3825655833) (lf 8265006119719660945432) (lf 3825655833) (lf 3825655833)) (node (lf 1843423) (lf 122605479125012) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 8707529810309797806088) (lf 8657838145) (lf 8657838145))) (node (node (lf 981886983751221386) (lf 981890282822516800) (lf 1098993765584617528) (lf 981886983751221386)) (node (lf 11806492703664705601592) (lf 927851479636181020) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 1098955282677751820) (lf 1908841) (lf 1908841)) (node (lf 3408175) (lf 76969572335628) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764803079) (lf 3260771) (lf 6936723450620822208532) (lf 4764803079)) (node (lf 129205167022219) (lf 7084333429808762830864) (lf 129205167022219) (lf 129205167022219)) (node (lf 1053962173398212802) (lf 9298023803242437673012) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7718199347) (lf 909820589593149482) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 981891930814890000) (lf 1098976173398310948) (lf 1171471)) (node (lf 64325255864371) (lf 783709901133414424) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443285653) (lf 8265069192104676802624) (lf 16443285653) (lf 16443285653)) (node (lf 14020102025499227619436) (lf 945864779774967878) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10268876933) (lf 927848737299611694) (lf 8707755008982864412714) (lf 10268876933)) (node (lf 138001260044443) (lf 8043708241229526974488) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 860290892048072712) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 765686707202113544) (lf 3326211) (lf 3326211))) (node (node (lf 778255) (lf 1080973872671359048) (lf 9003056046445689634876) (lf 778255)) (node (lf 1613893) (lf 1080981565829988380) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 1004410478975811604) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 8707610877302113878028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13745036271621) (lf 3424627) (lf 882786895388934164) (lf 13745036271621)) (node (lf 1351112876378849292) (lf 8855247882485865283600) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 12322920488879339946054) (lf 8855419039062914973748) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16980549875) (lf 1044957721042681906) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892968591) (lf 878307490654584856) (lf 909834881834975268) (lf 13892968591)) (node (lf 64324987297813) (lf 783709903146827800) (lf 64324987297813) (lf 64324987297813)) (node (lf 794711) (lf 8043744296414825070664) (lf 794711) (lf 794711)) (node (lf 1056879) (lf 1044950575089516626) (lf 1056879) (lf 1056879))) (node (node (lf 14429642887) (lf 981891933230809140) (lf 7748515314347014651954) (lf 14429642887)) (node (lf 68723570860061) (lf 95662612267036) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315726437) (lf 1062924286098661384) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 891787497708126216) (lf 3195157) (lf 3195157))) (node (node (lf 2214830097) (lf 1008919577168183374) (lf 9003074068540780544074) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 837765193303277614) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501005) (lf 122606686879780) (lf 8389501005) (lf 8389501005)) (node (lf 3260741) (lf 8707664920497642422284) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 8560172032700990390284) (lf 1335431)) (node (lf 417827) (lf 1135030262339436640) (lf 417827) (lf 417827)) (node (lf 7047028805) (lf 1135002771931103278) (lf 7047028805) (lf 7047028805)) (node (lf 16040943791) (lf 122609640030244) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 3359103) (lf 9003074038853966594068) (lf 1138699)) (node (lf 16174669969) (lf 9298023783451228373008) (lf 16174669969) (lf 16174669969)) (node (lf 16175079569) (lf 7600923351756606799930) (lf 16175079569) (lf 16175079569)) (node (lf 974905) (lf 129757338239032) (lf 974905) (lf 974905))) (node (node (lf 1204243) (lf 105564055535644) (lf 8707628905994274553894) (lf 1204243)) (node (lf 135801968418967) (lf 9297978751853001097240) (lf 135801968418967) (lf 135801968418967)) (node (lf 14698504347) (lf 1080987063388209228) (lf 14698504347) (lf 14698504347)) (node (lf 1958079) (lf 7305541231908302716936) (lf 1958079) (lf 1958079))) (node (node (lf 87971199107208) (lf 1008908582051905594) (lf 1062952873400696888) (lf 87971199107208)) (node (lf 138551351550132) (lf 102259682131996) (lf 138551351550132) (lf 138551351550132)) (node (lf 7986798663) (lf 891817738975625228) (lf 7986798663) (lf 7986798663)) (node (lf 3211559) (lf 6272559594774731063308) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 9003074034455920082956) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 810727101253779472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 7379535397975390371892) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974511) (lf 1004418176765280294) (lf 1974511) (lf 1974511))) (node (node (lf 42333143932939) (lf 878301992559493136) (lf 945849385739436068) (lf 42333143932939)) (node (lf 100617462112403) (lf 8855364976076177129488) (lf 100617462112403) (lf 100617462112403)) (node (lf 16309215443) (lf 7600959383852160712768) (lf 16309215443) (lf 16309215443)) (node (lf 8255135803) (lf 945863686705791044) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 138551552344092) (lf 9002812842170206535722) (lf 1220629)) (node (lf 4362543129) (lf 7600959361861928157208) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 860264503768612872) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 801715503818375176) (lf 17248952545) (lf 17248952545))) (node (node (lf 85835946946058649289785356) (lf 1080969474624847936) (lf 7305793462074738245692) (lf 85835946946058649289785356)) (node (lf 12953559201) (lf 1080973869248479260) (lf 12953559201) (lf 12953559201)) (node (lf 15638257865) (lf 1004393986301149204) (lf 15638257865) (lf 15638257865)) (node (lf 3522863) (lf 909804095509135372) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 6936741465019331723284) (lf 9597689991)) (node (lf 1053944578863022218) (lf 7895990169053459496976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634058124478159274122) (lf 8855337974269622157364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 1062954526829281322) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 1134986279256350736) (lf 111055640920100) (lf 5301739535)) (node (lf 29140480991253) (lf 864774695634042904) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986667603) (lf 8265123235300205346880) (lf 7986667603) (lf 7986667603)) (node (lf 14020088513050675347516) (lf 1062958376529264710) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1237015) (lf 1008901984982138926) (lf 9003074050948594499626) (lf 1237015)) (node (lf 9224227824150619963546) (lf 8855401009271242670104) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 891817738707189768) (lf 1876131) (lf 1876131)) (node (lf 3260681) (lf 9002776794681489833992) (lf 3260681) (lf 3260681))) (node (node (lf 1319055) (lf 113262784528460) (lf 8707755023276515573828) (lf 1319055)) (node (lf 11953940559313576148996) (lf 1135039055815114780) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772246187) (lf 1004413777510744084) (lf 15772246187) (lf 15772246187)) (node (lf 3522875) (lf 7231889365801174908940) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205138888510980100) (lf 3342709) (lf 7231970434992514236436) (lf 9740205138888510980100)) (node (lf 1433647) (lf 819734302119346192) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 7084387493895012302902) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980549813) (lf 105015977410616) (lf 16980549813) (lf 16980549813))) (node (node (lf 10035172900632860393480) (lf 927848735823216664) (lf 1098986069003108388) (lf 10035172900632860393480)) (node (lf 134702322573461) (lf 8855220865286147522584) (lf 134702322573461) (lf 134702322573461)) (node (lf 712729) (lf 8855419050058031251528) (lf 712729) (lf 712729)) (node (lf 1007711) (lf 1098993770618060882) (lf 1007711) (lf 1007711))) (node (node (lf 13745439023113) (lf 1135006073083625524) (lf 7748524321546269409330) (lf 13745439023113)) (node (lf 4362575901) (lf 1080959575597105180) (lf 4362575901) (lf 4362575901)) (node (lf 7852630117) (lf 666609717040283660) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 7231970428395444469768) (lf 3424537) (lf 3424537))) (node (node (lf 4362346521) (lf 1135020366734786638) (lf 4362346521) (lf 4362346521)) (node (lf 127008023060679) (lf 7379562416274619760686) (lf 127008023060679) (lf 127008023060679)) (node (lf 131957302051044) (lf 122607492284452) (lf 131957302051044) (lf 131957302051044)) (node (lf 3211591) (lf 891789696731381772) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p33861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a3a3c747001d0d161d28344868f0e941a34349874a0d2228ac5310a29139e29984e688f314d423c447f8a6a11fa23bc53508ed11f629a847c888f0f2c223444b8796112a222c3cb088912ee1e684baa5df088c9774617875a185a968c3ab25a14ace29d92b2a5af088c96b52d3875a4b4a97ec205253149ae39b926aa50f0f4c943528f8cd64a3a938c3d324e148f61e3923ca4ef0f4c93b525f8792497a933c3cf24cd48c61e79230852f0ec414b448b8a7a122a12cc22304b10976111825c84b7088c12d43e9879e0fa222fc3d308bd11661e9845888af0f4c22b4325875e0c92194c3af06510cae1d7832a86c30eb41b0435b875a0d6a1acc3ad06b108fe110823e84bf088c12f5207815e481a162c22505890b2611282c889870f54261440d87a2103227ac53b09e913ce29d84f289e314ec2784323875e0c8a193c3af064d0b3611282cc858f089416342cb844a0b2a130c22304c1103e1e8840e88170f44205440787a2101a204c3d10811116e1e9845a88bb0f4c22e44ed8a7613b2277c53b09dd0f0e1d583c28a4314e429052e987a24ba2962c223258948e629d9238a4cb08949325245875e49123ffc04d0ffd4bee2c686828eff221c3bf478d8f1a076297cc04107bd4bde09192daa5eb158c34147d1910e1f42979c7f910f94bc609092daa5df0a34057825ca5db08340cf52eb80c601bc21d52e980de16cc20740f381e603bc01643df878e0f7a973c1f906d206a40e152e583f621440e187898fde1e22971c09725c308240cb46178d8a0d6a0e0c0c124ea070230ac6170c2a15ca96fc3af02da0c8a442c88711094b76145825aa06711842339032a5b70f1c0208149254e0f7a96cc3d5079e136296bc3d30bbe15ca96ac04b245d0d761d6835c8f531f843d445b1859a00b412881b306bd16b62d885ad0e410ae610f82b8a5a71b141ae52d18e7a0f0a967c08110c21d864218760a59b08240cf52cb8756082c1c983c2a44b18dc3dad2250f694b2606e828886bf0eb41af52c7875a1b141af52c58bbe02dc12f52c38e4a19cc36d46238c46187c2b952c1891a14aa95fcaa101822ed295dd2bb09fe141c67480c515494aee95d84fb167a031451752bd8a0e33e295dcae5018228ca95cc18f030e3e8a95bc4230af60f7a581cb1316060cdc19f8c3296072c4c581833516094ad639386daa56705bc27852b1807a0f82957c1db03ca0662956c3ad0cba19841ad43e18b020f823fcc8430ff14aae0ed81e5033d1dee421877aa55316443768682a54f1fec3bec7e10ef91b462b085630da14a961d5874304260f0a951c60f0752037414352a18e4e1ad42f786dd0c6a4a7e449889510d54a7630785f10c694a6e39583b8a53314bc3998540a52f1f043ba529587a214f429d840ea0ef063c0c39076a527061c0a4521f8ca2048433a921f05751f0644687c0a52317c42f98d20834306842c3858323d5068687e857f21fd06760ce81dd03414a3e09e84c2862f0e9c18b528d806e0f7403e928b8eba1fca935c3a324d54a2601b83dca50f02b422c52858fc64a0e45087b4a50314bc2a081c124ff211c3c1c8950f0549f6105927b82de067a93cc637244a206206ac6c30d8215ca068c0d10026035293bc0ad08b549d60e98102a4e706ac28b5271815a1172937c58b0ba617fa936c52f040e49ac2a087eb109b213c426526b840e0ef2934c16d0416067a933c04f07d14996335813d0591498e1718121029549862be8226a4bf168402e83f8a4bb01fc92dc7950ebb223c3ae40cf8232033a92cc6c50e41495e3a487f0a4ab1914929c6f10c010f661e383d8a4a30114924524f878e0f82926c17d0291492e105819aa493044c06748639102218a921c6d50ce91e9e92187a6a48f082c1ca47518ea221ec33a52458d3205e419348099012490e44687f0a48320244468792a47f06540c981f0a47b161402083e0a477048c0a552398d3205e42785237879a193c09184baa46b1e5c3bcc8670ef148ce0ec883b112a1e32918c04d07d148be05580caa4470f4c2ef80b708b504c60ae8023025e0454065412f826204bc0f8521f8f82223443c479da4461e72407c0fb101e487a916c3cf084e12041f4855908b548ae29e8625091546ce11282ff23651e960b681968eb31d643d252298f4620164218804a44f1c1c31b889f244b228443447fd911a20223a4c7490ff9488e446885ca44322343d3521b82de07c2414c7511051217e2cd83f68e9b1d3442f47ff8b1e486a3e2c7510f891f0e3a687fe8f3f1e7c44787c2a43f00dc01a803100663e742698fbaa43b223c3cf521b879e10cc1f4480f805e03523aac755101d4866446879ca42f041c90ac84b0edb21c43b6460582e605dc01646018c0a1564300521382ea05c4016521182d605a4016520f81ba0412906c7d7114222421ddc3a30775482e06080fc96270cec19e83311625481e110829304b146ce09986610591469690391b308ce4692903c46508c646a2902c2210042159411f5203a40a481c90152099fde3ee41709016a40f481c87982d322e1481690282e905a20b9486b520785ae0bb48645203a406481690282dd05e6431a902d0e705b245ba901d0d922c20b848d0520180ce01ac0f851ff82da06721edc3c707b547f68fe91ff006200d47ce51ffa3fa3ca401d8f10a3fb00cc01c803f1e25) (ReplayFast.packedGroup 6 0x49d60fb876f0f0e49d2a12c0c32849509e06f942583ee508e9d29421a42a040aa0fc15102ae00b2a0ec4bd09e14c2e98581bea837177412f5419828607d40e1541783f64e92a0ac6b50db9504e9fb81c2a823011c04e540f903a212aa06c3230d260b2aa05c133058950260bc84f2a80f05bc27952ffa5fe1b6a980c7292601501697f8540a7eb092c95193f506911a3e3478316a80721142a0529da53a067c0ce815724214a76044808f24224a72a00c01d02b94ffe39381f70be24ff60609280a7f71dcc41053f9a6b207129fbc7870fb94fd63ec87b6a6b706a435b935b03894cf62f8933ca7e705bc93153f1897a48e29f7c1ad068d4fb63a687f2a76b0eb49da53eb86be039c12493b2a7d316bc20653e78fc206ac35a81d909c214529f2c78303894f8e0b6819aa7c34c144515313a62611ea9efc24906bd4f7641d8846a7b70eec9ecc1c527af1e1c3f553d581be040a9e9d37b07bd4f462f793aaa73706a49cd53cf8f6a18d298cd3190c694e6e1bb939aa79b20ec40d53cb90d218d29e4c80907bd4f1e06285f327554ec630780dd104220643b887bf10d24ec29e2c20527874bf49e0c60f01ba211442592830eda21bc9d8d2a32762040a9dfc72b07024e3a9dec81908f54eee3488720a77310fc9dbc61308f54ed6364835d0ccb199439053b38c260a1a9d8c26d0c694ebe3a68794a75b1b341af53ab81ba183c94053a983520da40e2534d87064d32989d31302054e9e06e8102a74b1ca42a053a387064daa9d0c24925454e7e06e81030eda212c97e539d83524e6e35b8348a733175412d521b8a76486a9cbc72b272b0eec9c9c6dd272321ec3f2538f840603149b0538d84960d229c5c81f10b14e2637e86dca70f01e408253858c1e4d7a9c1c0c126f14e061b19330a6bf1cd49af537f83a64d829bec22726f71e6c3fd537981ba092c0819377a5464dd69418766a6e71afc21f8516a6e3039c23e536f83ee030406e860f0e4e4db62f89280a6d707e495b53698d9e1482998c1fb01824bf4998884b03a61db4081536782da0c9a996c60d26594d9606e9360a6c7012c066536187764cdc081535fa67e4d7698f8634a68b17bc39381ab0d6a10fc36e93450a2d4d6e36e93598f1222729abc1af0d7e0d229aac1c52612040a9a9c16d06514d461248286a6034c042a0534fa66e0eea9a6c72b077503f698480fca697183423d53498b6610329a3c6b50a2d4d163f0889aa66307ec998533d8e4e4cf497e53438d6e228c307824b263721a494187d726360a1a31cd283050d18ce31c86f70c654d060fd8540a67f07e499d533d908e212c43d886f26714cee39a83baa6731b7437e8634a66f1dbc3f55335840e4ada999c73707754cc697e927f03894cbe0d581c4a56f1cdc95b532d81be11ea995c86f0c6d4ca60d481c4a64f02b40695325838a49fc2a053238be618d2990c6f507754c7e3f68874a63b031c2f9827ca637074c1a453198a824c5e4268872a62b49cc082531390321d9a988c61305114c3e08292730c6d4c360e2930b820e4c263b68784a60f20a43fb5305a53e1b72981c1eb033d4c0636e92ff90f6211a96ed2fd242a041295bd2b707754b261dc92b78fd621342a052b18ff21e2a94ec02d02a2066a90bc205018a485c2a0529b80be01840f852938ea61e2a93ad27503894a3690b92fca513076442c5281820618d4939c77110e949b62649238a4c70fec27952618d6a21c290fc0df0209482e09e866b059516c611285b08263012c09841c183ee0702455c21f243d22a60fd9280914f0f1c94648a580664a4a451c727253922861d1926c913f07dc905489588ce4ac2449c037256d223e11092dc911b0ea4964488787464a6a1f0c3c707c122061e3928890e314c4939485f8792217a427c21924c1210e0209262856b087c15a43bd87460ef2143c3a9050d093e10e824e889b0f2c226483f8406483a2a0c52f0a810fce1e483f287f30f241fc4319874e0c6211ac21b046908c610d82308467086c119422f843608ba144c3a9051111261e58448850b0ea414242278432089a15dc21f05750ade10f82b687730e8c1dc43b787460eda1dac3a307690f761e383dc8fdf01041ed44b9879a12e21fac3c907e90fde1e483f6896b0f3425a44b7879a12da289c5310a25145e298851688f714d423d47738fde1dca096c7ef02591fb63f787ec8fbf1fbc3ef47bf8fde1efa3d9c7ef0f651dc63f7877083b3213c0ec4787909e1e1a40bc84f102d207e427881e8fc3213c41f476f909e1dba007c7e1001d1e6e3f0879a8ecb1f843b247638fc21d8a3e4c7e10f911d4e42187529057210c415486f90e221ba40ec87110391eee43887ba8f5f21c43d74659910e19623e5c8870f9520be443882e90f72254449483b912a20ea40ac89510291f6644a87d88f5b22543d64855914221523abc8a10ead20e645088389033228440c47d791421f5a3e6c8a10f99219e433887a906b219c41a480b9102202a419c88f10651e4644687908e8f22343a34823911a208a383c8a70e0d21de455870690b7228c383485991521c1a42bc8a50e0d215644f87068cb321dc32c455590ae1552429c8550aa91e4642985548f1f216c2aa478b90b215520ecc78f03b11dce3c881d88eaf1e2c0ec412d8ee604b2007c757001d1d4e3a9800e8e9f1d3c007474b8e96)) (q (ReplayFast.packedGroup 6 0x392aa82c43d0e295406a6383af076216642cd823f00c6357a38ac715075a1c7c1d783b12a0215842f0823f00360962a81c2411abd54061d683b104ce096c1208d4ca9ff3bd4a78c2411a8d3bd6a6383ad07563bd4a788eb51c1e3b7c021842329fa3b4c23083dd0ff61e6c42782cf05b20e5475354fda98e53cc1338e54a9e353c47048e2729da53f470a54ed806e166c20e805708c20f743f887fb0e921d8ca7654fd8b360f2410f94f31bf2172ca7c878b0cae131c70d54fb8ac208faa7cc037083a53de3fc83dea62700dc20e87990ff222042338461262553c62cd841d00ae00d4a7a94f1075a0eac42782cf05b20e5475254f5a9ee1074a7a8880a9ef00d42cd841d00ae0ec41d587fb0fe61d8c3a6807f0b7a03ec31482a8a9eb00d42cd841d00ae0f2444987f10ff61fcc3a487630e9a217c040807f0b7a07f406f80c50e5a17cc3069280a627166c20e80570f261e643ca87490ec21d3442f808100fe16f40fe80df0c564c4aa79c3ad0762524e2ef80b704c13bd61d683b11d9e3b8c7158f0b0086108c02b82671cc653cc440846708c236d477a80ad292553ce3fd87630f360204427833d1d4153c63c987990e921d84a76c3f929c713fc04054d1806a0b8442754c38b360f24a6840bf817e163c2ca94c2a9a31d243c8885f0b9a172c238845b1de14ebe9d785bc817f02fca7194ed07d20124a6854eda9c602fca7654efa9d2344c2828b4aa9db10d46b786ad1aa1538e1218d889d2300441f44c958b9a112205fc0bf1b123254a718433098a531c74894ed0d5a3b62a76c4dd0d5a3bdaa71d4c7075a0ebc1d8926707d2004400a802f047e158c2d482cd29c63b646ec8e0f1ce2061c3a954e383c201cc0f681990836137459e818729c553ae3a38793044d53a627b84ff169d345e2b0845a992b01cc05f8d89298e07b40f083af0e360eac2798ccd192a067c5a581ff06660ebc38d8d89298e07b42798c9507563334398944b0a0a1f3468987e30a520ee468b8383178902fe6c480bf07d2539e21994e589a2530aa71c4c51bc153861fc854f0971537e25c94dd9052200aa6dced90d463b8aa6cc035109d535e0f681e1033d535692d80809d233a2426e8e90a9a713fc2828ac4a9a335bc26886a31af1533e29a80e703b1533651483351459532e12c8e48a993096c7245235830e02023a9c12105be48d205fd4c7075a0ebc1d8801100260054017804f0092013411f85610ac616a413082cd0ea602fc72a82651c1d02fe1d683b104c202fc6dc82651b8102fe1d683b104c202fc6a382651a9902fe1e483ad075e0b3402b84d1299202fc71086a31c55532673a86a31cf502fe10c82df024202fc42782270b0e3c1a05fc7930f321d1c3bd80bf02951d4e1d683b104c236ac6be8d9f1b2234fc6c18753083a0b7c02b845b109e11c43c9874910bd1d4e6d58d7d1b3e36446d18d3f1b0636341e4821f05be048402b80a5109e1d4c3cc54c7875e0ec4a62c5b300de08faa61d4c30d5a1a9c78354c39d2e1a8c75054c1807e0bac0c29234a97f158400d823ea97b174c93854bb813a006c06654b987620eac32294b782320aa29bec2cf26fa493aa5ac79b044d52ce9eb81c2a963104c1ef549b831e0202721c647094138e624092229c63166c1f94df580ca10326c4cdf5075a0eaca4d8d891c7238c41338e430de20e6aa57c6430c0152b61d683ab0dde0e6aa55c3af07620eac5f8cbf1066e2bcaa54c11b013936266fa948929323622a53c3ad075e19ae09e866b0599529621b94a380920fa2a4dcdf504e2098ca4d4c89866e3222a50c3b10756527e32382a8a93b1efc43b5489875a0ec4a44549b9c8638c4a4cc3ad07624e62a4bc3ad07560e52a4ac661058d524e2ef8260a92310841ef548f909e1e643fc841f07bd52365c38b8506d62e4aa45c3ad07560e5aa44c0ab04b148d60a49235109d521e20e859b290b015c1fc5483807e052491a8226a903010ca2a547f8b4e1032a3ec657025612e2a3dc1890291362672182731b1151e63768396a8ef05640cd54758c1e18d21d2c3a50d6e2152a39c7cd0fc551c639a936184064d82a37c207040a2a62332c6690cc951b635b86dca8d316549185405973651a461e867f28094ede07393b6a8d720a42aa5469870a2e6aa33c16f033150161c58ca4a74b501436b52ff8d6a1ca40fd93a507124bfaa32c0350b0e0bb4a31c08128c3496c113545f80aa00dc040928b07b5517699b83bca8b702fc0d381c4a8b306a435b8346a8af08149ea539d8716092c9ce54558b120f7a9adc37726b5514e909802d057e0c9aa28c60d0c69513e7bd818720f55136280850509ee13b45a0542983f650a2a25c33702c21a2c18c5291a52234d42fb8d1ea893131c2905447a88e46e435391faa88f1a8ca22c6ad23792d7695e8b4309f62d7295ec4ff257904ee280813aa88717c437044f582f213d2a20c6b5260104ee27b8505168104de09d813703e150fe27b8ae4a87b17cc5b6543b897a13b29cac72b0d6a4e52a1cc237052d4cce10387e326651a3e0b3868ea6af0d9c1259356a86f17141235435859e502c90154338fb21f92a18c5d504b950be10393328f57092c1b3827b0f561ebc94187e9050e1bdc1dd542da5061f8c1de542b8d7e4fd2a14c1a90d7e4fde1a493f703894f460fb872701864f429e5c8552795) (ReplayFast.packedGroup 6 0x350c02a88930fe21fec90c879b046a213c1988dca9e17010c031859d083e0f7c3f9874d29e216f275dc71500863aeca474ebf802a008c0674ebb875a0ebc1d883ab059e0bdc17882c5058e008c2b4866104c2398c7588267072e1bc4785471585560eb41d78715059e502ca4a82f71ba91c56a538ebf079a366c031859d04360eb41d783b10e2a0b14a0582c7023e008c6ea864b0ad200fc130884f1ca21e4c41187910976172c2e6850b1d9652f475d47159b361c54427803f1baa522417d8e968e2b366c1d883ab0f321e543bd874d2996356438a862929d91c56a538ebf00c616741d683af0b7a104438a8ecf05fe19846ea82cd007e007409180450222493404e54f18c520ec41d594ed82220aa2a71d4b91d95536e1d683b10baa49daa65c0732995534608c94c2a99716dca64c063298f08a412354c387620eac15454bf9b36099472854b1a96200dc0188d9aa963356401e8d3ea9173634a798da2a8f3166c2de531382460522902c18f28c93626113937b07b9018e6c4824300c53bde320926e9deb0cdc6404ee98242048c771cdfd294e386a76fc2ed044d3b6601b83df251601fa769c6410b893a263a48d758fe20f7a6afc159032d353e2b08602987f0eb41d783b1017f096ca5f825880c702fc03185e78bce15f42bd8e088bcf3b142c48e2080c702fc6c485e71a9e35d40318ec50086531c76c82270f321fe41208d6f082e0f7a031cd89017e35d42f38d4f187e3b4c1e38043044e1e643fc88930bce353c6ba8043044e1e543a694c7075e0ec4a808d5f00c608fc2ab85611d1218a42ff4e898b7a1a9420a8e889abf010c11387990ff2531c6af841507bd3b4e05f87149d6b155c2b085fe9d4f0c2c73a8304987f362405f94c729fe362405f8d75187e179c6a793d3017e3b3c2c8867f1b12531c05f8eb50b363a9c3ca874d0b7a18a43004ea7875e0ec411380351ab2180c03194fa9d2f39441318ea49ceb0eb41d78e7182660b3272cd4750f6a22326bacc3f0bce382471094c71c1e10542cd83c7075e0ec46ba8d4700c608fc70085570ac2396442e88610e921fe41ef8001007a360c77a8e151ce201046dc4e71875e0ec4031823f0ac6481411083ad008e054c01682cd1bfa087c0558df90b9a1e4432884d51c55396620a859b0b7a1a943148e2b0cfe17ea6bac59b00ae10541e388930fe21d241fc87fb0ec600dca714c3f987e38843568e00987f179c6a794c7187e536c6ba8043044e1e643fc94b09cab04840a44de780ae02026bacec50e2a3b3a61fc5e71a9e531c6ba8c3f007e179c6a794c7078e379c76c8e55044e1e643fc88929cab531ca814de79bce105420b8ed29bcf00fc74b4d4d807e0614a314c3f8bce353ca638e711cea01cc61f841729ea379c0f6871b09e610ec62d84dd099e3bda61fc0730cda35346a794c71db2108ca4c8e55298e30fc72c8ea6987f0eb41a1843b187d39d6a638ed31cea540a769c2411add39d67718e71a98e35d675a8ec51aea0ebc1d58035083a015c11387990ec202040be8b031d0535962b486829a9f0b3ca858d4f1bfa35947004e598dda522a6b2c2cf075a0eac16b82d11c5651e47024d4f859e39646a682d905a63a846a7948b1cfd353e3768e7e9a9b542c73d83ad07565264724826328f239b22f3cd4d0bce0b3ca858d651a9e38841708e749a9f0b3ca8594c71cb2383c7138dfd0ca2353a72cc2cf2a160b841768e689acb38241708e6e8bcf35342f38ec50e2b1a9474145e79a9a531c2f386511cb239c47078edf0e2a108ca7e94d11da61e6423087f911011c56a638edf2a0a1c546b285cb29e63952738ce591ce21a9474d4e719cb219447718d4f8482351c2cd821f078e53b470a94f31bf2172ca7c878a8bcf0f1c6a694c70bce3b647108f010086089c3cc87f907be0f8444a841708c236ac6b78ee9008a044c05680cc8bcf0f1ca638d4f1c1e39c476f82190086529c76a864f044e1e4c3cc87970ff2219c44983e10cea54042f387909a9f10546a793131c4e4f4e0218e96a627529c20a859b078e0eb41d783b11dc6386c3279313047e15842b182cd004604cc1308db91bf2010410e85cb25620f7a989c415078e0eb41d783b100a6006c00e8063059a351c2b4889304c21fc46fc821d29853b8e02184151d2f4f4c1134d4da98e0eb41d78d4d1d2e541ca6482cf1a9e532c00e8063059a19847678ee31af238ac78580372626089aa65d4c9059e353ca8483ad075e0ec411f8563059a04cc08f82cf299636e496d8e01030a53c2a65c04327a6213a6a7d4c71cde39c46fe8e790086353c42754c9875a0ec4a858dfd1cf2532c2b082672991353e98982411a9d532e1d683af076208fc00d82672995542e1d683af07620b1c1628563003a08faa4ac3ad075e3b3ca4a8e6eaa130eb41d78ecf1c123b2c73782710cc20b1c17e8ea4aa0f531ca7fd4ff1d6a10746ba54ffa98e105421195029d2f0eb41d78e211e0e3c0473a8661058e0bf41388eaa9a9b35347628e599c423c041208d6f298e3b6420b80431cb23ba423088810ff61e6c11382d31d2d49de05582609cb353cc1338e589deb15842cc927708e20fda6a6cef51a9a53fa6bac2411ab135366a682411ae93536a828d4d1acb09046b24d4da9e609041338d4c8e2b010c1e39501043e0eb43c7879b109e0b4c1338715258a))) (q (q (ReplayFast.packedGroup 6 0xd2c16542b58146172415a484384da3cf23e0c59b083a015c1fb45e785ea39d40de887d0ef648ea27ac6c50de50c2604280c3028d0ad62328448856320b4118c77d029108ae23383dc83771a6427a41838ab2155c240840b029b006c22d414b807600d478e40e1830604441188dd501c239240a5814d05b20b7c6e8414d82961624021814d1ba2089c09087990ef61fe40a483df02fa1044210811f1aad05360a585890086018c11387990ef61fe41ef830318660c3c0a68121029205f42f3414d9086018a0a5c589008607b438d83ab1b8e39b417882270f321dec3fc83df029a19fc0dd814b06ee0da426384f109f633720a5c14b1b8d06ee7368dc70376052e0a58123098e39ca0ddc1ed075a1c6c1d584c7280a39cc2788383024608ac659414d83da0eb438d83ab029a131c73984f1024606ec620822b89fa05220ddc37706d2315c29481b8829b053473440e186120ad472480e11c2a39b20dcc50118a503862c48043078e018c1d683a107620eac3e08df11d6234f409082270f261e643cd877b029606ec0dc8c33062a0ac461e8be3070608ac62380e10a521dcc621885118631cdc2a042b198660d0c1588e628f83018c1d683af0f823744a448dc1068630c4421c30f1b951f0632885890086018c0908843044e1e4c3e082b9061e39fa421c1210ca216240218843044d39267258d9890871e4c3cc87970f821dec43382bb10860ddc33a4dd5822252b41839496829b06240a6479f8b12010c11345e78822108408f8d50856b3a5c6e382f71cf508c60c1811100c639bc6cd8dd504620c3c7414231846239247524231807e0b7c09083471d9e018c11894891ca2179c11387930f82092c15a45e78b06179c76586ed295d0d1e2c38651044e0ae43e0879284630d1c3c982270a92151c15c879f04610d1e90c87c1068d3b4e2308db09d7707e49ed4ea18232034274bc2e105be37c2115c58900860f1c10d822b29d50ac6031821b075a0ec41d582b106d22f94116822b0f1e1d1c2e3809f04c1392e13182711b1a52646d84e4984c652247284e1584c652247244dfd8fda222a0c1c1111c12060c7004d5985761f243c74c7f8e620ef2619c3ad075e0eac5c1cc3118660da45c141839bfa018c1878d83030615242c085851c4e38ac6ac8c7f1c2a13546dc4e15824201040a48df9a52e0ae263fd4db1bf2018c18783ad075e0eac0be833f2956092c63f4183830636e426a86a71c5535661d683ab059e0b441ca8e048dab4a2c04041839bfa018c1878d830242010416a81831c3606240a487750f820ae432884c71c550d1e118854f0571060e16a80410242018c187865705721f1c3bd87f902920f7c0be81850822351c08fc1131af104460888d831ab2047c71582fd29723814a448df904d6389a08fc111023e360c6ac8e0903060eb41d783468307529c70d864f059e0f1c2b4855b249a37e40c18e271c963a5c33a8879104612ec28592711c2a173436a4e4b8306389ca538ee91b7215a42ad8e1b0c9e0b3c1e38e4b0cea3a5e36992769c9721e4025924d1bf21b542e693271c291b56031821b0f22167471086430bfd060e2b4924d1bf2060c77486d4830715a49268df903061b566dc82fb04d638120c1c569294e386c32782cf030621f433a86d30da9060e32781828dab0eb41d586d5073638126acc3ad075e3afc162454b885a17120c1c82b0ff212ec91e850b08c249c470a411f8222047c2c28e08823f0444a5383ad075e38247158661059a0b1c17f811f1c3636e4020857b0b0215242a5806304360eb41d78661059a0b1c00e82cf1c42360c7138e0129b637e4a3d8775104612e425d84db0a1652f470a80a50e8e015402e8d471c1e169c218840c82230aac08885890b0e160c6cd94951d9e3b2c17e94db1d2d0446a5383ad075e392c6ac8043022203446d38d7d02463a846da8661059a364c0c18015003a089c3cc877b0ff205241ef817d030a104404e8d3e9d433564725811101a235f4a538da700863b4a6bcc04529751c5600a80230199060e1d683af059e0bac16386611d4104467258111023235f2088c0631e0e03ec6ac80430e2a0bac11387990f2e1dec3b088671d76490c0c18063008603ec17582270f321d8475d8111075a0ebc6bc8661068f3afc1664183a94e0eb41d783ab022235a4091864f2476052433a8183066e0cfc1a3837718fd19363788602868f0aac1d683af07560cdc19f8c7f035207143c087d7068e51643268674a487018c02180fb05d6089c3cc87611d7636ac1228d3e9e0f04646c94ed385ee3c1a762c58b1da5356672587151d8a366c6ea8d5929413c1e113864f02461e4c3cc88230ef63aae25c84ff0291356607d82ab1d5600fc0318e83044e1e643b08ebb0222356275dc055030a01ea755c2cf05ee525273ac64f2485392e38a83ad075e39d4a05856905f6392c6cd8ea5249a098c7284e4b875e46cc7258db50d4e364a725c3af075a502c17d8e750ad246cc75d924d1e0e3aac3538e4a9d57098c1228eaaa91f0cd419f8af0a4ef156c2b486029e0f0914783524d875a0ec493b4ebb875e0eb4a0582cf1cea156c2b18043044e1e643fc8ebb07bd3c2e2f792809d7710440318229048e350e32385c4912701540404715875a0ebc38a80431126502c167948e91271c5475d8d7d00860f1c031859d1e16) (ReplayFast.packedGroup 6 0x3ab626984c51df62d6406481ef03c6066426e8edd1c4b14ec29e92589a9f38947828b59019207bc0f18ead0332131c2c88efb09ba1bac76e80651a9e4a52756c4d51c4b3c1429b85391e12490c764858524ee13242958efb0da61bc4712864f1eae3ab40218ecf05e61d463a887f6a4ef3c249218ec90b0a14ec29c8deb24ee4a5c1ea928f1cee048496d8f579eae104c76e5297a486136293bc2f71c49490e78284d3098a490c77d527182420b8c0a4525980ca10ac204524d88c6493a720c53d0a76032426e8edd25d2390410d8f5f1dda0f2c5ac874700a60154204809b1ae5490e5ac80c903de078c2c9819909ba528c2158edca47b10d4a51523b8a7614e429e845908ae008c2b484c2846308c43fd48a781f6229a22fc5390a7a02dc2ef845e9f0f19841654f578a7614f42088421081201946b94f2b8a6e14e42954b59819214dc29e8b591e0a3d5c7c38ec9098a3bec26e8edd084e128479584a29f0f3c1c2308eec9ec711f437b85409eb7038c072874696b3278477680c90a6e14f47ab8f5b087e13dc5ac4f5b8a6e14e45b184f701913d5e064853729d10e5e1a583969d3314ec29c8d56979f0d2c1ca423b847615ca432c41125b503263b28ec90a7a14ec0648b550a722d6c5a5843f1e0e3bb23b2ce9909a21a9c78440c99eb63b2429b85390a561b4c06486eb1eae3c22064cf5f1dda14dc29d85390a7a3c142e4858108c2344c6888d07019236bc3b285f910ca04643fc84a308220f623b2c1ef0a6e14f431487330942129c5e792e2819311842c085c9078e00f444a87fb0fea1d9443180c90bf13d7e29c853d250e488c4f08daf1cba09b47824f5b83de078c269819a9eaf1a9c74c40c9814618340644f4981ce4eca739c53b0a7214dc694853d1a4e344c9438e7281933a9439980c91d2f07ec74b85409e5b142441987f29e573cac77686451e0a119408c8dae9e5714e429e845708b23c1c2ac80131d9212741f44f078a7214f494389e11b5e119c7824ecf89aa0f7c2c28f08979f14f429c92871dda2f3c21f80bb027e14ec7678bc4979f02ec09f853b0a7a2f3c767c1ab11513ac639a860d04063aae73a83bc9d4b1ccc97e8e97a62e18da741c735076d39d699587e89ce710fc7764e69a7221b6a6f8c5370a76141495e4d979b5e1ab46cb4dd589fe31ca6abc3d5251d311e17b822693c314e429e85d308ad271e032840890fb030c0fb87270706210e9bf93da904f1b3c0da835e8f8f0e0c1bb8b208a8f151c1ef44fd80de4d221f8c39125a50fbe39c9258837b4fb42de402f89fa01240278f29188e0fc401782ef1e8100be024804f1e52048c32783e5002600440de8f4f005e20ac3aa84bb0972142c26d845d1e920ad426e84711be100be02481bd1e9e15fc0278f290246193c1f2802f002600441e6887d0cea1a8c7a687c71e920fbc25c8e6909ba169c7a343ef88ca1724051882d104e20a43be880b02920ad42838471138e1d3c3c5859907de37523e3c1230c9e116c22e850b0a4612ec416877d24760524282850719da17bc0618d01092e2aa20dec049009e3ca4091864f005e27847a181bd0eea208c25c8e6909ba3d1c2d386a31e9913f613987c7005e210c6238e7504de0bdc1f8864f07ca0f9c0248013002213f42c3887d0cea1b4c3018e731b823e1227ec64f0ef620ac91d81490972031c27e84f909b6137495f8ced0a52125430184091f251f1e0178843188e39d41f883e70092004c13982650b0e09bc17b864f1cfe1f1c43e86750da6355c30182bb1ce60d0412f4d579ec63dbc6ab8f549cff1dec4158eaa9cf701741194e7587e20f9c024804f04e632cc79b484387e2012402780130256048c4218f2c93c31bc41f38602908709bc1328f311b823caa1f8c049009e0fc4091884287e3012402783f110873ca41398f3704ca175479543f1988e15843278049005e0fc417188431cd220b43be8e7a908709cc623826f07ce012413288431f0a1a9c73f48438092175492a8f588bcf191430043f19d0639d42c382f70092179c4f088430b8e193c1f2802f079a20b43c784b91d2e166c1f882270ac21e4c3a380a31f2e3b147ca4e9787ca00442b084db081a01247c985d504ca3d6a741c02f1cea161c17b94b49cff3d5c6ab8f7a9ceb01242b0864f005e39a4416877d1e820bbca3d4e6987ca01240088e690971278610c821d1e9e175479e45e7908615a42b083e5009200bc00a8011095a15fc2f3826d1cea08647a48f3d1e7e3d0c232834b059a48e473489e09ceb15fc2e3864f079a39fc73a87909cff09b4017857f0bce15a402480150eea09cc79e8f3f1e860d2c16582cf1cf705240c48f409ceb00bc42185610c9e0f940248011079a208c25c84db081a39ec73a87469cf7028c1398f489ceb0fc41398f469087210c02485d30bbe39ce1398e6f84ca3d72421c0490bbe174c4214e6989b613747344e6d9cda0b841718f289cdb3cb417b8f3e9087210c7a74e69881a3d1a623c0491ea20f9c7348c471f3539a60248e4b84e63d42724c5a7081538561a592c49be310247a34dd588163d1a6e8c82b0f8d372e25c8dc780120fe26e0c34b04bd355e3788d56837b0bd40de923a9aaf17543014d3d8baa17fa66ec28b2861311e1328c470baa3d7a659c6450bfd311e13786030de23e1a620c5df08b930ce145825c97c7)) (q (ReplayFast.packedGroup 6 0x37c62d5840a9bbf01a40f84dc584720ca223fc0e70c2611fa6cbcd9705c20b7c84b4d97a0d60bdc8c14d8b9b16464417b906e9b170b8416f909c9aaf1994165490384420f442d980d49203240448185729a7707e410181ff144533e630e857291431cdc4504b418be21c9c31a49cd81be183423e4701816a147c22e46b98156097a354c1ab0ca51a1e0fd81c28ca707ec0e2454d83f24ea2287c6510571143620a92f8800f13440034473904612e204fc4dd28f9001e2db8007013d112e28a87010ead001e0038241098e112c09f81e303de06646ea83eb0b6e10ec20c85370a76061c6b684dd19f20fac38c944c889704fc0f181ef033237541f585b70876106429b853b168213dc5a1409f89aa18b202dc6610d050166175822680170d2c1ce4007800e3a4471d40079baa10646ef85b70af6002c003862d1bee086402c84c91c7d01661e484dd07be1fc43a488230a9a1e4432786571c8e365c71a4007801615ec0038dd5083234ec1e48ddf0a6e14ec296853d07be1fc43fd874910461df422580591c7e137425b89cd19e633e41fc8f5b00b6027c0a386a9035607ec22fc7572805112e29d85390246048471f8d571c69027e6f88007800e016635184c71c8d002e0218df6800f3a4471d857b1baa10646ef8e3f09ba001c41288290f861fdc1fc800107bd001e6ea8e3f09ba16dc22f8e3d000e362c04f8123097212dc32986b90a1e375422f8e3d1bbe10647488e3b0af616dc04f80390a1a1fc43a483f308e60fe402c805b08c60fac21d8d3b0a6e14f4005811b094d002e29b853b1a2614b424e8ead1561001e6ea84dd1d2238ec2bd85b708be38f420c8ddf000e11847228dc50fe20f7c0208686800f37541f585b71d2210ec08984dd1c7615ec22f8e3d083234ec1e48ddf0a6e14ec29683d90fe21d243fe83f907e61534005800700b6016423987910896194c35c850f1562344c756c20503b21aa442c4e33a8d612e222fc45f1c662784722876504da362a748c4d10d46391a2ccc53b0a7a1662745c11925a9353e29d853d1a9d39de2be82eb298200246a64e73a75e089a376c6ed0bf936be2178dae988f00fc6234e61808a02ac9244e41824651ea71bc03f029137be04d819e9bbf16742cd8dd58d5a372e29d853d1d164ba471b4dc78036034a6e2c74f0e92371a6d7c53b0a7a271a6cbc1ef0e320ca48d94d818ec6201a69bc05528c52c2e5858dd516192c2e27b850516151a1e04f86871b2d18b604f8d810c5a37bc343c5370a7a1914720464b8b2648c2316c62d1bd637ca316cdbd013e3604002862d0c9634dc316857d0a7214f402186870f321fe41ee8461250e377a325c64b0b92172c6ef845f1b8918b63168daf1bad192e32584c71bc9192e6de809f1b0200143258d3789a2375a325c64b0eca377a325c043079a15f410c8dcb08c20f743f887910c96195c6e48e611a6e099c6e24e61802a0b2c13382711b8a0d2c6e94e418232129a712c74924bd37ee102928c9b7f0b241b04d37823248ba431c12b0cae356204fc09f13c234dc431809f08be09b46fd4d379c52218e04f845f10c634da6b9c02302b918b631684151bb934de13982651cc1218e4f0809e8feb04cc0ae409f813e135434ecd7300091a1e167884e8c57175412f45f98236128a2cccdf725d2384a286c463083e0f7204fcddf0b3217e46eb803d000a15ec231841507ba1fc43a483eb1b9634dc29b853b0a5a14e429e86a30d3a1aa46f984c71bca137468883f91a0e344c04f8ce90a1e143402c805b08e62d2c21d8859012e07641028ab08bf3390400245999bba16646eb85f91bde164c213853b0a7a3a4420445f984e636f2259c74709661e422ccc0051bbe118c01e857b0b32493c79586d30bf237bc3758e248bf31fd443187f10ffa1fe46ee84630af614f429d92e91b7e086c1e58dcb0b920ad42fc878b0d7218aa316c53b0a7a1044211840900ca3512315c53d0a7637749748dbf1b9634dc296862b0c5a1fc490c868710b2207c23e80e501ce08ca72ec2052601166600285991bae39062688e258d4637ca2ccc005014614dc29c857b007a118c20f83dd0fe21ff422585c91bde37ac2cc8df29bd71a8c0024dcb8a7614f42ce859b1b7e4ba46ee4daf884a10646a28e251bb935ce35186ad1d4515469fd847a8a9b15442a68dca9a9f38ec9748eb896b314ec29e8e4725d23b92453c13305951d9629c853d250d1d3e3a48823097212dc2a7843f07e51666375852a819301742d083f6800b1d9476480c91e0e3bb42318daf000a13fc2828e728963044c068409f8a6e14ec04f44af90521d3a064c0050a6e14ec27f809f8a0a344a002c0051df613242588dea800b3d7c7768005014a397411180a31b5e027c0038d4f1d5a3b242c0846116b203242578deb02ae3d5c26e8edd07a2507c0328d73114e0332257c005027e3d7c77680a51cba028c6d78b59019207bc29d81e30a7a066426e80451dba01942048097245d00165ac81ef03c600146f584b11df612bc0cc44b19d5a3b240208ecf0ff61df429d853907aa4a3c2638e7724e23c22257c0c90a7614f426e8edd085e271a002cf5f1dda353c2e48ead1d92118476787f10ffa112c2c083cb0192132477d84b1095e13747208edd000a00dc3c88d730b32019494a4ecf9a9e3ab476485811ebe3bb42308f5707b1) (q (ReplayFast.packedGroup 6 0x7fc0fc8ae8997332e41b58383174532e665c836917b9561609e84d8ab071ad40d58514aa0f541c36e5581859215bc908557f83ca07ac05c9210aafb175c2418456a64b08140619324aaf7017411a43718bde51b21b7c36f06e22eca8ccd195233e11848cc557981be037461055778f761f4aabac389258555ce0ff81f5148555b683a916105be436207fc0ff0a815546ab68b2ca89b513419d833d14595136535833f144d299ea26833b066a299aa9bc16d2aa1533615e953706b929eea66833f066e29ea23ec72908f910162028070a57b1c5c95e8cf8984b141427f8c24aae3005c01280ccaadf0ff4038556d867a3122ab5c1dd065155a620a9478aacf2b7c19a8adaaacb23dc19a88ee93a7141428389d2aac72ebc650837719c55586ab1956116d1558e28284ff1a59558627b8b5eaabf16ac207555d88c6424aaadd05305c64352aacc6610591555e397873119c155561709070aaa703ac0384b1d963a0cd459c4c89867e3222aa8c06b0e39553e10381fb04022b7aaa6cdc528a5552eaa5841f084a3dfaaa5d1c308423e0aaa4cec90275512ea258c54aa1b16ac20353d78aae4f5a5a1c33f16852d76a868b4e827704ec5ae436586ca0dec1be8ba6aa8f2cdc0fa8baeaa8b0cfc19d8b0693ab2754aa284f7139d551628089d4981f140427b8c0e93ab281427d89d4aa87162c2d153d78ab2189a61bc689186d4d0e2c09342a6b307e41bd935927ae06faa9ecb6f07062fba38fc37b06fa2e0238ec71f0e261c74386953c815317bc8fb40a78152029c0f855418bb20972a9fc0b303e154f62d6823eaa77026ca945539857a0fc4a9bc1e5064d371e0088dc6aa6b088c11289b727f6264a997c0c7265d54ce00d840aa5871ad40d592c297c30cdc5f055318bb2096aa7fc0c729fd260e2f885f318d523de47b8337130554be33f86f2aa5b22fc19b88aeaa57007c205552982b206729acc1f906f60ee284bc5630ad2189a42dc535212e1afc42d52c383864d64961528f86b64a3c1ae5525aa4a0caa444c72d0ce617bc44486aeaa4f087c431552583ca0d82a91c04b02b9548611082250649216e41d885aa8273c241bb81a92825168e2d185c4aa3f173c2ff52bd87f6545267cc62119f10b0e161835ca3a3474495e91c4aa3b08dc1608324aa370f541e884ecaa330b041935517a206105c87d44bf897e4acaa8ac4bf09d9544e07c81f0aa2307ec521550f815e0972a86c50719d950a612580c72851542e84b93cda79a4642a84c6b503561b6ca83d35903855416063935aa983031c1c294c0a9fb031c0a194fcaa070d2c12d5501818a03045bb54ff870a1c9433994fd8bee071c9ac86e0a9f719cc37054f9857a4912972c1790655413697285409b17362c82694f1222953d602b94871ea3360403f41cb83963d42a78c2e305ee434aa76c38f07260b2aa75c5050a0e3402a67c0c7299d53a60f2832aa9b70584722474b8eba1d2aa67c1fb26530dcc99452c98e6e4b22441c87b110541366c590509b2f365c82643198fa20c62a65c423083a43d2a60c143038d5186a30807aa97b010c92754bb825e05eaa5cc3e30d02165a800d1a5200e3ff423090009f2b3e647ca84651e4552d623083e0a95b217490c8e7aa957010c01d9020a94b05e41945497803a0272a4ad03b2042105481552159f32479c20b91f081ff485407f4e7b8b4239ea8fad1f52076118c8f353db82724f6a443c1f90706221aa3dc83b0fc951ce0d593f9282951ae7368f9308263e3a736c4210836477a0e5ce6d1e720b7c7b841c986960c1a0e3c1c703960722a31cb3d067e32f2a2cc34b0735513653d833114d528a6a268a27066228a2a26c337067a299a61dd44d18760cdc587544d867a0cc458e544b867a2ce25f1c2fd17c5510e1719042a09b441c82682e32199503e024809ca81306cc1ce510ba1fa3f14231910aa80b17c466a54038be217cc67853fb836a0d829f6c50514713d467368f50a73f1cc40ff939ea7b70d3416553b98a022d129d7c68b02c24a229c8d0db27223d02851c2e321454ea69d48f4508263d1a9d4c41b084243d295bc013256d4e7ea25947307714e4620b90dca6ff1fc43a483f8a6fb00cc7a2537382660b22444d2e311114d9620e842323bd04de09b84c2a69b08dc1945349846e4d4a9a1c037268510c621880651c914d0e03f8881a5162202995c84b25c721bc31752d588c647d2807d00f08c2402a965d2cb21ee11947dd52cb88ce11847df52bd88c6405295bc01b013947de8f591f708c640fa94bc13505914a56032840a837b06f41ee528f8166097214ac29504b5218e1e68862a49b0104926434785c20d1a3a9c03f0ea539663078e589a9b0bac6a6528d8e4e510a93bc375268549c6101936491570b8c4554e358b4638d292cc205273d016601f80588ddb16443765249807a4932286c57b0a190fbe1d683eea4870ea4a67519181ce4ee284bc1af26e53d7e10193a69eb70e2c9984f57840a4ada776c5891dd937160ba8dc49e570dfc99f414b8086052a784c37728b13c1e0fc934c9e0b083493d4895878e225277dc73d25953bb602183dc9dcb1614a484edd8a321172767c04326f93b2634c94089d5b168c2d287209d23163ca524e458d160c5a23ec541281e11f271fc2eb05de3d4271ec5650aba171271dc06d081138d62e7858b0ae5) (ReplayFast.packedGroup 6 0x4906920844c888f14d42988446ac2713246d45611a60e0f7ab07c3df260e583632785310a6612d21f0c5310a66193c1f093070969582e299852f030e1424b0288231061111629a85310b921112718c5350a6638c2b04c8350a11111e0518446ac0f01041ed93072c0b14c42998123096d580e02b83f48573195c15c4087810e4b32aeec03100fd545e07395dca593081c9644c41816e3102a65c06f2c054806900823e9b2f365ca659516ac0716cc2054d979e9a3d1420a8f469b17362c20c8d96a8370d4ca0d56018cca0b1a333cf6708263d92331c6670cc61c82affc59307d157f60fa81f71461483639286b72736483436d55fb8cba196c39055f983ee0e2c06081c4abef1b141b055f5840657ce1c083baa7fb07dc9fe531181ce4c42af8c58b0b8957be37e86d8a8bb080ca2e55ed8406037c39a860d261d5176a2e8104abd7114424554439f3a0b8c7da4085a88642d2041c0850002020aaf4c5af0e41577e07395deabcf088414b55e5a58a0a5a034c0690811578e3079592abc3080c1dd47b58c1e0a243da9592abbf183c31a87b50511564e3969592abbb184c9db95cf0511527629a83a90c26527414455dba8ba040a441c8830db150de11085670abe50daa95c5672a55576630695b0a69f4d3c08355d78c1a4d72aeac66105995606112816902da5602ae9c1f707160304a3955d18bb6115aae7c81f0f79001e0038004a6bb1cd49ae83b69d2f1ccc74b55a7887e183439385ef0d6a18bc43987e1103e145cad2c1d308f5558e091812122ed32e665c9562aae71ccc3948ce4a92300cca48463d8c7a569aaabc5892b494d5e2f1935697b31b145ec554383fa55caa8ec72d2aad18ee31d9542aa2b1a4ca8e54db866e536a9b8c6912a2917663099370852b176414a4ee5806e3b9225fc691097d529634c94a489670f3425953e78a624f9a2a8c5350aa1356610f8d589cff048c73f55cda00a3ffc20a8ffcab9719fc1854df1890e37c2ae4c6f10dd60c2aae3c273216d571668f850516a1570622b80b8a2a756748a94fdf9fbe09cc13690ba9fbf3f7c1338fbaab3b5704ace55c38bae115a8aed11322ba40eaae0c27504d609c47d9559dab3a3ee41338fdcab3b09ccace55bf80ca37c2adec3fb1d914546877901304ca4542712ce250fe136262c480431b1156ee8768fb8ab6f56dcad953198e664c62ad6d5ad262d56e615e8616a6571ccc9958540a293099c8a455b7a16e09b47db55b58afa107402b925cab67439480382652295567613682752171563eac7826d04e63cf2313c5ab090e189a656d59d195956c6ad6933aab5f3c7c20a8f22ab5b4c7caca4c95814a325278ac2631e2943b6874846321d956ae107839325a156a61348f3cab4f164ca8f529380ba4a4a855c05500ae42aaad2c5810af6444aad1c57d0b0616248f355a1a252099c88d46758c9e19d2ac7cf1504ce3c4a58cc33516314576132915c9cdf3c947378f4eab0f015492e556780aa160c92ec03524ba089aaa3d0fd22aa098c8e2552fa422067a7e8c05700aa3f42899c05700aa44caa14c03f1e654fde2c18226a6af16040d04cad995a2eba8a1d14304ce436a33ec67d0b2d39d6ac39546996f0cfc5a74cb58e6a39d499f4cad86e632822a6c54d012a54a2642c33719092f661c8835e973b46e413990e28a9b2e7465b839106c60a6c150854d0a4e551c1c8836317b214145978af3166a2c84a148ade97b3337c6508baf19a2301c0d586bf018e092c9fb454d85360a84293958f0fd61e1c3f19587266a1f5c5ec854d018e32b22a6c54d038a06ac65a4cad9a3232b49ab8c1a996f32dca9747db8fb61eec7a45547aa9e551aa8cd01304e643ba8a9d01522a609948784b9d89362e7264ec373193932a61bf8367174930c619f956681a7005c01280d2973b0a6c1508cb70e261c34294867f0de60d8c1c885272772561cac795190fd61f8c42687870fae2e746188ced018e32a2a8cd58f0fc61f5ca8c559f84963d22a97c7130e1a54baac9c5bb0c6d32a65de854d1951563eac3873107752c6e19a833f1635546628085072a3155960ff81f915c11a1e0d586869343262c4fc89e913422834345885aa62f1cd41de4cdb99b613fc59b4b17866a0cfc58b48f7aaca0cfc47b4d5fa62e18ca142c24b050932de08d811d054a0a6c2e785ff0b1632dc6af8246996f0a6c15285cf0bfe4f5c2488495196e0a849dc558b882e40a2a9cc221048d54de1878344a77354dc9dc8b36aa6f14142838cc4a77314045964cb78232046c08e958b054a0a6c15085cf0bfe162c1238cb71abf54dc6af4cb78b9e17fc9eb84910bc6181c38b95870e62563ca9c825b196e564c3f4886f0a0a18d49dc55938e620ef41dd833f06fe564a65bc731196e18d443a87ed077a0eec19f837f15d132de68f8bdb16d230ac65b80c7067e092c7ed558f8b9e17fc9eb84912b1e561c2e785e30c0e17fc9eb84910e620ef43f4886f0c6a53aea758505277153aea758b68ab3b0dfc1b38ba2ab371cd43185599830e41d2acbd31f2675546657e8b6326ae2c9a5eccba317b24d5c5be423baa4205e4a5295190475563e19f83352b1d565639a8634973b2eec5ce935716e9564e570850115d156462828b3cab1f2c542808b1aab1b2ef42828ae0ab170a9414d85cf0bfe12549eb558987a20f3c21d5587aa9e))))) (q (q (q (ReplayFast.packedGroup 6 0x17c4ad9532385324c8a78acf1b1e2a3c4a80dc3cf07a20f4c812901b0932104c4d4566b81864f72b34c2bd06094c8e14e89b12c1226d44e0860d118a1cb4b34966b10e64c8ab35c0df0ede040c0618920acd307dc490563f87a20f54b1ac16f09dd58ce439876f0201589e1bb946cac131894b04561da6d226e296ec20525b958261e883d301ee122aadfc24b2b47515c9ba8f48a45703dc9155557853a0972965c5ef263107260e4830aa2174b2c885553f82de066a87fd0ff23560bac84a42dd85ba0bcc16c42ddaa7e415416e9044aa7f0b6c17a90d6a9371b9c3718720960f2c1c283850116192c1e62e8505160d521e2499294a7db16bc34c8df4a7a707ec8264ef188ce118c77850f783f64c027dfd3d31f7e00f487b53d38076010c80d444988e21122972c6192b7d17462e785d10e4135962ac8d64827b04f491c522d85d63db28c5d5a32aae43f42bb90faa31305cc27844f58e7a13d28c3c25d04b246162ee835ca303334427b8ccca0e74fb456841bd8af616740de4f71a1c61a8c8734f6d8b124f4a7b5c6eb2c4d3da6905924486df06ac1b74f678be64c627b1c0df1ec53d5634c92e49e7f46f4a9f90089dbb063c6f34e3380aa526a2efc5b3248a08fa2cdc4811c75155600d80132951128e25182a50941154e24094ca8a3b02dc2ef825c8a17582440144bb8162121422c43098ac6156c2e241838a3a5742050c467014209cc86540a189a602841399044828f060c24083e90022004c68b840a814311940508013028e0c2425d83e90b1e46040c19186897710cc21391808613051c18484270d463b72184c4650142004c0a383e92cd2060c13990cc828f09cc184857f098a0f24050846521a2433c091864f09ba051c05b84b91e7e42d44148e91043a172c2aa859b21a50c26268827321ad028626283090ac211940509185097645fc2138e33245912ee25d80a1030e13448c6805708364344a329168814312ec18485590ac21194050850b07d200440a38edd081612042689188828f061c09183cd0072015c20d81468a17061c09183cd007210442138edd00ae051e26e850b0aa6153c1fc88070efa1d8c0078147017a01f276ec4d12305028625d8123061200e4232864f04e63b74050450b830e048c01c805709ba12e48c5882c8143433c86685df216a0874050850a9dbb15642b0842707d2433c719c0110b8f1204205450b879a015c26e800f105a12e225dc3090ab2131426885c708ca48f47b58f691ee20f34091802f0bbe15fc32783e9245a3d542198f67043a3db426e859b1c650c2618484651db90f8e02b841b09ba5872184c12307c61194268963508220c2491e8433084e3dc47b48f6d1ece193c22d859b09ba11c483984b8861358d4268812308ca0c24b35864f0246137425d84b929ba521a184d635084e13442088123007211948be918308ba061c2859633105a1df43b18308ac6b13441f183e9005e58d42328273219e58fc86656358246119402b82732c6a433ab35c057231258d622e845b09ba106c28584712c3b587425b43e388ca0f8c76ec2731dba43421f1c3e30b1e165409f8465095a09cc867845d08b6060c28584712c6959a613990ceac6b434c86690d12c6a10642cd84dd20e741cc4124edd9dba433a8c5c77d0ec6051c061807c897710442198427230e460476e845b08ba015c8c584710a16048c26e961d097541ce3e183f2a0cf0b8417982f720cd0b6616c82df05e245c216cd08b05b241ca6f7c20d02da37ba9a7c20306fe03049a7566783ee030c9d552258c1e489495154fb871253eaa46c3332b594f760d4837703890dbe0fd929927ba14521b2d48d06ca0dbc5cd566580964c9a9ddc53b2775598e33282cc9e171c9c7855661818e3aea195c1790d3208dc195559588c60f6a0e6c34d0599041e2f99594820304040e68106acbf0e9c0b08772acbb07840f68198acb707941ae56598e5606ac75d547181be51c2b2bc43f2cab15049ee8516aca71eb43db56518be2574a161c6c905850dc63938370ac9f031c2fb827cac9b357c97e553f84da45329c1c259015e54fa4d6c1f7270523f64d889ad005923ee47e88fb0059592e12094a4ac930cec19f8b08857304ac15c56478ba61172a5dd4bb03e1180e2b6855f0c0559167e282631fd1590e2b3855f0b89579e2f88d1aa9c709d47db54bf8ad615742fd54898aae10328aac5610ab217127efc2232bcd0be619d837d0ce60be2765c2bf0645394604d819c9c133f7c8aa90fd04ca40826cdce091d96366ca448e5104ce538a765ce09017609cca5f94991d9510c62408430ac8316742de563f8902116ab1ec1ff040628dab1dc21d01421d1a949c21b252510a629d853d085258aab1cc4dd290d4bce92492f30ce958de2c586430bf957be39585f12bde4d72b1ad04521ae48dc86856338c9e12eab18c04300824112b17c6d90dfa18c2b16c38f25a558ae2d38406ac5302c422d489d913a1b629fcd3f90db5589e2c885faac4b06d4367835cac47082c1e1489d913a1fb41dd4455897a4dc4a1d84ef0e221a540f286050ae6115429053a1a5064e829c9d393077158860f38520a6d306d49b446c78d8e1b2c2b9561f897a3462b0ed4dd07e9583e2c2960eac3712f46845619807a111c40483dc814b14d429880a50b9a1132b0bc2a501a1585677e84c91bd9) (ReplayFast.packedGroup 6 0x1f441d381eb07a61c5c24581e50e22148429482f911d224cc496893f0a0e14c435a8725124a215c24c860d12750be6a8d870b07a20f5427781dd0d0a06ecb1f88f702be02a418b87cd0fc61f540f283d30e2214840f5871705f20f441e9848b00560084013801911f627944ef81f503560e64921895485f3546c38583d107aa13bc0ee8685037658fc47b815f01520c5c3e687e30fa61eec3e787d90faa207c3f087d1074e07ac1e9871709160794388852105f2241448982a711fd0be61e883d309160f54290850703ea0e6417c844b0e4a3c242e689f527d626722e6c53123221ad44e588570932183c4fe444b9402464450a439998fe419a17cc96712ae2574153c43f24c102a61e883d52c7e06ec47785070a0a26144c58499093614a44c688bf1236261c4c8887d27a2419c4a34095879e0f5422582cf012a58fc3cb89a90ade15741e783d50d06136204ac44b059e15bc2ae80950b9a4b6204ac44b079e0f4c26a8095125e13dc27d8937124a14a424c8929127e52fc49d86730151025622584d50042159417c83b320ce025411f856f059e00ac16483cf07a20f4c1ea82a70d4e44848b18fed22ce45948b490c700ba168420989c509ba4dfa153c56f059e00ac164916f12860cc44c44095859e0064015815d027e0d8c2b783d307aa49a41cc82cb29da0a9c504936914064b0c0fb809511a50ee6873914d04ca40221ccc24125bd0be6167813f06c60dc419d873103f20ee43f387eb0f961e1c17c81c312de13dc3268399142925be1e983d525ce070c4cd9369140519361b185290a4e24dc50681c383f206ac0e1439987a60f549b48398854f15bc167855d054e17363778682854f15bc167802b05960d2c1a082c9075e4f6c01383cf00320f5426c815d2b020a9c2e684dd20724444132915a8b9b0f44816910704ca4562153c2cf07a2193415382ed1ffe09948a242a780421574013856b079e0f441e990f52202384c85e8fbd0b0a028c231826d0b9a492488287f10de248843fe824f192a09fc238839f0bfa082c15395128c9b15742b583d509ba25bc1768fc1217e09b4326910e92df0f54870900304ca451a4a1c3d107aa463426e91829233046c95548bb81ba4ffa3cbc02b003205723c0c6f12c6d138e2f186a72001112e83687970896138417d84e30ad60f4c3c09177117645bc7f69167218e161497982730da61a8c8b6963722d522ee3538f6d21ad1e061e791630d4e45ea271c15900420f3c00c841109c6104c20d94a91ec9138e27183d1079e45cc8668ff30b12118c76744e3879e0f441e99175082645f2270c02b00320574b1f897488970d8c2b7802b004e00641e983d5219e0bec3fa891905920b2cac0936912ee13ec4a181ab0a6604fc4b7917f012e22ec0fb897303861e04225875709c2138a4a1c3a30752419c4a144e387a20f540609026889720e429984dd09c6112a8bfc1ab25da49a44bd83710e6e4f4a867c4fb219e0f448bb84dd22ca1a9c8c1517787aa3db486850cf879e0f441ea917709ba45ca836c79725b13aeea198f0899bb030475d47978ade157437784d50d060bf41e783d520da45fc26e8cdd21963fc483491630076558c72087750ef2208c3cb84b90a92016266ed06d22fe58c42098cdd1eda411266ec41309ba009c1e9812319ba431c7da90cf1c824a9caca4cdd882616241ef92db0fe206243a48fed24be09cc132912122da337489c517f879e0f441e9917d22e643348358ff322ca58c42c4924d254e3902836c3cf07a20f548bb90d122fe41b48b4841324594c8e1e783d5125227944f884d903f206ac783813f296548ce3fe87f1249127162c4924881fb071c0fb80fc9383003c408844c91ef0f0c47b497381be27044b996091285270606e80e7117612444b949bda0ce09724dcc76f1ebd26d615e832506461c44b2d49a98dde13624cac529073d2536307860d12432554b0489de9103220404048c58b4255ea41dc0270032033a40dc7110de50dc64e089bd0a0223140158021004e00644d4849111fa0dc44e2881b0a4e26e240dc9c1136a26f4833894d087e464440d88191076211449088710dea4d02462d0670552008400c802b004e23f44e089bd118a26d42478501135123164e089bd118a0814833894d07a60f5406293a72b461d9c1258819132a4644b0e49c186e214a44e249b1840a040a272c2052842150226fc60f26310dc61b88920892f216426f84e5246614521b8c371279a26c49918497138126c64de81fb0e5226c4833894d07a60f544da8541108a211c40c878310f646449db89b926d226549ee84652c4d4f361b889bd03f61ca44d886d307a60f5446285410a56211c9b487832cd62652991c371137a07ec39489b10da60f4c1ea85ef2532211c43d9627132a4da429543719362419c4a683d307aa0dc41bb899526d24c8c4da849313824f4424a88c4a64726e44d89067129a406e21f93cd24c10dc64d883711382124c4da89b1004e006424f88c5019a030c80d843f0a4626e21b8d067129a4f444628371092a26d21b8d067129a4f4446285ef0c1e1c9c1e983d5268a26e49b4899506e2226c44c881f10de1764317849b083226a2833c29b26450b6683382d8acef081498c567587a20f54299853511fe58d44f956518e4e5942b39d3090d5159c60ed83c2acdf1cb43978a1cacdb)) (q (ReplayFast.packedGroup 6 0x18349954019ac7e00ac0108027003223ec05481f507a2546c38b83d307aa13bc0f5848b03ca1c4429083a713ca277c4f885070a6206ac39286b51392126424d89ed119a253406f93ae81c714a4b1f802b0042009c00c88fb0a0a27a204ac3d104c2546c38b83d307aa13bc0f5848b03ca1c4429080a9074e057cb1f81bb012a04ac10f966f06e2127429581f507a60f5429082ab078a0f3c2828a0d13f228740d5843f0c1a3efc07189a110820d741f8878906c650644bd421f82560984b1f821f0a5223a4a8d83d107aa13bc38b83d303d6122c0f287110a4202a41d386850a0e249424d8933125a24ec49f88b30a6210fc393860d0d6a037c42c881f2695087e2948261012a0aac09582f92a360f441ea84ef03ca0f4c388852102be02a4b1f81bb053e087c50a84af1422126c46b8399a7a221f4833895c853f0f44a8d871707a60f5427781eb091627f4500829f093623449e8887d20ce255a10fc1f5074e0f141e783d3087e087c7df849b01c620f4420881d0fda4edc28383370732254217cc3d12a361c5c1e983d509de07ac24581e50e22148405483a70d0a58fc48288ff121e1cb4306885b11e60d741b193450a52244a095c3d104c2546c38b83d307aa13bc0f5848b03ca1c4429080a9074e057cb1f81bb012a0be4095849f09c2241447f88af03ee087a270c26107a20f54277812b0932127c04a82f901520e9c0af963f037607d414f821f095f0f441ea84ef03ca0f4ca8d87110a42141c4e8421f879e0f4c21f8fbf043d0a7e1e8951b0e2e0f4c1ea84ef03d6122c28389ca843f06ac29883c501c620f4420881d0fda1dcc9db80df116e54b41cc412b812a098417c83d12a361c5c1e983d509de07ac24581e50e22148405483a702be58fc24e815f079e0f4c2828a0d13f210fc7df81ab0a6207d41d383c501c620f4420881d0ee64edc06f8961053e236a071c1ab043e21c428986fd025651f42a8882d01c60394007449d843e0f141e783d3121a241447f96750e5e07ec0d5843f26823efc42288390eae144c07180e5025612bca3e42f985f20dc6b1f88e90a0a24da17cd63f0932249428388e884c302542b7855d0ad6159417c836304c20dc450289d50a0a24044978a0514121c941e983d503f613849b4899b13c606a435b932511a6127498085ef140d0dc6504872506c60f3c1e98523125e278c50186b503560dc446981f7018651cc27193f886e3278c504849f140e4d1424a89f284c30d8c013856b079e0f4c1ea86ef0de214a429384d9125e281450189e3027e07ec0d5910b209a1cdc833837107260e3c4ba826105c20b4c79f42f98f9e282429482f90e5e28123e7c7cf20ce256c4978095055615bc2ae856b0aca278c45f87d31202141c28289cf140a126424d88ee917f1b4c2b7855d079e0f4c4ba8683071219cc90491c7110f118c8e947d382b20c0a3e7c7cf13c5138650284e114051f3e497873105f228241c180950f9e280c291933514091f3e1c181f90e620aac3e788870d4e0ceca848975027e0c0a3e7c1ab070607e41e783d30fd61f943c3887b038a50543cbc27321d90be6497856f0aba15ac2b28529140a27544f185051236240204ac2f9012a24bc04a85cd0f2d1f2e0f2819a8f2f13dc49b46db87a20f4c1ea86da8b9b14a429185cd12651b6e8f984dd23dd173649f86b5125214cc1e984fb0d121c944928499127652fc2f7849b091a22cc49680df0c1a10fc9a58eef271502563e787d3012a1e5c3e5803d0b9a13ec1ed87fb0efa23dc27f85290a4627c44f2872503561b6c26a88ec8f9f23dc3e980950f9e031c29488bf13e123de3e9809510ae173406387ce8b9b17343cb84630f95215e27b89e88db71ad42b7855d25b2215c33686830db60b3c44d81490fc2048c28a47d385f202542b7855d0ad6159447b89d5140a141439789010fa6278a270ca0903f61cbc1e783d5128e136409f8159258613824a3ca090d6a19b436d889b128721349a047d3940a07ec1e983d51236282429593691336504c1bb8f090d6e1f4a48dc1fb0a4e280c0d5891b11a6124404b89f32b12595c2db849d0dfa3a5c503491b8a4e280c0d583cf07a64c9406188a9027e4b6433f86eb12ea0bc488548f791ee14a450448f7879e0f441e986d313c623dc469849f140e52fc2f7849b139e38f42dd91e725aa525247bc8f7140e4f4443e906712b523de1c589e301860f3c1e8900d2016126420989ce91df234c9e88a06917f0e0c45f485787a20f5442b48eda64622fe952837090af420426e90848fa71f5c09f889125b219b436d47cf804e15ac1ea87cf09ba3f041bf826320ce09747f247cf804e15ac1e88fbd04c60dfc4de8fe08f9b478426e91da8f970f3c1e883d5238213748df47bb86fe4cd23cbc3d107aa403426e90108c9b0e8c9f387eb1e0d17361e883d307aa472426e91cc8897137423b42f9812a0f441ea81bb2c7e546c38584ef03ba23dc17c850511d258fc28283d107aa13bc0f583d32a361c5c24588ff03ca1c4429089050d0a057c05483170f9a1f8c3ea81fb0356490c1cc88ec85f3025417c951b0d0a0f441ea81bb2c7e1c2c27781dd11ee057c05483170f9a1f8c3ea81eb07a61c5c24581e50e2214844868a0d13f224dc0fa81ab0732490c4b042f9aa361a141e883d5037658fc38584ef03ba23dc0af80a9062e) (q (ReplayFast.packedGroup 6 0x141447348718a0a244242dc85b06da0e1448e485b92d60dcc48b4859a0a60b5486a449f8b6e091a06bc15d093e035c14e84a690af0d8c99a4853abee0e5241dc72b2be91f8606f945c8f8b1834ad647a1ab364c7c741474b86ce0dfc48e450f84064c5a06bc15d0a1e0a7406b46ed83d60a5a370c2032bb1035e14d856d0abe55c42ff8529093e035c14c86e081af127c11185f305321bb40628fe91f8a098c06b89ff28e2270a06bc49f01ae26cc30680df27fe247a06bd3bf0406035cad886071fbd1bb646788c311c218341c0935f11611b8646e89fb137e288406f93be8a1f057414d815d0a1e0a7424f84a48a1f232c28789270dc214a44f746e182ba127c4ee86118c1a037c9ff450f893227aa24fc0f70c4a3f7a0aec50f02ba127ca5b450f82ba127c15486ed12be254c4b185f30ada157c2ff8223002e125424d811b2a56253c1f48e6d1cdd127e308815d1296143c3228953093e22d406286e10abe00942b68223002e12643238493129e0fa4a95845b1c12442ca4a846104ce3f8a24fc6ed093e257a376c61102ba4cd44a546e18c2205744a59571093e143a36fc645055118460ae894b06ce0e041bc894912ca15444a0432f844a157c2b68223060a0a8c86c91410cfe099c2fe919e82bb1bb44a286df044a00941108017054222d40ae8915019603047e68ffb061e3fba0aec2a1116a088415189630dda251437088eb044a157c012856d002e05741978941072625942fe8915019617c40608fd7061e3fda0aec2a105461bb44a28611129208943a58941055a0574863474b8546258c150855f004a15b41118017072625942fe80cb2cd91bb637088eb044a08847aa84ff12b11b8611282210dc24b7c4a2415d82ba0894012856d0446005c3a582eb0f8a1e84376913f019609947fc47c5844a0094111826704e6416c9b18fd88f430894012822320e244f413293631fed1d2e112856d044645bc89c86ed0e951b8636f815d0c2225242b8822504461b844a082ad066245bc8b09139218e4aa43a5c26722d91b8648a861112923bec4b286b70546258c39686df02ba157c2b682210bfa17c436c88910fae3c2437090b3061e4392370c6df0546258c396815d0c22252477d89650d6e17c436c88910fae157c2b685fd0dc218444a480250442005c48a8f0927360c3c132874b1fad1b8601282232b664944a94415d82ba1b7e308894906e624520aec9150cda089436f896502ba1b844a0415d8f4223ac0148017059e0cf40a1815d044a419417090468f431b7c4b286111292089401282210446005c77d894125be251419882ad218e44e41328fed0e970a8406546e187260c1236fc66d044a19cc4a086df11d6056418346df83ea1c9430889490d6e06a41128307027e541c2fb89528c2308941118611071a087a308c2250446087c4a0838f12ca2454112822312a6034c30185f7018e56cc7fb82d31f8906d60da874a8aa3089411183910c2d143e99a895e8883187c14b42b78e6251720d6c6e10dea1b7a0c5c24b0c1e4c6c31841818e221c2c1c6967106b901fe32884170b42161401b83c700aa086c16b830f118a1e8c3d0921d100a1d843fc87c510a603246f3807f07ba143c15b86110882037c0c58181035a15423e7d3ed26a51f363958e69076d1e360669363008a519a1bec37d17991d5e0fd81f903ee2a723a5c22504461b3c1b046db83f207dc46145cd9a760ed22b7c7351d5515ae2c283de8acb08149d5455d883a468a271cf77082a3de2270c417084646b2257d58f1cdd038e06e80e2893b082c39e838f0785125e01b888087e30e3c15443ed818a515a1eac1ab06fe59821e9d1f72066478c232902287a31d2c04043cf83fe4c5a1e2c82328f90e6643c867486e3410c82d82e120c50be611f8246853f207c3f0843f2b4a4d1a130c2292621087e1ac835b03b61c241e141bb81be4d82095c3832cb1006641d801881db1cf4b11402b894212ac013c0ed091500660138019005615742b585ff0032009c322802a81c71e34054c7832bf1025639a8636804f009c42b8018804f006401384990a5252fc01580a90a5200640138499297e00ac4f8849b119a27b44a687270a46279435a80950a6624a40fb81ab27ce125a04ac0df01ba2482015c3cf07a20f5404a802b053e119417c901c812b0f441ea821f0db6118c81b84dd2055009e00c802709f62722013c019004e038c2948523297e06ec24a812b13a2276c4ec8095139504ae1e783d104c200ac14f846502560be626e9018853f0f3c1e883d307aa1f32015c46708c200aa130c3d10db6087c23184132055087e1e783d107aa479426e91de837713ec46440e38ad60f3c1e883d30926127c46488d107da14a429188d7087e00ac8ed8467083e1b6cb1b91ec804f00642e68027003215ac1e783d1018600ac29480e30256137480c8461083e40acb1b902882570f3c1e883d5204e104c80e40e39396276cb04849312a24f444ec40278a4603ec00c8027126610fc0158471079e0f441e9892507da476c2528467083e1b6c32091ec804f0f3c1e880c3005610fc4e8852907da009c80c8461083e40ac320902881530e8c1d4906712a9025621f85ef0db500ae1e883d307aa409426e902e804f24cc50a839914210066130809512520f44a8d83d307aa13bc0f287110a42038c00c852a8043) (ReplayFast.packedGroup 6 0x1c9c069836301ae235435a85f127c1051606b814501ba24ac4a480d306c6259c23e8443123e1cdc2cfd38f124d110e10280d306c6035c22180c1274e1db442587e9282e50bc4e189930d8a54d223ec0d701a60d8c4cf8935018206d40fb93a714161da40d593e488870814069836301ae0304b3993a6828b24ac4a480d306c6035c1d488b1119e22b446c88c103f614d40738613036a23540d5895b071e0e3447088b9282e1ca4a2086b508fa4bfc422893f27a617d42f488550ce223dc22181450282167c949495b81a60d8c4b2492b9256256a3edc24b0fb64e724adc94901a60d8c06b88b1119e23640fd81a904963d243de87b7109a1f649c686f50a8124ae4a480d7125627dc49a824b03ee03047a49375274d24ae06b80dd12b6034c1b182a312de24ac4b189b292df034c1b180d70496568c7a480c125064ccc48f49678546256a4b2d3351185258612580d692b7256c49c485790ae034a4adc0d711ba03744a48a1913f6034c1b1895b144225844df89638e6e252a4b0c0d301ae0e3c4d180c12b7d256e0609426929325244ad8a2111ba24e44b089a312c6030c4f5496383ee035c06e81030ed21e0c9ee496183ee035c0da8a0f03560304afc895da6124e9a4adc94911ba24e40fb89fb01a6035c13f80c1274e1d9c9418f4904960fc44d149498a520a8c4a480d3073606d44ae494981a60d8c151839b036a258c4b08967129227bc493895b12c9259e06b80dd13fe4efc4ee49658e56574a4b1c0d701ba247c4e189b703ee03040d58103261257e24b0c0d701ba034c1b18a1312621cac4a5495f882640a24aec0d7119622c446788e1203623524adc0d306c6035c014801f004a005c47e89dd119627bc41d872b0fc649c4941826d1e91256606b822313d6268c51085f7018a092c7f44957a4ee23024aac0d7274e4de43b789a510e6228a4a9c58b0bf925460368dde929f1ccc9a0494d818649d24a5c0c126c1252606f8203018a4e3c21f81030dee4ef43b34947a1e60b8c8644945896635d24a0c0f5005924fe0d581fb2ca91a462768ec90d220b22000c0010012052249dc04329aa1e7a49bc7270bde5052499c1fb1ecd24be0fe8079125b4c54ac94929806648d2492c5ab2bd11b1e121829680330064363445580321152490c0192a5d246e00c957e8477006411d491580324af2489c0192a99244600c8cf8921f006471a490d8032514a482c019283d188e00c86229203006494e4615803218522d8c0190b61035600c80d491ff006490946d780324842302c0190c0900b600c802c8ae700642b9429f8c1a17bc39386b5053e226c36b48fba8863f1a47bc22504420bdc85146df844a088436f898091e7099c1398fc891e33ec413690a091df04843288d5891db447c1328fd691d7088cadb48e984060ef204ac60f01290b761b182dc8bbf01bc2ef48e788c658620e6c1390399236e2be8058810f05ac04348d7840e58f2469c1711d95234639b957291930e44adc4147884e051a079c01904fe035c07948bd874e4eba07fc20501fd21f61c394fc90e30ecc6184863883a53d242dc0f52add1f4e199939e8e97035c125896a835f06bca154565818a17cc940415d8e661592069c15d0a52034a36fd2df11e9180ea17928505110a0e4c981a9123d05760ae82250446034c30b80d7004a088400b824b123a267c30186df04ca099c3a580cb1182454c7e680dd050619144d1873327f91d2e15282250446034c30b891d044a088c06986170e960a844c9474b81ae089411180d30c2e4e144d146df8c06035c1258025002e033c112822301a6185c48e8fb9018e2662301c2250446034c30b80d7049624741bf885b13263bec28288f0865b035c126c27f05510576112822301a6185c0ae899f049a264c3a59334849b089411180d30c2e035c01280170542032c460959d065a0a8c4d1415d849a057408c822306e60a942af856d0bfe454a126c15d044a088c0698617049a0d9c42d95ab123d093611190b9044a44ec069914105a6245c33f830482bb089411180d30c2e009400b80cb02ba093448f89351162180c42d8efb10f9180e1118fdd065f0314493432d8c1e1ccc9e792a2849b0894110822306e6447489d8fdd0182230c46488bd061e0ab419788b882bb005c01280cb044a088c069861701ae09fc1d9874b0dbe454a069c15d0446180c0699152842f0a944f5415d842e05741c0838b123d085e0ae89c3042e0dfc49e421781ae05744e182250446234412589a5036a0d643e98a130346263c49e853103f2085c4bf832d10e21fac1da421781ae2344125824d044a0c1418189a5099e0b3c3e9898f02ba270c06b821704420cd426b916121b2448c8cd9195045a162443148d182ba270c11282210446447489d9141061e263c96f833f1221233635886b50d6e54d2438c0d7075208941108223065a45848919141062a0a040ec47d3844a0884111835b06b21c44a74415d854223343e992a5054621c42af80250ada088c00b85fd0196454c1c5887d02b92336151887111a223344be48d18ae208942af86832405233645c92a512f23d6c48b48718ae208942af88710fa61a0c901897e9193089411088bf864a0c8c45bc70b116b07741e14871a54a21c450f48b3923a030446048af903e17620aec38b1269035e0ae829b01ad1f4e11287d290fb)))) (q (q (ReplayFast.packedGroup 6 0x1624169847a8c0714ec29e962a8bf7106429d853d1d7210944e38d5c8b3f16fc2b9456d89ba497a2a8cdf71c52384c7068d871c3e225426e8e248a2f140427b8cfa88fb14ec29e85a7085a101a23dd4bd26f61e7a234c79f0b124deca5e4443830e06246aa43f181be18349b6436b8c26180a1a2d649165e0cf4625432f853a2dda193c5690ab617fa18ac76112510c4602a80571ba9049602b8124850706ac21f84691026206441c847b0dfa145a0ecc0df276507163e38add06d62b7a0dfc727071617c436e4181830253341938709116906d6aad82f72aa9068e7d682f71f8905fe81f826522bd051628284f716a9049626e818702461424418874910465382065c0f101ea2412014c69102e613ba00fc1a301a60d8c06b801f0052238445c83930aa2230c46088b103f206a406587dd0fd64c849c640cb8f0e068c01488b901a6007c47083931162154446081a9118607e41b181c5005211f44584029803e068c0a280d70752034c11280250442088c00b80dd005225fc092896d071e1d2c4b58917019606a40fb80c1065e3f646c781d91fb6057c188832312d1049609287350e6e25f42498978824b035c06e80d306c64e3c4b8402981ae03740698363004a005c01483930aa2032c14181250e62167a092c0d300520e4c2a88025002e032c14181b5028a04940df817f0fd506fe0698363285e4cec4cf8493134505fe06089b901ad049606081a301a600a41c98551004a005c0658283036a035c06e836307520894111824b03521eac7d98fd91b1e0cbc2c187870ede07640df889f024a05fca414283836a035c06e83a9044a08841118283123e264c060824b065e363c7ec8fc903b20c540af8323130106d610181f7123d00a600f802903ee24f2014c01f01a600a44d281b5071a284c49e81ab0182270c069836327b2034c1b187312bc100a600f8145005206a449e402981ae092c06e80d306c60cbc014852f0dfe287c9fa8493144100a606b83a9044a08840ec815f00520c8c4c740298442088c0148311062a446a197c0d70496034c1b187bd0fba0cb614386fd271900a6069836301ae0ea4112822104460d1488c87dd03b20c4c89c401f828a00a400f8025002e1b7c19684930546191c19788fd07e2279a197c0d306c60cbc4dd88cd0bee3972197c0d306c6035c3959271266a0cba196c6d3065a068c4be855f0ada17ec06b827f01a655c4154838d12b10cb622181a301a60cb448b838d01ae49dc48e46df81a60d8c06b88cb0dbe237430792a111aa06d44ab46df828a034c1b1849311b24cd415188c28db70304a11457180e654a20d1c57103460a8c19e833106761b7a197c0c513cd068e2b882cf01a60d8c112822305460e541cf95f703460cbc45888c30db60ed43f58787038a11f606388ca865f15c406982a306c6035c23e891f04060ed43f5876f065e3d7a23ec0c103ee035c06e82cf01a615c4151839f072a088c11295f7034611f22fecfb720120b847f64571865a034c42b8571004a005c06585fd071e1edc47b88b30fb23eda3dbc223077117f60128017019615c442b87b70abe15b42fe88eb237a09b480448eb8abe15b42fe8025002e032c42b87d911d523de4b087b6919f0bdc83248c78e4e17bca3a48578abe00942b68017019617fc112822310ae0bb416b8fb5115b42d413690d490af15c442b88ad04ca22ee1369116915b15c41128ff90ae20b4cab88fc690af0894111913f05a643123ecc5710f6e0894012801704ca0b840658fec8f6f08941119139216e0b848a646718d6a1f322b8c571028a124c33888d90a02123c463467181a605142b882a306c619c499a82a3028a123c28089a68ce3124c4dd80d701ba034c1b1849313ce1cc49c743f1840a035c06e80d306c60884a1787eb0ede0fc408245f583ee03049aa4571828a035c2b8848d0ce2183c2fa88cb116224cc46c45f58e5a17d406b80dd0c1e1edc2b289268f6f1cb42fa80d701ba183c3db856513cd1ede06b80dd0c1e088496e8e9700e6127a338c8dd127207dc06b80dd14321cbc2a0884b0eda03044d84571859e157c2b8868301ae09fc06982a9071e50dc03985290ce2275c2808a188ce3035c33888c7132e26b449146718ce2140446c467181ae183c06e892d0beb08140fb893488874dbc06b43f180e6091a126c1f72ae905161f88145049a081406b873327850fc62218145049a1ccc06980d7119e23841f888c3071e22c4460824b1e92250c3de45e9897a13ba221c145049a110c06b88b1282e212c43788a28887093410281450e66035c2f893ab01ba183c31a88730ede041403980bb1cb24b2c369853f0c52157c2b68221044617f425482472b661044219818f28be38221f8c857049b09340a283f1127a1c9c069836301ae49dc2f888a3123a21ac0da887b282a24c2126c0d7088605141f880d306c609341c78935123a06bc2928930849b035c126814488870fc4458424d8c5209321f8c14507e2110c46788d9118206a406b80d306c649dc12588e11e921edc3ec83490d7e149446a444387e205140fb844301822552221c14507e2110a23ec36326a9110e06b89ad0a52267a1f8c145088611f40fb80d7036a18a406093a70ece20641f889ff142646444f743f181a6035c13f83f088fb18a406980d704fe0fc44704443828a06d406b860f1176) (ReplayFast.packedGroup 6 0x9cc7f0435786ae097a221c4430a0213ec63948939f7a441413690bc911f06cc0d8802c906713ac9f448318326065441846cb816a1172142c3af02da04da0aac60f0509053e0a7815501e50b6616c89472091113e22786cb2c42122a0c0c2bd071a0602418c0a726c5204e106953e8f570e34952478181e60a5a3bbc28b0a391d9624092e88e4301ac03381368e33015c20e818500660202384c58525f11a8605981368d3b500c67785f71a0919960d981368cc7314c1c78c428c5b18b40c78187208d18b67a081891e51001600289508bf3001449245d1800a58022d6c0050ba11666002949a8aa30014a5d453d800a4e0a29dc0052cc514e60028d56814f00140534537800a57ea296c005240111f6002923e88eb001475643ef800a0fba239c0050cc910a600293b483e3001494d41ef800a16b2097c005025d04c6002813083c700143904137800a07c2094c0050cc604da07fc00512a2102a04bc03b0072411a00ec57b07bd001e3308be2800b04a40028413012e137407f80070992007421c81ef0a6e14ec0f18428800f007421c84731bca001c29b853b027605643504473803a10e40f785370a76078c09f8429833604ea07fc129000a104c04b84dd0d3a131c2148e1e800b04a407f8005083e11cc2148e1288e736bc00e44298e3204a207fc53d003a10e429b85f8812f04a420980ff012e10a40948413000e3db470c442982520f5c1f58413003a001c4f0876524763db4120855081ff14ec29e8cf3003a026c21440978252104c29b853b08ea025ca7780ff03de078ca3b40ff800e14ec6314097825214ec29c8463087e33dc29d85390a6e34a400e80730e5e141407f8b5b012e2b0a094c473025110a629b853b0a7a10a46934473803a14dc29e84350bf1110e62e84f718b504a60948ed10d4e3a1a214c53b0a7a0512188c5a10f2104a609481ef03c613540cd412989a23a1c29b853b027620c421c801d8252110c23981ef03c6067c00e80070a6e14ec0c7852d02763db41888ed109a637cc73b87088623110c00e80071eda161ca32860300120c4402b9483000a353c21484d31bb911ce2638443003a00d4003852d09aa13447b680071d8611cc6eb875f0ef23902239ce331dba353a00ec01d1b7a13544588442803b352c296813f003a11cc2638e990f0238ba239cd4b0886063c00e8599000a3834019813f0a5a001c70f87ab02464bdc23e87750a9218b4239401d9a9600cc2968443031e001c2628e1f1c821dd43bb874910461d744198e33003a13447174599800e38342bd842325ee387c2638e991c5e16646ff41299a96001c4098129111e3db46ae488f9a96161c26984c51a8a35b43278123111e12e426e8d63085237aa447c0070a6e14e441188790cea1b4c295412983de14dc29d81e3082204a46ae84d3033204ea094c3d70251204e6bd84d11aba204c094c4130251204e38c8d4a8f6f06ac9e947819bfe36f470681870b311a8627b8c5c8a5b14dc29e8411084a390c002444383de14dc29d81e30a5a04fc0cb8443082204ea221c52d1aaa380c22186a08e33001c7b646a1806a001c3508e870e321d7c3bc84c526263a5238cc03500fa379c6e5470988660012350c0070b124bdc74a84c71d323a8c2cc8e6a8a5b14b46e74603806a34da296c1ef03c6067c701800709a614b474385fb88223db22ccc585102514b629b853b027511f60038e330eb61d7c3a487790ada390423e8ddc8253104409480050c06358c2108eb888bf36042b64127806a049ca2a41298822107c2fd4127a51601f601a8892803b34e4327852d0b3218b402b84b907ea142403e86a1024e04a406f820508bd001e00e80071d461c2474082f31c051c2600e87091cd6001c7518e0305ee373c09987b7059e07bc38c88c306520b242b4888f0f023a7a447c01d1c06223c1338e4c9187090c3db47a78f4e0f7a447c01d000e3a8c70182f71b9e1c2473582cf03de1c641a5940b114e0ca42b4888e91830a6412c47b78d3a001e00e87091cd60b3c0f787190cc223040038229065246cc16387b71c061bbc1a58e4d00b616441338e9e918300743848e6b059e163426a805b0dde1eda384c70905be007470148b988361b7a45ac4190dbd22ce51b84f714651c2600e8dcf003a1c24701489f80225002384c2e109aa0074751462d9c3e13742cc401d8c5a007445846ff808e026c3fa401d8c5a227c00e82ed1c8e2d642698ed10b12010c20983df0ff61d8c76e82411af518b600e80070b1a0b3c26a87b70dde18b46de82d300b63722316c01d000e13543db86ef0b1a0b3c17582d500b637fa00ec2cf03de1c6411483290e12227c26388b305d60b4c3168de51b92198416484d1003a375c37f8589008637742098e890ad922ce38487b7113e1bbc1678dbd05aa37fc418858d00b5227e44f8e2f05de36f244fc2eb05da37ca384c71903de08a419484d50e1220c444f88b18d4e38ba44fc2cf05da0b9473e8eb328160d2c73382671e1e215e37894ae90631ab4002481385c64bc23f7c4231ed91f6609082d502911f1e09182f729051ede3db87c71b9e0b946e947c785d60bc474047b79c0636f41738e068f57387c9898dbc8dff14ec29e86fe8463062402082310fdd1d2e0c492da8e130b5c1698e2e8dff169c20746df89ba15b4a6e947c88f71624175847a8d23)) (q (ReplayFast.packedGroup 6 0x49cca2845db96a213fc68a4537a12e14da2ebc5d70bb5373e4f2838b06fe315a6e5c1332b09372626284ee9b7f36fc8d38413235936fe20c841f234500ee021803a9b7b1bf49cb4d178902345c94a4daf885e24aa6c3c54d0b3135ee396966693870c2c4e183069aeb00e47dd44c1807a130201dc03b007e3e9a6b6ca3109fe2ac26b1c41b1db9252e1bf894a9abb1264a434d5983fe35625f0c37917c1269e0f689a6933b0a4c4ce46c78c4a1b1a644c38b2c9d08ee34c823a8cd319a464449d78e5a275a227c61d089d24c621a89308133024c0468099003e00b20f7c22903dd038e0fb80e293830f2c4e04d598c1e52326abc3812bdd33761bf8cdc9aab08147b14d4f8e4a53ea1bbc37724192436a90890c9a9716f4a3c859d224d0bce17882f320f9351605780b308f9073618381cd061534e62808cbc9a6f13242904d2786460ca4112869699f713142904b21966a2c84579950b16612c7e5a3833f199125b619d896c93a70cec1988c829213106c8d148f993a6242428088f896370cfc19a8b1e92d72c6c4b54cf9827204da67bc1b1022933ce01181b31b7d32ae3959392994b1c9433986ae9947312c62b82a718a132561008b2e991f323c79084611e49323e23384631f2d322e39493a4932326440f149eb87221b144f54c89869e0b1a22cc0b508b127ae33f89ea990f1b144f54c738e620eda429c853073d316e17d832283df018c0f74c478bf2267a61fc2651eb130c64f28b8707022e4a5d3d499174d30961b98b8697c70d9c1bf8b9e97c30d9c1bf8b8497673fec86c826522810d6e1af81b111620d6a070c4d501c12e9e7028d9904ca393a5adc0e7293923660e688d896b30e7c1cd8b55857a4d9a58ecb1d19d113060208f9c82e705cc2604b1d89ee33b258bc3ad026d286650c8f4e961300d4a30406d80da05bc2074a11942242ca50aca1504ce09c488e4a1994323d72578d14121b2099c8cf48ed91da42ca561c39b073e0af41b041bd808606f253ec26704e63f9a519ca331e7a09ac7a14a3384ce09c47ac4a2185fa016a50fd1532c8a09a413790c2943b223c1cd4a1984c63e1250ad0a104d6429a509d14b04c6467a508d11f04c644ba507c6d7005a04bc0cd49f38bba096a4f7c9ef13e62e6c1ba8bb2941b015c02a912c94173c647a082731ef528261379006940f09c41398ffa940b2c242828c66940709cc8d447978f2e403a500cfc304da43024ffc25902f614f24fed5b313fa09b4ae349fd9f6e099c7ed49c984b609642ac89c893f733b499a8cbc93f305bc34d49ed86a627b41d685f913da0d4407f499384e6264a4fbc67319e10d964f7836493eb169434d49f386ce0e045d349f1838a2bb24f7c37f07160dcc65249ed84b609642b0953293d327a46648375193527ae39c86f293d30e041b38caa93cf51e43cec79d1189261e4c38b15066a2cb24f2c379070a0e1c5d949e38cd20c124c3c33f1de925ee4bd8b17165d26164c38984936f0d2c16385690d7123de47b833d136d2786011825893bf02cc12f44c1898213ba4eec58b0bfd276e6128afc93b3564467649d78e5e1c9469a49d58b0a16249ab91168d9b0d8436486cc93a3163429b8682939f0cc45ca49cb84a60e6a4e4c01307d127164c4944e93870af41cd413d827a49124dfc153005926f66e8947c937746a47bd8417235d25be4b7853c9373174c48d49b786622bc21a9c5dd06a526ce5b4814317b5269e09a88b08d9f1b3c9fd417b803605ea4d2c005081d0d4e1a9825a93473da491c49a181822e424cfc005081906de08a80a7036d1ba60f7852c8dcb1b94374499d987e077ca8785610a59266e87390c705c6411a4c9c9932b5e108cac5499980a200b24b9d0e512e641ea4cbcebf2a45264e80c901f083a3c72014d265005126469dd86950ae5257e4af90190832407a4afc41f12bd263e4c790f5083243ea4c7c41f0826440a4b5c96b190d26361008a2c9317094401646cd8d9a15ca4c4c18f03123cda4c3d2b903123c42374c6e903c5261695c8f1893031a8c802497b867e25ea4bfd55d213125f67d38fad08c23ea24bdc337190525e62fb943c881717e420546978d2e1a4c2b9497784fe035c1d8825106a21b5c09b48b3a9a622ca4bac5690599176e2ed81e292e70b7c8b64971884a106478f417b804605ea4b7c351026d25b61988c80926b404c49a900a91b3236409b496b866e2cda0cbc38b1675053e0ef81eb029e065a4a8c18f12a125a678c8ffd082e3ffa419c06d1065259e05780f892cb2ec41b98ca292af255c35686a723ad258e4b191c3083246fa4b1c413083e472a4b0d21526ca3e3c20a8f9292b7031c0628a4492b303045d44957a3421a8c8ce495599160cdc59d495183123cc24a4d5991ee5251e114806308e60c742d68572924b24fc4928ba8927f0e041bf8bc0927b0baca414939a3420bdc83a493588463c6a498c593294524ae24584a6924f164c2ff492587163322491c2ef21e5247e5ff833f15e9045608a8109026d247648e8fc50aee3f0a48ec57d0b0640ea48bcfb11f7a22d47e048fd94fa0cd454a48f797c22bba475c331190d23861cf9459060d237605c802c91b304d40bd48d599122c72466c587188d232e6628335191d181630284ee91870cfc59f41a3834640fa458c4730591224e44988b1205609948ab48b184ce) (q (ReplayFast.packedGroup 6 0xcaa612c247085308dc15442e99a7a547c75a8327003e0b2c4a3842903ce0ba24c5c5930bfe174ca8f86010a520aa425380f7125524e65f08c2518790cae300852901220344208832b160628141ab8923818e181e0628a3e86af3ff47b68fb686570ebc04882150c02149c373835705520cac253862501ee04a426c4357875e0854193860106ae181c69e85d50b16007c123808d01260aa497781351316387a303cf7705510d5e1d78e750bc60c7411b859906ae181c6ac42f58d963bbcb2342f3846e5292174ce6d05510246048902d05d2248c82442e985d20b9c82a409192720bcc87382f5208d022e048808b005932763858c9ca073129c81bc42d091540ce046823902ea216a817c2052a210d5e1a28357289940b617582e505da422a46ec01f11ba10ea813c24325d608fa812c7170f01406e53d80c310e1403e12194a486cb0d944ab406d80da067a759c4351d650d5e807872d2022599c1ab833f15dd40465c3833f15b1403e62a833f161d403640b88731fb10ffe1ff84ec9fe7319c27b8c62925724ac2554fef841a04d26accd7b263235627f4c4271d913ea600f84271f52129a495c42712553f7e7ef89e89fcb0054a4b42c5875a0b127f1d04528fa413a6f8c065085e37c27f0c50116b933de1d68cf680f700d403d4c378d1630da7efc50703892bee0fe93aa93b72bec4ed4fdd94ea14145134c7589ee31d27edc6fd26313f66396863495f713dc2828afa9af72fac5c78c7918ce35ec53a4887910e471a7e4c03700823ca27dfc4fd247253127dec4890875189e313843a9f73108420d91729f67141c27d8ae49f53122c4a0c0f11281189e2d6862703c53e5e09a853a9e131c047844f798c1e4d726acc8a118a9221e443901691bb129c1fe84890902237261ccc5318722fac5868d5918f1264638589909eef39ac25349918e221c5c4c84f75818604027b4c60d1e153d9e7d2846321053d7691488c4993b1c4438b871b13211b2e2e986ca827304e4164435797ca0cf457940b381660d5a440c03700aa220262ecf5d18b92f8e5f18c9d17553d8e99a91809ebb0cec66245bd80aa16742de4dcf866a2e5a618cdcf18613d66a9d839e9eab2ad40608bc89e7f1a9c356903c9e6f3cdc671838b175d3cde1c0837f17b91b6e10286da9cb3256499a8e5891d723ac629833518713cbe27d8d1291d70cec4754e5d991a0cd465e4a3387360bec367496d92da28ca4e9c9d318951a8605786a0986b053c14b4a33986a0cd46244429885239722aec95b257d065e0cb8a3315bd065e1bf8196829b101c20485610299138e2718f23083e3c72271c421084a407a270c55d09c2138a790c0dd12953c4695f8bb5197a33c40958cea9e1f1cc49384f09890a04da4acc95915292276395889c94670e045764a199466286207ac17701e9278e4f189f0880b5514aa840f581ea10125a1cb4319893bd619f8a2e972b0304438c871172a0cdc56f455da34e15747ba48e991d24cdc7af4eef816204da76ecedd067a0cec59b4827a58e209c22c4cb7996e334276ecc53067e2c32768c33d16753b3e0fb8a369c3300dc0218f4095e3450c8d44a09941238645784ecb96c213dc5b54ec38c8e091a75cccd10cf7141459745bda59e16f233bc6770cf615ca738c2cd0cd64622066c0a7019938be7be82f71e5d32e68b190db05c246aa4f8c3051ce20c2a484ce2f12123dd21b4ccb90a0a07160e289f116760da45954eb389a60672756c4bd09d22c5a755c6eb0c013a8e92a92a49d0f08342948e86973b2e748024e6fa99639ba74fc5290c013a6609a82c89d2f18942534e95884a3e22743c15902ae25dc1ce406d80da10ea3a0c20b0e820f0a419c83309153a0e167839e9d030f041a981e29cfb077c981499f8b4e267a73bc55707d12f3e17d8bce84ab095414b4e738c4a48ac07b95e49cdf52942038e3b0b5e0ca2736cd3d2a3e0a5a735c6251cd303dc14b4e67931209c43164e5da75a15ca72ccaa901822ef245bc4ed116e13ba5ecd2d103b62f6234dc1e30bf21a6a727c697064922ee7e388bb218938661358271216d284e5a885f116a5282650990e4940f281c70c8a0921c939365a285f1168d391ea028cd29c870f041df8353017e54c490381e3064225ba503ce19140e538a4dfc38b0e4e17c406381c70f0a1e1c437889b271218c20c5c6b7031526060ad89be826326048044109821204c271ec28f2a81357e2f98d5f253138d63f4886f1c5138be21084131eed38961c38e25168138a62f886329c4b1bf495a49399272436270fc135059538667fd90d904e6467a1b8d51d077902161b8808505be0bdc89f4e1384de40ea706d51923a9381e80f90fb04e6479a702c731285a3d22701c57d0b3a39ca21bc43709b137fe66684ff165d37de2f98dd4943f567450f4df38e9203226f5cd0709fe2d225bcc60f0c1a2de26f2cc4b17120e0c6354ddf9072144a16ed1fb04e640f216cc2dd05b10df61be8cd507122eaa1bec37b06f93776869947d2219375e312955e9bab031c13d4dd38e4a51ca599c4f71665144e0d585128987130c26c4cf98bd204ea654c55725e904d609a8cf892cb32a44b24dd1a2160bac4be4085810a43124bfd07921c60b7c8b5497d92fa25fc2328467211d2c5e2eb84568a3755643308139827204d458b82c68987146c2614d15a43e) (ReplayFast.packedGroup 6 0xdcc1bf8c9e8e3b0d740c3897c8e1b3f5c2ce903a81433c5c0508f6e8ddb0a94248843b1d6a103a366d33518951b266308c5f0bde316233bc70d0e261bca30bc6fb0d5d1716a8791850a79158e229848a88b71cec37944438bf210321b2c421083e3d321aecc8f1cd10be66648335192506864ea81a085630ac491b42d998620b6417c4221844201bc01642f98c2e24e212bc2751e8502d605a845a841308a403187a5255e14b2085c4af1c12108c50040eb85fa1b32074c1350ced021e296824680db046412b80d300da07ac07480eb120a042c970406d82360824955828500da06740ab8209033e095c069808705f20a9414d835906ba124438e858b13710d760cf819d02ae0d9493d835c86cb034c2c889b886bb06740ac85c506b90d661528e9e80db067426a829b0542095c0ce81590412067c0b492ab050a535c93d82f9054a0d64248849b00da1d1433b920306c901b60ce815924f601b41b2cff31f16267a036cc3d033a4aac41392d326e6158c03685b706ca281c82d82e522150d963cb8f6313190d6614d82a1033a056412b820925560a1493d82a506b2110c1b291551cd9110ea05852906bb480c2214359833a056414d820925560a1412b808724f60be415285c506ba0d64364851d0dda267c429cc6309f631622e2c5c526e519de74c90970589188644984131c11095e08d82570a5254a4150839e84af54a412b44a1895e382420b889284af0a841cf86f1033a055c1508395075a0e7c14d891906c60be410482a5021e0a1490d84a10922188411192231242095c38e85b70b7e19dc429899fa0021a9c1e94853931a214c4e9833b1fe5214e96491808e3b01b46ac82468c430a141ca83ad026e0e7c42982251d32246c2b4852708ad12861ca83ad026e05ac90d8285073e0d8c4cf84a10d8a50dc2e2892119e6147412b848b0e3a188412386770b6e27ec80083d322160bb422149fb93f62634a3593a9266a09cc4e989688a3f147c22c498d9792347c668898d183541967a2842521f5416e8c083791fe54136629837f171d0a5e27e82971cd654323cbc79723a11d462c28750943b43c48e28f85024e44ba038c07114390db61b6893885f3046c17c49c7938e4a5434a92b285f33acc0ce9267010e4b342ab858f02da0a6c17c5039940212bc20e88928b8b158c2ad85c505f1267e4cf902d89fa091a4bac34b12ea540a0d1c26504ce068a806c577222615fc88a45778afa15e42bb91169fd731544508c789fbb2ef466283d519f929f613a8fc2937317fc69e89b89403457453e8a009f7b164c69e4f47884a10647a34dd58bee375253eca7d22b93ea63078932931b183c65a48d791ae26327b3c8d71ece07f454e4ecf83ea3b3a7c5c51d143d3dde1338fea9ecf235c4c68b369ddf099c8a74e6d84b6287a734cf8f1f16119478e40299d9200a26e5cdcb058938f63228d3b0bcd2636102898c99570e0465548b187024e5a162c2c5116136be24c86009a771bc40f94b319a762b7a58ccb19166135ee9558e7d017135ce0f7823e9ab316cc21d4d45a87e2ba2538ca7509ee29c269bcc4b2592319a4b3cd4512090a4e14989669a2f1d84004808099f716fc33b4c859ece41fa1f8c72707e130f6a1a8090904f488c4134c25885e345a1ffc69507fd267629f89d684ab1cacaf940ef81de095227ac38f09e91b1e0f3899c842f03dc36341b7842e007a00cc0191a6d045e08b81b697c307dc9aa40e38752038a4a3c01919f523be112894685c70b8c477464d83f219325ecc6ad0d4e40f413791148ddb35ec04842c185821a5c19486230dd92e8e19f8c849737183461049a5a4ee2e8a4c5d5a91e8523760608b8e86db0e145f0836d17351a6e11b87808ccb004c6b9463d9c7a078a1fec38506f22eba174d65d134907ce174953b03e50cae332802c83e7180429482e90656054c0ad860107fa4b440ef81dd03b607cc14c84a701a2134c193863d11ba1a6c04c8daf01721c5c1249263116655844ed94ef018a4ddc9d348dd803e243c81c469b8c021cf41d5832711ba1a6c0c093988c7b0ba41fe86010532129c19385e3087a14745ec89f12b7a22ccab089db29de0314307900d08d9154606380c514990ff630083fd24de154429484a68aa310b491582a887fb1804294832b05d20ff402789270c7a054c2e98fa887fb129c19582e907fa0234217801f131626021fecc25094e0cac174843b1f7a0fec1fe8327042a0aa41d88551003e27c40d98980984b129c19582e9003e40cc6128305008e10bc099802d13170aa4120922b0c4a02dc73444eb89d604da195c30b05d3180461e80ed0c0214a41748c3d01360cac1938601003e262c9b992ab1cfa4b4c49c8957121e49bc81c498b987a026c73e898a987b0ba430085e31ab214a461e469b8dc61a6a6acc6010a520ba406884111ab22c0c5028fdd018a04c421983569ab30ba415482f316150ba63008d5901da0ba26acc32b064e18046ac82e89af74dcc9014d5985324b4490181db114e1fd4963801328610ba619583270c02480c453813326e61bfc612858b1a7a0ba4963870b03ca4d3415449a5a55e10eca3389a493170aa411b82470b1639b2195ce5106551a6e21d84a7090e0fec34d432b8c0214a419580910532178c4c54c3d8532262e6bd872f140a3f742828ad9161e599c577432b9316)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134488a84c5221a193c09189d509b648e425c882d0efa229416782c9058e4a5c67b871493ab109c0268dc714251d3e3a784c522191d3e019812307d601cc4ea874509ba1d3a4eec03300e611947e19231098a1044213910d2206275426e81230e9f1d3c3ad8de68f1b3a8481882732211029e0b780a70f1915ce3cc803f05ee193c73f4025804a15ca0a2c1e702890086375802092cb15ecab4490f806e3e42482c38b1ba920c61078830824b106c09244c3885e130a04ec049013923be1228e9885eb1c5c17a44038d2a100a260c3d7098103c607895ea91af3d9c29f88d6852707ec767406780ce0a4a077c61f01dd0b06103853f1cea01b48174225844a0b0245cca33073d221e1d58e808f1b01b43c640c99eba0322383c1d326491bb61d387250d161c1a2cfc5c10b3d1b360fa81f703f228b2365c0871a791aee1728d888cd73f0c860826922a1189e3978731198917562ea87350e56348a2eaccd30e4e3352275c307039219aa1b3c3670baa427a261c48125290d9e1b381191f5e415404384c286cf13ac82a83670b16130a1b3d09d0c4e42541b38f39084638f42ae40cd822601240328a13013a05bc10680cc8c4f41542ea909f0b263a847d784c38986099469e90628bab3a842ea8fae8987191426145d584e64152261d09f054a415406884c289d703447d744c384e63eba1b3c245213a1ab483e435b85a6344214bc4fb156101a627e8e6b00d20a5a193d2e9064905d60ba832285b345847b99123233622e48cb420fac2e53420f4c6bb05664fba0d9cc79054a29d20d8c6cd18cd054e0368e7d015e03e20a2c1e503d225ba08bc4eb03c5042639e820e804f3df41708f608043009c1218020804f1bc4013895702322f62013c6f112ae1bc4373820f0dc600840f785290bc60a9414d80270b26134c7de951f2b92024416c88ef1209009e14d822900c607bc08d82a50c4e4bac3768699204d008608d82a5004217544ee82468043416c37880d30236009c96381e5036206ccaa9802d07ca10ec82d811b0de2009c96381e52aa606cc29386cb054a0c9c06986e70dc6178c2db890f092200844c0830a804314a415092c7036206cc1d6835b294a04240368e75054a2c2c1fe814500425582084c11b03ca554c069802d07ca14a403684c302122c2ca7795bb110e0bb45d940279f9a416c15283270de2034c487926f004e16dc29485e300da0a8414d8e7506ce045c4b283af294a054a4b2c06d160630f4482415380da04740878e1f24062c2a08bc2a5064e1bc42938529023601b407d8411059e0c2c75389f11b0e0c142698153294a0c7c4fd81172b7653ba1b3ccad12ca00841b3505b885a3f3608d8246841f083c1e14f6f9ede09cc1388fcc9edf44bc1378fd69d1b53cc746435f826e0d7c7b781e280170b3c0058090a05b0bec19242519f3e094415e87170e2654922b9c5730c4603ba80cc35d031e40026e9ccc91986374c5d44991932213b27fcc1df03d6066a7f5caa509ee2aa27cfc023002609443c048db8bbe13f2041c8db030a020a118c2d5024208c27cbc4211ed93b7e2c380351dbd020e92d8082813b0194215809c9f2310847194d119a223a847fc4d11a1ae09cc8c9826f1a213dc60c780829a2349548b84cf98b3a201c3ac879b046a0cc4113481b8e16206a49cc7310d5d22f686f846121c9227e29985311a2120ce29a860d117916663208eb51d890bd60f58832810f191474f864505ea021c25545919bea40b22afc1f701824c2a17ac64505ea180218dcf710d5a1a9c88a42f58b22191469d80878c8a164c2c5855702360a6c123822900c6021c248843b204e18049eb855f25d1021e2f385290636179c08d811d094615342c582470452018c14d806d0aae166404394c503ca009c67c82f48b331534036813b0abf1a642cc432b99a2031c5d7431b8c8a1804371925300da164c2c8858b0abe156c2ac855702360a8408c810f023a0a6c123831b113e08fc264852924721bb409d431b848e08a4031809100a2255c49c928f027204d418d82390655021e14d80869edf0c7c7cb4f63840a483a78bce7305513c5661889569de319044ee4ed3a8d60d7420d842123b6119480c49c7938e58d22e1c4cd0b8610ea75dc43f26593a661218ec29cdb30c499a4e6981ba183c4974e479cde3b226d1c5d31ed527ee7b691c70b0e27ea6acc42d1c91280e86d8a031ff9327ea9083250cc215ca31ed41b0c7932767cf8fad04ce3e72260c03b0981325675d8f06812b565c04a4c93992633440ff8b4e9927081c64a4c8f99a22d3c19c8c6698c73bc47698da28dbb1cac36e4c61a8fe40b22e3c5a7085a171a62fc645298503e602f80f88807100c2794c3f884230fa45ec0df11790e8e1d383a319011f4e5438a9f0fa628ea61fc4131f2130e63228e9e809f013caff498b9e2a262c1378c3e9373391c2fb89b88e8b3d1c3a28f4c961b092450f410980da04224c6c98d161a07fc6294bada5a658942954ba18c1e56c2509d48907d127ee874912b2b0e3dfa4eacf4d030e41424dcc5f319c9241615289051fd526361008207160925e65008425095d248664e8919898a13b2482c06d054a30e44508b0517ca080426f48279a163d2460d47a58a0e1e5e03682a512f201b41528a128e8b106c881473b977213fc57043678e762e841b38bac8e77) (ReplayFast.packedGroup 6 0x4d82623d133010130fe623841f187d311e623841b08323e32623ce9523b90ba6246842d085e0ba261ece3510752fa60fb856497b300147244bb3870256c25d3c5f126312e8e3e080571ea12e567b78fb0916b3fb480290031ffe22d47e5473b9f661cea148c29105512e0e5ca8a7a96633274136827320852c66212903a9337426c82882731f55233e4cd88cf06ce0b7c68848cf85c2233a053c5830afe439a006c00d014d033600680cc85eb003417a435f801a0d7a08bc00d022d1a8600686a0932300344c84b17801a390a31ec00d0c79110e00684428b8b00342e240e9801a03a24ffc00d13fd259e006896695c300347844ab1801a3ab209ac00d0269175e00685d694cf003458b4537801a14da4b7c00d12dd236600688d8946700346234a0f801a283a372c00d0dc9274600689d08817003420546e9801a1ba2390c00d0e41045600681148253003409440ff801a03fa002c00d000917e600685f88ba300342e845ad801a16b229ec00d0a7914ee006853a8a73003429c452d801a14b24fdc00d243511f6006847c88eb003423a4473801a11ca0f8c00d03e104be006812e83c700340f14137801a04da4ecc2d305d641bc834841520d5259616982eb20dd2406176836691df03045df485f94b203045ba485783fa4e1a3c8c29915ed1de614c8be88ebf0cfc1da474f83ee07e4597806d152d1d1e00686a1141d1c6e006819d011e283a387c20d12011b767f089d8829b12040a646cdaa7a2f9230dc20d0335185ea62923925d103ae075839a875f1baca5742af855e106c2098f7e855f46fc2108f80837b4124157907f0c360ebc84486171f4a01340de42af8d9a3cc430d83af211241241398fa5008a06f6917826720bd059e2d0805d043616041e38eed037a36243f885e504ce1d2490c879110be0fe473d88c51e920cc415781672aee3912366d0490d9a421c35690748d9b108483a818f0486049c82b461b82323e9430bc3af211209cc82445c9a95a259224bc08707910ebe32283af210e3aac224c6a306cd0ebe224858b079209141218ea120fe32141d7444989a20914798824320ae0154224904906ce481483a4449848a3cc43218411083642042d395f0875f3cc482b8421209216247988055092e063c83a435586aa27ca1d6c55d00da2b840638b3c868f0d1c1d690f304e647621d6c26f04ea445a1a3cfc7207e09c480b42d185ca0b441739044841f1ad43f2887b0be21b720f6cb4d16a22b8c518965116a5078630b86d8814700347f78fe480f70c3c064402f8c363a5a006c02f29ca0032031d58d0a02141c574402f875a0914006858f041e018c0f6871b03c2134426283e909e20044a3f802f1a7e35f46da8da71b3e0ebc051402f841e00342c7824507d2004438d81ed098a13c4a3f84d103c2018c017844900f636e47158e0f1dd2028e32785a108360d1a03dc245294200340f0820f09a213142c783e900221c6c0f684f128fe00bc224806300aa03ec03d8dd9083615b46c095dc80f7018c122800d041e0eb4a5084d1098a163c1f4802f03c2004438d81ed09e251fc22483cd00aa47f407d821b030e048c03d875b0ebe1d743a3963b0ef21e540518e37119a0bac7468e628893378470d8ed51dfe061c20d83b18b0e0bdc3a7402f801a00bc6b443af8242048c6c894a71b4d0eb63ff800c87572e8c58c43a18b06180a1a3c4dd13f5083ea73800c83c3134c00641118d9a550c59840e18112023c016400d801a0444070820f1b550386088800d074235bc0708111001a0d1c71041118d5a04443568e0103c209cc74d41e18d5a07841d0c00d00e653221a3c2731e0107860708d508223083c6c940e18236317a03fcb0300da299a006c00d1b36018c1d783ab1c0209146a394d7121e10843ad89870e9248642168e0f118a15b41878ee2801b00341078063075a0ebc1d5807f01c236d46cc81111b220b846c98305061e2e0a03fc00d041e09cc1378ba71d5d00361078d9b048a528447780fb001a360c6a3925300c60154713846708424d0a006d4a101f609141078d9b075a0ebc1d88857001a09cc1328e9b1cbe524c12c8c63004625d43488e78801b52c46cd80630e1e0e840f083b101c236d46c981111b6234fc6c882ed1dbe559c133830f00fe1e4c2088d8d29160d1c6cf87fd08c21724006844913d927eea6f948484d709acaa347b98a323102158c12305611d463a8856a8793174c659431187920c42135c26b04e23bba135d0bb04d643a218cc3190f7123ee2f995de836b54c444341a3968217c43939304810b02140d188bb11f609b40da42579e26095c7a749f19e92594c13d42f58a3a14f44f9953105ea078a4eec60f0511185e37a861693ab499c18549c7854a008430042e385c63f0a1ccc58307310b8e17184d31f551e363bb8a0085c70b240a390290792160c16485e30bd609c45009013258a14741a0834b05163fd47ea82df0b420b8ca93903d099640d2164c78d08c211941648ea1203e134c26284d11f5640d481e892b8ae62332452c2fd1f0d1d3e01f88cd2906345c3cc4399904617dc1cc42c98f1a118487d878d08ca3f0c16484b11e99033608984351af21314b1a89c71be20334244961712550b26269878d20a211947e184d113ba156c88a874f220613148868123059253c4452877513aa208c26d8ddc8593)) (q (ReplayFast.packedGroup 6 0xac46f684670a460742158c04f0732075c24081830a86151428f8005081612642fc8eab0822130c0a3801d2c0e582c2338d7681ff013c263822b003a051c01e8ddb01fe3b5c1588eda81ff051c1158ddb01fe075c1cc801d009e0ad424684990872368c6b08ee12c16119c1e48ed6856b0e6415a801c81ff0e64291814703ae10441cc8545083e03fc1f08edb003a013c0e88467075e3b820ebc3990a4600740a381d108c6119c7798399009e1bac6d783af07c60ad20e8c399028e007438285350a6207440eb86f91a12124c2468495056a346c559841f08424c3a1ccc01d0a6a14bc1cc8d0b082e12447aa44178a5e0e6400e8417095601b45ae44178a5e0a947aa43998732031c00e43e3883e3baa1ccc5350a5e2f441cc8a4d00da1244574850717790e6600e852f018a2f220a3c147009e0e6476686eb0c020e643228ecc87c312040328d688733125c00e42b58a6a14c42918bbb19ea33ac24a80c3154d007600e8d7f04571354027401d856a36940a38d9d0082013c2638da92c0a20a43fb801d1b5a0ebc6d9858129220f7c1158d40803b107c00e42b5828e3674020804f056a36cc1d784c71b5a36a4158c41f0af65844b02414789a2013a089c4151a8e1432052c1830a86078a027c0a50226013c0a384c51b51051e0528113028e35fc68b8531246e20b43cd88cd1b09044e02784c5022509a6299852f030e106c28583988227051c02787ff1a2e14c40898d6f1bd23be4019818705620bdc7114113809e1ffc68b811304d103360668df48227051c02787ff1a2e0f8421a8113247a35e42ba817d0d4637a43e38e2287c3345c02787ff0d4635c21ccc5350a66580a0a3c4d3009f345c02786a71d09013e1f081471a2e013c1cc804b09924c9c6b38ee7006e15aa1cccd170d4e0f8c1cc8dcc81ff104421084131ae2358424085a70a3e03fa1f3c4810b8e147c251854500090f8e68b86a71aa5013e68b804f07c600dc2108399056a583cb0a43e3809e35dc15a80431a910f862588147814a013c6d98d9d028e35fc02082b51b4a13643dc8d8f04ce36121ccc5330a5e3b940c384211e590ad622288092969051e0528d85014a051cb09422b882610c46d04147808602940278db31a2e0f84b06839905da3652052cd17014a105c2bf8147007a119c1f0844704563b9c29786a31df2191c15a852319da12ac210811b1ad50ad629a853119d6342420984811dad08ae68b8417028e08ac23383c9056a148c2c942b58a6214bc68c84932bcd08ae23385310a5e08ac28c8d1d0a523462115c57f088e1a9c7474147828e131415a41478456105c0a382731c2d051e15a8417014a345c299852f028e0f8c29184a308a20f9c68985330a5e149c32043e78946113cb1a88f913220f9c30243e38a6a14c4299852f07c6227c6948d25092617cc69543e3828e14d429883e30d9658d45ab46cb8a62051c36584952c6a2d3451a80c315cd0f8e40084d307c609cc6dd43e38a6a14c413981231c220f8c3518d491d22388a400c4d31bc6062474946cb8a6214bc67e96350a0e2d8a320cd2f17aa17bc0618d2d054a2b1215ace0b04e6105a115cd17082e119429a82b5101a08ac414960d1d820f2423285310b2614a429184932bce34722c9c5310a6614bcb0f8d12845714d415a880d10525834139822a8ad71084b074417809e345c3538e9c814b02942088d170a6a14cc6b784170ad610cc21a8edb1ae2015c1fa8803105210ccb0684c51df115ae20b84110a6a14cc75b8ec70872356c018805707ea201c3b18d5b1ac63a1224bc2731c15105e213842d1d8d08ae2628e1c814b345c351822b014a00f4208804f1a2e15ac3f88749092e119c7818ee10872105c6bb44978a6614bc1e48491091e123469984bd1a250f2629a85310a66586c683422b814a104468b858511ce013c29a8531085a35bc7818eeb08ce120428c8d08814b104468b803d2c1e013c77e822b0fe21d240528ed7085a09a63518ef8814b104471884171df210e46b5404f9a2e3a8402786a71b29013e02780a504d2174c04385fe84d314d429782a5091e126468580c5157902963228d17014a125c2c2804f0822239c13440a58b26013c68b8433014a0f2432040a58866109c20880a50d463b6a052c593247a14d429980a51c620fd402b8d70814b200440580a50d46354472d46418d463baa24bc04f082214d42998087092e10e42168d5b1d6e015c1fa88011016190469e926f1ca6029475e44979a2e1a8c7634269a4a61b2c75482691cad013e68b8ea1092e013c35189270b3236b2493c9270b323baa493c9270b323b1a493c585088d013e68b8ea11ade125c02789270b32388a493c8cd0c8a1e4c3fe8593124e34f48aa8eeb014a396a027cd7d009e35fa6bec59324ce37a46dd86411a7a09946e14d6f8d46345a223c4632466111a6a3d2571c61345e68b8d469ad3128c0c185430815345e71682651cca345c7868d518c8a1b2a6a3cea11b6d34ce382853103a2075c37c852f1a322b2c2b28d329a7f00f41154d179a2e38b2115c5810455345e7508d16882f14d42998057082e0fd2222c4610889345e1398db693f3148c6674319863222320dac25b036a14f42b0856902da27e267bc98318d217dc63e4cb3a1b6119c8724c858d5a27f2631c2032bb5317e6738cbd19e22a8406f872b0702) (ReplayFast.packedGroup 6 0x4eb42cf43b98e2a48bc3c042b9937a0ae20e7c4f109da05dc6ac41afa54a0d8c0fe81f7039e2b6c1dc829905462b5c575860f035e2b741c78aed0d6a1c9c2f8868b07910ee607d811103fa07dc039829905460ee45758ad7001a0314b1988c6877307f40fb8aed0a4a2b9a18ac8f311d9033618a85731f6e1314498857321ca046c024922f216e172c12290e3086a0904852859d043651a41dc900d019e438406683cd0246193c86e878b1056137425c4573862a046c06784d1098a0ee4466857301a2400a18ac4c509a20c54122827306350c5649880cf236a13441dc892b21c90026a41879900120c521dcc0cf077210442198435084e46ec7be91b100ae24a43ad87492c7220a21dcc64b237a0ee47be880b096240221dcc3b9237601cc0678425030e06744124829898a46da412cb3d0c9646f441285f31689209659e82a501a228bc06290088c97439c1dc864b201209bc92a895687731ffc41291bd1aa20ee2412c7ff2012202e13990e69013106c2b640cf819e3a847d14147885e0f82067d04704e6202483d404d815a013406740cda47a155c21a8147019920261328d5120b91ae618f813882e30d2c467411586961ae44db856905964f6c00a8171022a48ba2d7c03d006e010c789440f881e14bc717440f9e8238fc7944327a48a103c2d783268c2b0a9400f86790d0218522e1c4350a1505d611c8174877b523c5f8436ba9de56f436e432d8352092c196432f8be200343a78b2f07164e5c37e935e83330a8c65b400d83322f1400684f7179100360cc8bc5001a126427d8bb4801b0cbc0068bab0e620dac571806d148e080c1de87e910de1f9443d8199178a2f2c27d8bb50a5254ec5e68b890ce638921b5c199178a13ec5da85230a5212645e38bcd17961ad4405400d83322f14006836a865f06645e2832f06d713fc571432f865e00345d5432f867e2b8c1978bc9104a2ed40cc84fb17890cbe4148199865e2ed41b585c317560664571832f0a0e2ed22e1c809065e2ed40068ae305462f2c73485c290130a84523432f90122f24418832f0a0a2b8a418c831001a2b8a418c8090a0a2f22404c52910122f323dac81307021bf4ad8400d801a1ed45e4400d85460034105809b24f620a627b8bc48f6b0a8c5e587b50a522f32412c3351bde2e62409c5f11161202e0ff833f0be232aa404c80909322f2a404c48d17861ed45d5832f15c618342f881ff176507863938809110a078435788990e064b8a404c72710da225cb17480396820e1c400d29f25191ed6952829916ee183c5a0886b10f617c41b18727282a148c5e3400d8f6a2ed45e585bb041613ec5e28501179249f40068ea30f9709145ce47b597962ed43e58ae300da0a645238b7701ba578c3da886904524a0c951880104962e7a400c36b254a0e345c48331173213eca528bc48f970a8414c8a471cd22dda2e1c29916ed0dae2808bc8865f026c5d5806d148e05bc0cc8bc9065e0cd419d8b991712529434c934d2b7a2d541148b7717862f8c06e836a865f1cc40368a4704060ef43f5881f0b860fac1fd832f178627345e545c38e6201b45238203077a1fac42681991792170c97e8bca8b8758d42e1819c865f1cc40368a4704060ef43f5881f07d60fec5e185d9065d0666398806d148e080c0b7820d1002124c24c8bc3176a200c1de87cb0fd601cc40f819909a6191c61f829d07d617645bb4803866a391c5cc48019026200419d815917112006782807310262f2c398806d148e143c3e587e70fd22f0c442886f091a2ed4ac985bb0e061abc2948159179a19cc5c447cb81be0ada3e3cb0d1e911f0e0ed87ca8ee7082c9f147058e62318a37cd37503b11bb631f81e28d971b2c210841f1f311b2e8f384251f1d0d961b290648ccf25c4814841b1e4519367fe841f200919067928f1304e23c6a311c50112d5017e02f848a8c0b304c4748aa88b8f141c27d8b4a8b2732f46788aa119d22ed46758ce701be19322b5cb1d0a023cba2a5ccd1066a325a2a3cfb90ccd146628c84210836423229ac8bd21b514ce353903e8a6320c46bc4485806a50a207cc48501f114be17589008a333ccc2098f348a1b0c8409b4285841a0a12285c433048d04d61fa85390046111409a40e58c1a10fc23b934b01ca0fe2261c217258a48aa25bc0dd10ad12d650a8a1085231c5c31f829126a5125e8da91af1ef6049483d444795be0cec56c4445851a0962218c487080d105e13f80d70c450fd6147953087e7336c2828b32803b007437643e3803a4a221e4c01d2795038e00e80e2874b00749134399803a597a174c01d07490ad600e87728563007443b4269803a2152030c061282108ae3ab8e590f76332454a94170db6211c0e993e483af340c5548bbd198a1cac0e8c94b03a633720a3c0ad1849044e03680d081ff16342d3854a809f0b3c7b6401d9d42013c0e880ff003a051c01e85350a6214cc2098113096e12d400485491d120fd2089c14703a203fc209801d007a14d4299882510521f0c3fb854707e5013e0e880ff009e131c11581471bc609a408984131ad63be421c82b483a3013c0eb83990a8a131c2a1822b028e0f5c00e85350902147c0c180050bf2102c26182e909323aac0e88de31ad63bf40c3846716910746027839903ae12040c185430a8a147c002840b09323aac1158147003a))) (q (q (ReplayFast.packedGroup 6 0xcfc19d8b108ce3033c178919e8cd70bbc17690528caf183c3b3876f250621cc4ee8637093f08a424f4643a8960cfc19d8b0e8c5f4b7c34988a68c2f07e41018a3e847b155c2b0823d1c9d181e1ad93a88bff0b5c7da445988b2122a2d7c5af02963d140188fba80c3064c0304097819e025c01f8fb68beb30c41cf8508865b4a0c3eb832c8b9f0e3410a45ad8b52354450345a993fa169e32281f30c010f763ad87f12bba03141ee45a38bde1c9c33985a7111218bc37d85a28b4f19cc38186fd110632922d1d29f0db1164618492fa84c74544335826304de3f9a28dc4d112ad142621a94a30b2a09144ab43c987923b9226dc58d1a8513060de956d05d60b5486444bb80da4a943a084aa88eb383423a8e13222511d61388a7c88bb0224507405f80ca017a22cc0cb1ff10f360c4893c87931fec3b1890e813f104c04f930729010b2e10587731ff2146a084c0210c8a14a425540878c6649cc7ba402b80463e7c16540218a52021c2e982a50042455437385ad0b9e15840f986f102120f2434c85910055021e04382a50bfd0f2614d806d1cea0a942f1861683e70f341e486eb03e611642ae80d1026111660f983c90de201b408485290a4e189c36e93b900c61eec7ee41f38dd61914378802103e5100663787c518f10fc6303800c879b190c1e643db85821d5c5d743cd87b600841e683db8dce1b8c23a8ec4879314a4322841109561bc4084806d08221b749dc806306fe031c1bbcea11ff50aee32284b88463160c8d440a5891a02920f6c41128fe2422013c0271e81045e644894d0f61000e08b82310006109c278842f0936126426a81ed01a225f208bc0030a46123408b42318006148c2468231022f574422c95c30976150c08b42318462126c0684231800610bc21384f1080212346ac853f082208c409f8003085e12640f64231827e462c26d910b0e3a142441b879b00b240020d7c0431f9100ee020803f26f900e62f989f08007131c24d801f035e1a044c884ed0e2e1c442a185a703d60794764937102e61264294800314420b341af92a50b45000e263849b035e1a0426a84d10b4e3b24294852300063a840b7800d2bfa007c4c882cf09da1c5c38886850a8607943368499091a13c426d84110076178412482310072558c1ed803f06ee0aec1e4901c86ef45e41398ff08577003432b82b928fa20b43be87c902920aec0d483771a4634746878ab90e5a1afc41943db8b520a2c3744231859e13041ed87f11046013c1f8904f21a208c487043f1a8fa4354822858102461d2c86343c981822adc5598ab9155e29fc39685f10d6a18341d383c880770b3c24684f10a7e136c20892231c123db426083db0fe2208c7f183db0fee20d43f888230a120624870947d218d000e0d784c709aa148c24684f107e2488c9438003010900e67d3904b04e6424a001c4d509a2000c01c803b00823eea001c4db0a7e13c426884d5059e1044001918b1c123db41ef87f110460284a3e90d508ce3ed2050d10f08ce3f02001c003030e10e425740038822142441b88350efa1d8c3fb80010006462c21c91fd01020282001c00325b638dc6ba81488007000c1ef9562814347f472a80a087e3131c24d801f035e1a044c882cf09da1c5c38884d509a213c429f84db082217841f8843901a2442c38e897d1eda1424ab188370efa38da1f8c43b23163984885897d059e10447b695632906062480041af89a2169c0b7849b1d9212642948523091a11746b2845707e217d45818c3b14521cb414c81af278e23da2fac4f101a240022d4d0f921ea432c36f90a887e314a42d3816f093619b424c8523091a0fc22d3c4c709dd168e12982a8898719e42cf41ed898614a4291849b01a207b427889850c5a09cc4e244c3841a519a1f8c00d2bfa07b41f88c6b18d23194b288a6e87e3050c1c283f11a3a343c55c81ab09850fc61f881ab2a121c9c55b8d0d0987037c2fa43f19a362acc68480c107e11176268937125f610ea1d4cb2f16a619c45a642658ac215646a140178da211d200ac6470866163c1f480131a86455418485a30b4a169c00a8017095600ac08e810f05421174a1d806d09a20fa40089267060e275446c81cf8dca270a00bc4c504ca1254219858f1a860a84087811d002a169418481cf07d2005c009870f09a2275493383070022236429489c284cb10cc2c780151a86169c93384a504ca0ea4a4f84c309a207221d4c265086612942c78d430b5239aca4f42658b1e10cc00a8d43254a0e343a1839308ea148c368408596623274829826520c10056219858f1a8616a42d385a50b46455441283e9002e005400992670ffe16dc268882905420a64255825d0e1e4a943a184750a721ac47278085123230dc4fe8c3b11ee1cb41d4860f074920a6219858f1a86169c2d19155104a0fa400987ff106214a4219858f0ffe20948aa882907d2004c14d825d105520c6255802b0536117428e852710570e7c50f4829a93e163c21983e9002612ac2528d430b4e4554915852308b92096219859888bf017420d845f125114e60f1834f0a71202ea5185571be9193e17d93728c970ef443888d51f5225aa30bc3bd11aa137c4b545cb973656c21adc2ed06b512e64e384b88ae70c2c78a44f18a5236ba220c2a90486110226ed2e909d2185a25cc601079b3aac69d42c38586) (ReplayFast.packedGroup 6 0x27ec0b487431d460a8c728819d048a007c3b992a504820a640c584510f560e3c047891b06a625d451987c50a761fdc2e389730c22157229dc3f112be3162228c06d1ca212940ce87c303e2007c7fc871b033605a44fd82f50172051c2288483025214ec294839d060e1f2426886208fef0a8c95287430416066c0b48ff90f8627ec0ce806d003e1dcc04d82450d3a023c14c891b06a625d42e38a331b1609cc3f0c4d1131d1f1603680d10a52148c10587c5033a54fc1518245014a37441f88cf70d5a40ea052d2a5073a0a8c105819b0f863fe40ce806d01a21d0c3b98c412afa051c4d3812906c21c44052824103161f244af898f13b20fc23e4c06d02fa1a742ae8ff7122e1d4c7d647c580da03443a185230ee6082c151924b1ca206747fc953f200212940b482450482051c2418dbf058a04a42ae88b48f6322ec1398f7685730c3c15c4791a88a09148fd475f92a225223a7c33f198d192e03682a529d5164e03682a50c9625ea171c2e320750fc61f889230b2517fe1df82a886cf233c1b382ed0bfd1d065af85f116c10ba617488688e0f28e451d8a2b24ee2892142d2ab1cfa0a1237dcf0728f64982378c7290e0e5092375c07303391b9e4928507032d0b5e1ad83e111760b5c456462fa81a4d4a194c62f0651175e2b489f50bad0cce64c833316cd16ae6e2890c821b408c352901e81f3043407c431184360c422b3c28b162d02ae00980aa847b159c11e442b8856202a218c5ab0861111605784448dc71bbc51044858086121236fc1f50e9d1b6e0ff875e828b076c0a245c58b8a04da1b8c3b306e1088e11189668d3f0af4191417182e2024229cc2c5063a14e22ffc2d705de41121b3c3671a220b5446745fd9bea13f476145c786960f842e3834b1f6e3fb416f84d51f45171e1a585c705d60b4c26a8fa08b8f0d2c7da82d509aa3e721f0c5fd06b617fc7e3418b80da4a941b182a305320f842e3838d07261a7c006818b0db3030455b85f11571062e0608ab714b62a2c0c58ab88d3f03140638a3d149e290452885ef03171c9c0c545c787c20a6415192a506c6044c03685290c02171c0628b9d12461a7c0638a3d149e294430785ef0e4e2004318469f854614a430082ef05da444c2e383e108ce43ec26990508c2327644c745c787c214a4006806d0b26171c14c82a301822adc52d8ab90c1e200a2e3c06d018219cc55c4593818229ba1f0d2a502260f8429482a3200a180481d8cf70b263fd42e386a72079171e8d982ca8b270b4c7e143e185320a8c1b1806d071a0e4c300903b0b260b2417195292a760f844af869c8b2700342e385f1195e307455b81a90b25171e55c8cb11a4626b460f459381ba2f822a5cdbd2b6102a636d941703a602a44234459a99e49fc4a7436b83564c9218cc5f103c107661b58b5303b22cbc1c081d9165e0c6499a8b4e83b31e4418c8b4f06d62d4c0ec8b51054228c41f2c5f10c1e59da197c38b03f617c45d386fd21ed0c660068319167a0dac5a981d916a2126c2468a310c222d2218cc36b16a607645a8832f063228c40ec8b5106d62d4c393800d2bfa17c406093ab0f210c6618c800d07ca07645a88495169218342dd8cb487cb0dac1c08b5286d714a45a781d916a20dac5978735001a3cac4a187ea8753131c40d436b854228c41d4836b169d0ea60ec800d054228c45a892a5071e0a6459289ad15ed0dae10281d916a21cb414c93c315ed0c661508b2e83b30a8c59781d9169e1cdc18c834512f653bc34f836b27e253e417994a516922d345928af704521afc5ad431983b22d3c597926b0fd6213459781d9169e1cdc1528a31040615020ecc1d9054a28c406f8b2f0e62252c006426184c23b0a0ecc493169106de20c88ae813b061c06740498c820a940248647053a0a8c04e81b729de3ae436e8ec9091e0f944bd81d9169e2ad46858c1b192e1cc43f086130d16058403994c70631076693587e325060ea44fe82490a0a28c457b81d916910ea639b80bb245e28242828363146249c457b41b7854a0344759829d0c820ea428e809d009218a40db863f08b2128a1d4c647052f3214500409d8c8e0a8c31481b7054a124c068809d093214a4291870f0026134c26883e90f863fe42b988e10ab2570204ec6470546027432080490932518c14b8351940210644494297813a0a8c24c946312f60d1414e89c929f2171a04ec297013a0a8c4ca42978c8227f404e8647053a18a40db82a3093227241a583510a3a0d8c02482a50722152caab85610ab248f41f49267128e091c5058011060e3c4411f866d1d920a5c03c83a88a97191c14e864113fa0a8c04e849913920e441a9873f0c7e078c28e8493054a004c00d92b707d2091c2ab8595047e270c34c84cd26d2171c2c9409d85460a743208a07143e0d144bd809d0932272204ed669057a135c1814049853a012404e84272996124c36e409d8482067421384cd1f7d012632382a3054a1b6436f824700920274032842b02b2284ca5280cd1cba14042a546df8db2191c1518247009201942158a13294a003426980cd11d61eec4e946d99d8601242158e771ab91b4625789fd030a0212320c6451d3e0aec32284ab00da1b7212bc64104ae09cc1378f848157008c05587808c7303747af93610ece1bdc31c40058902128c28f81830a8a150c002840a8d0b)) (q (ReplayFast.packedGroup 6 0x90ca5283250e760aac2948591100226d47ef875f024a060626882ae824b14ec5a340f580a2191c1d7858d1a86169401680171046091407f82430e3603d419285290b22200416789b51056033c0e28033232e467c86c841b001103d600b8823048a191c07f866d0b6e049441580f509a22422092c823048a191c00b80ff0cda16dc26b890901ea091438d818d0c8e03fc26b890904ca00b406980170b1a19b42db84ff024a33042678990824b1fdc40587030ade324207acb2d162a559440540518b1a099401680d31046191c07f80f4805b191c07f858d104600b4028964304ca03d607a813a80a3090c09294a5005a005c0c0829b0b26087c41180510a0a0762028c823048a1c6c10f81810922046414d812508660ebc2c686e306c6005c32380ff2002135428f81832446033c028933506c2061c47a84551641087e3238243024a52941d7802d002e208c12280ff12d6135437784c72522125a0c0c647005a129c2c68125002e03fc9b882a92456085c2df92d6824b00b41b180170c8e208c2db818107e6558410f88d726761fa443781250c65087e01688230c8e558400b83f306c616dc14d89db1cea02520c0c02d104653ba0bdd4ef024b17ccab0402d89aa00b2050c49b0bb500b601680a10b1a191c01680ff2c86099407ac4c7132102862a28002805b134400b802d00e31bbc1cf402d8b1a1b8c1b180171046091432380ff04860ebc01683910142590c1328e4f01ea0a6c08e8119021e0144038813702f609741b086b10f9a18844c340f58b1a191cb2182430dc6099472783af06c6005c411824501fe044407a93a928d6242428c85470b0604841e640f5802e208c12286470cda16dc4c3882b06322d12050c391002e091432380ff0486126c00f949f01a20144038874104a6130a038c1e503ce01c2016c6ef0736005e41182450c8e1634150801f075e0a640508181043e00b49528743042613542688523073a005c16786791a86167c00185d7076100b632382a1094e1354411802d08660f0a016c2a1003e091432380ff0b1a090c228812501ea05cc48a93710b3e034402889410ac600b2092c21f01420ebc150801f0b1a13cc09283030cf20b344888715057e287a092c181043e0a641d782a1104609143238d6504b6287c50c8a090176063c09244f3843e06040508299075e0a8441182450c8e16dc2ff89ff0532034436889db116655846a28ecb0c1e3a94418445190460f0e09d858d1a86169432381810b220c2410f80a101fe50ec738801707820c0a161c5690cba0f0a10fc1810532191c2c6821f07820e342c8868313a2197c29b848326d24b0210fc01503020a64150801f048a16343238243254a12ac2538451057e4ab410f92fb10020b0c0f2885b01a2014444744518e26187448883c38cc24a3a15fc2990a3a09241508647254a12ac253882301fe16dc81b81df03d60f0c391870b09e6276c45992252ac10606377864701fe0a84050873d003e4b4495281df0956129c67d882d0bae131c45b40f1a516358a050c0f101421bbc07880a1054203443d0864705320ebc00f92d1254a077c2538cfb1f1620b2078c4330f410286150801f0b1a191c12180a104ca12ac72786e3254902862c6864704860a8400f8855048a03fc05092a5117e129c330805b057e244481980f0824b1c1c4ed956124b2114476540f1803e03440788998814310442c6864704860a8400f8855294a0a641d78823048a03fc3718e4f064a0c8c6b28717059e0604068805111fe03c429f84c7076202dc3688e09095e224c04281d91eda049405043b181a21c740ec83b120011c7638e8985001a03046b643b181a210440ec8707018a442c4be8f6d076103c625380f10a5521564008e4f117e0c046b247a18b1a191c12182a1003e03fc41182651c9e1b8c95295488e8316342df80ea86330c643d087410be22cea3d0c7a103c22cea18cc7030fee0c6459d47418e821a243fb484d9cce1d7a3e2c05b1aca1f1241bc4af031e27f241ac381266920ce08c8a1e90630a649b78afc905b187481b47cd904619b438d8909019e061c59687cd168d20ae04e871a90530464800482581ee40da411c24509aa06721d0cf7f07424712405c68b0fed200617f805a813f466c8b09195232e027c86c47f7927237f463f47db9476141456945db9ada176c6ff8eb1091a37aa03dcf531f1201ec7b247c9a7ee1e643b083a11bce44c23e2ce4f160518de30686368ee7183493c934a807700ec82546378e5a18da38dc3af0deb3a845054611800a2422118c58904611776062827a8b8f1bd437e86368a772cb464a8b2289530db43628c30845739cc25440af815e02dc24541d7924a075c11588a1175111ae0678f29121e4102228d277164d0ec678e81851f760bac2d7841108a20ec40049023075e4082228c6ad203d00262c1818700124fda083cf2b0fd221bc3f287ad0fd6205c3b7837f018251c439a85f307aa041c9c7931d1eea18cc30480d90fde5364920846a83174e84434416995aa2afc5318a4f0fb62a420a3c8e1061504a62b592b30db902ce2ee80b2814b06743b982450316029435680cc814b4a9410587730e863a8c151819d048a090414c818b08a20e3c3d5806d1ca212943e18ff9033627ec2918169028e120c05289a7025236fc3e4416980da082c3e1819b1ff2) (q (ReplayFast.packedGroup 6 0x4425140b5853602d20c3c21f030e06fc3dd806d002239d410f8187037e1ed42828aec837f0a94468806d002239d42a09319108e1bf4307887b042206fc14d8b7284230a6c6044187843e084415282cf030e2ec46729417108e334c3d68815047f031c118c46f1eda32220c3c835030e4cd2108c5030421087e10f85050f2d087e00882a525210846008806d054a065c5758b6926d62ce20e4c1190b5105ee18381c913c225d20a6c8c3197d02d65d085ca80d7005403589c709a202d4a2341118c1a183c61140b5823601ac05a8fe9084e047414d84c509de0ffc0f2852d0a1502d6008806d054a05ea035c0150236047414d8247002201b409d84c51f7e13b491c84ef0d2a07942964053a072224c2578ba31401004608d829b00a6004405a814d048e3b24a9c806b047e155c2b0892080d701ac6e440b580a6044424d8495023602d2008c0530222126c24a811b002202d661f94cb048d0046029811b023205340888667002202d4150806d09a2134c0c680c710e1063629489c3073e15ca0a6c49b00a61254a658fcc802302d408c849b092a0a940c6814d080e10242ab8eb500220fa4800418d80a6044408c853f0236138426984c503e6199c3a28273092d03d61bf800c816b01b40ec8507022102866698c1d1a1a07fc70240538536046424d82a1092a01b4132818d1cde356400d825d00a625ec2d440538936099424a8211031a2f6405a8d5900a639bc778801501ea044408c82a1023601b407d80a122160d74589818f1611063624d82651de200540888119092a046c0c68ed3244612820c6c49b04ca3bc400a81110232046c0c6939112d209cc4dd418d82220a84036897b201e0632050c01501410446150849b02320a6c0888c0b092a339c1528cef197a01b40068f2b0fc64a0c7a4824928c616a2088c359022107ce15280210c01044608c8495046207cc14d806d0936044457a8495167e039c15282a1165a1cc45a2811b043e10f4a8b849f0ee5087e24d806d02220a84596833b04620a6c08c84950236442c1ae80f50c06087a088c2310232046c80c849b0222046c24a81190542099491184570a4a1b4445c8832822308c408c849b092a046c12394cb0222063c41b922306b908c614d811909360a8424a811b054a005412382292996087c088874f0be6134c4c4411181f608c42948110846346e47bd91af200e00c427f8862843f01b41528b2d167e2d1457a873111f503d60d080f5231507ce80081dda44627f20e2c2c923e906ce476831511e1063603681d9067e13ec6664095aac20fcc04a89da830f0a945ef837f19c9060e460839a8303281c356847482ef314c0d98ba117d504e65d7814318a5044615287a50d3903fe08e8545095502860508ffd08423c62069c411234a00144dd40a1813e104430891a4813f07cca57407b90b2439203bc27312e6014617582d320e100ce036801f01ee1d1c735402d897212aa014c64f1ff204e200bd011067a111a001c4c7002e1634323803301ea014401680d301fe264427684ef0e161c4438b81e503ba07ac0bb8003094e113c4168453188226041af8302802f191c1218033294a0144219802d002e03fc411802916064dc497d8529098e13bc04f81e5175a0db2019c0f50066014421983af082200b400b8823048a191c07f824301420fccab088b302220b3c33f80771a8a01ec01a8f970f92065c50e407b8e6a4d3a03bc2cf006601442198411048a191c07f82430b6e01dc0c4818f2bda3db403d82ff1e6501de019805108660ebc20882450c8e03fc12185b70e3608c47588077044e3db43c991251be6468a088c82301ea0284323801707e6014421983af005a09141218b0b02220cfc38d8187019e19949b185ac822355841f984111a8a0dec50e85f329dd0286019805108660ebc208802d002e208c122858d0486135429480a102221c6c0678231030e06043418d651952196c64f4181859e26d430181c522450446050852909aa01440198433075e104401680d3002e208c122858d04861f1416789b51eda27bc895875f0741028626385230a521354028848d002e208c07a811100661044323858d0302016c16780a112f621c41d5901b11aa29ec06f860d1e163db44aa82830665028602885430a46123426a8529098e060433089f514ce10cc1d7802d002e208c12286470b6e1c6c06780a1030e065c8cc4181805a005c41182450c8e03fc1218303160630c416c40f58066014401680171046191c12185b70536126c07a956113b6183c1f98e75012a15bc1728593161626d433f836881eb014424d8119053600b400b8243294a164c2d640f199663eda019c4d5048a03c438d80cf0066061c0288433075e104432380ff0486436c87290ab0b021b541ef40f180a210cc1d78411005a091432380ff048603c407a8f45209643d4854845f098e43e207ac62d01ea3ca47a782e70b024bdc2638f4a81eb06bc07a87fb07be160482990b3220a117c263910e81eb06bc3be87631c6611ac1738e41098e42ba078d0e921d643c47a180370b0203c41ef40518c8e00b400b8823048a03fc07a8051130e2c0c33f818109ae1b9c157418181ea0ebc0168245109a005c41180f500a22c0c33f81971046005c07a8051130e191c016824501fe0602028c0510c8e16346a185a5005a005c411824501fe) (ReplayFast.packedGroup 6 0x5dc2498b430c4e043c179891f054a04e477a80dd09ca046c1528139018a3bd20bbce47021d04e60878e470236124c9dc411b8236043c93691fe8237592c087411982b2186a087c11b130e01b447e810f0231046e08d8bff02ee261c03688fd02720be40698ba9065e3314492810f0be2148c6e94177853a331a09cc11b17fe0a7466385291196261c03688fd021e2ea497e884710961e0c3b681c11bf604fc375411d818a508a08dc98700da23f406e810f0236189c27288ca823714a45d4898700da23f4069811d198e320434583a305f21c9409c8cc5092632fc309811b0a46330a09ccba905f2261c03680a911f9046e35a81ab023504764c3806d11fa034c307872d01ba159472e411b81ba0ac41f187bf0626223208cc33502320dfc5cb41198e6201b447e820312da0eec3f5876f0ae20402087c9590182373a069c1f704062ea205fc0dd01be303205ac5df25d102564d08a768107130416880cf05e20b6c863406b8c8201ac7508fb480d700443228eab24a60c14901892280c73f6c64540279972108401340218e3e1b32008c0950106228404a808300da01ac0ec82a50022347c1e787eb0f0e0084633837900c600340a181c30a4e3462035c0b500d602fc26c81f300d6046480087b90b5102fe0368021132e07cc0359001053614742d440b5816a034c15280110106025403682a119260dc43f4886f0fd6207c05f849100d6046c4508d0b0c6e16dc21d83eb0bb20a6c60d40d3802201b415295c4816b025404180b511420a9404a80830042004463c837918e61fac3c38011054a008463c806d16d253045ed40b5812a02fc24880830022034c05a85f32bae3de414d8c20816b034c04a80bf0922020c1508021002201b415285f306f2263405a40fb86f24132069c0951142020a04ac08305420084008806d1dba025499a40bf8022020c03181f3004201b436e864b160e17cc1bc833b0dde467a04ac37f002d020e150801100da020c59b802102720a9467081f319a20cac2f9809500220a8404182a519c233442f9832b00da2cdc01081f30236265c792818f200d025608c8fac810701b428281d900da0a8428282a516722b7c04a893280c70a84010806d0022020c0318c8f017e00841508e6c817f020c03182a10042004403682a5191e26e40df8cd28107018c150801100da0a940418c93017e22844dc8cd519a63f6c98040bf99a234844508d1f2522152a041c08300c60a841be408380c60a840108011010502d62008c528107379469b406380420a940318cf705420044036898d010631ec63e829b09be2fba041c06300420a9467b829b00420a84008806d131a0a9407d808318a631545f2860f174d020e1c0933502ed018e15081f30042018c05a85f7070e020a05ac063054207cc035811b054a02d44dc81191052401c2d480d32446124466440b580c6004415280b5114234d205ac37900c60a840f980210be6020e1cf919e80c70044036806301060ce41bc933516d5020e03682a100220a944dc8ce319ca2cec1009319054a3394307821080c70a8400882a501060ce40318ce1055e020c19c82a5054200440318ce10e4e17dc31a88730f0e53045d7406381060ce4031408385420044036808300c62cda04ac60f05362bca041c3870bee0a84008806d054a4cd45b480831cea56c2041c06d0c1e0a6c57e4063854a0a844dc81f300420e7c6188119202a031c0df8bb080a71414582402181060a84008806d004209249dc864b00c60dfc99f87e50f5a37dc36e402180a6008405a405380a60a6c08c80110542164c2d440538232020c00884a308e202d42a6806b023603ec04a80528143529409d40538cfa16bc12380530aa613f448185e104750256036900f0275020e0368011054239d415289c7010616dc21680a102320a6c2d480bf1d92287c1b18094814312449118083085a16dc4e3841105420b3c008806d054a028405f81871d9255842f9806b023603ec08c824300060d7488591330342497205fc06d002239d4152896b11aa357c4bd40a185420a6c12484910142124491189c700d620a2050c01100da0a9400681d90142141410f40838922271c05a806b002201b41508119021e047414d8fcd0106488c0e488290b5a0e444b780bf02f253ba0e4c4912446046c03585af138e462c20882cf002201b407d818706ba442c11387990ec23dc20c3c00d196e1eec33d40839f9a0a6c08e810f02320a8405a801100da07242c982391192061c00885930922271c20880b50a9a01ac08d80fb143e12bc50080832216147c28686e48107287c16780832b6a021444982fb064d087e6688827250a3caa0c3cbe3196e4cd433d40b5854201b40088e75059e0a9410f8187016a34d45ed8ce104aa1fac3f288170f5a08c4208823f1a3d08c600882cf00da39d410f81871e6e02d41528d3517b6338425182550fd64e543f287ad102e1e1c00882a508e2347c0638c89272e516c236846f0f3e1acc92040b58022061c79b821f00da39d405a847104622ebc671832b19a21c9ca3982af0c6a068c439886b0d661e1c40b87ad10f6516c0e3846d04fa06b492088cc855f183c14d8c0684630044ad88ba10dfa0a6c4098c2c816b00440c38f37043e01b473a82cf055e104405a8baf19c6335c1958cd10e4e183431a887310d6205c3d68230855f))))) (q (q (q (ReplayFast.packedGroup 6 0x38e480085011ea9004e05c84a30c320284152801f002604ec0478129015e1b5c0cd40138276028432280b70026281c4fe941b2a7e01943248442816f028405c82a5003e19140948171085617f42b0817303ca07ac36b8153016e40020b9c6a12aad05c6a9f80a082a727ec2b540978276053c97281290c8e033c050817d0c8a0a94314855d200a09043e78fcb140e025c7db87531c063fb41678649069617420a7c1290276053c05c8645019a0a7428e90010ad5053e09480a101720a9400f8173280e038438b80af094504ee15285310142022411181298c8a27f2050c0b9054a0284030941100ca04ec26484ee81430a9414e8241054602e40398129029e02841b183bd14f625ac7b1876d0fd250bc9dc414f829e0a940948d79053a4adc05c8645160e27f412c851d028a173c0f8940f20021b720a7c2a5025235e414e824105464adc05c8645059e053c4fe955704b205c43778d64829f0b3c0508b028253090415180b90252046c09d94a50c4504a615292b70c8a494450340d1817203440b7856a81a3398402484d90f8602e4251856b0252100cb1a871109b61204290852b135219140c040b9829e134c0a7923d054a126405c940f002a16542ad82a30a8a14a40f8818d039a17d205cc2a5029e034414e923d0b2a156424982a3003e148c294870f09a6115c2fa87c31ff2270c0bd80b8829f070c323829d030a06ec152849901a2053c249801f0c8a07240be808f041a054c04481770e8e008c0c9816f02da38ec4af898f039e09bc1398963000e07740f9807708d107ce8f391790ea6424a0eec6450d5a07120e7c52f07e205ee0bd830a8393070c32381bb054a126424992b72aae158494a814f054a034415282a312be2e0c76484992575070e24c814f0546046a0ddc14f09320a8c08d82a501a21914704841f1401061e3568a00830b0a9424c80050926488c068814f05461914310811a82ef023c106845c829f126424982a30e7e0a940398647053a03440bb8dbf00ca102c322814f06a627f20bbc645054a05dc8008aa119ce32f460589fd107e092437c41778c8a07720a7c645140d049617e8396821f165437140f381864f52055c0ab01af004455540ab835607dcafc88ef0f0a1db49d382991829017e0088a948097017c122805f04ca043c11b827f00da02ac0798b4301ae012c09281c30e2e40b206bc10f046e017c13280ab01e609fc0368b4301ae0af44da81751302070a092c27f00da043c02f8265015603cc5a1823704be012ca1c81c303d6316a079c23702da4d240a7869f0e2e097ca1c40ab821e08dc02f829b05e609fc08d801b04a202aca3f822a80bf043c11b8247021e017c079823711a609fc03680d702ee03845a181c3136a097c092417784fe02ac0bb40f3846e234c14d824700c2011c9a6869f01e61c5ca1c825f13be11f495b405f821e08dc469829b04fe035c30f80ef00be091c0708061008e35e4191869f0f020bec17f862b029b0d1c352847480bf043c11b8247021e08dc07788d304fe01b406b80e100be2d0a092c10f04fe035c0c3812500bf070cae5805e824b08dc469829b048e504402390251b89012e087827f0156035c179823704ca0914001825f060a0c2c03482250aea162c2c78a1f024a012c388891280bf043c11b81c3136a09fc05580d7030e0a6c179811b163e017c0dd8b2d145e2d145918e4d040630f435b86a51139017e08d874f0e5a2c7c08789b5037617c40de8185039205343128e6b1ce6097c31592c50ac23e1402f840c839307243708ef4839318346608c9b1fb21a2417441c384fe035c08781c9057a070a0e4c237064a0c8c183871703d61a0433f94391396393a055c10f01ae01b401581872a2a0a6c179823700364adc05587170e26375c20b934d0aea0794123828f0c76000c2c781250a522b0a092c10f061a12d4135845b143200dc0dd8a0d045e53dc3d140ab8a8a043c11b829b030e4adc128801311a61a6c05580ef05e61a840e4810f064a049495b82470006073c185412585564adc17d8247023614a44a982570e76063c09241c9863e1a5c123858d060a070e294839a830f08dc469816d2692083438b818700261a8434d4187a6921c5c11b816d0d3e234c0708c3504be0994123402b821e08dc202934925be1c5c349802b0e1e3172036c18700d906fe9988ba883770d8c4da89e8830f14fc0bbc29b023612aa036c53f0c4e046c0878c15123e2ffc0368a5902ee57843f48c0f0d5a21bc91c85c7095a12f45ba836f182105de5ff837f16e9046e08d8177030e0a74607418782ee04e414e8c1282ef05dc09c862701ba046c0c3894b177213dc5de4187998213dc66241778272046c1528fea8273043c09c816d054a124c14e818702ee2a545228aa30e620cec0fc837f01ce184c53683bb0fc64a0c1968289151208a434f417782fa0eb43228647092606ec06980dd1cde0a94314830d02061d9c94181bf050e092406888930f3a05da0ddc0dd0dee184c0dd41bf81ba0a2498886f7037732fc4a58bb6830f29645ff8b75181a217c398837f037504e608d8139023604ec1528ef50406518c087829d123e0c3424988c30c2603743238645054a18a406293a70ece4a0c40c888d050e176402e85a1046a092490c885d02ef034448e9479140104e659684ff1981046e08d94630236) (ReplayFast.packedGroup 6 0x6ec1da81f903b9007e0d781c908ae0b8422e801e80530a8c108401f84161e2428084f705b6070c25f816f06c654fc93d8029027e054400f81dd073a1a8434386cf033511760d781c908ae0b84280845baa760b6a22bc1af066b14140e441af846a055415181dd04221ecc1b18ea31d4227f41248df70369055634583a7066e0cc419a82e106d206ec0aa820b05460844396838d065606bc0e48299063e183c15886bf0a46066a0d7c1592a7654fc28b415586620da41c6832b03ba06a4151821106c6055414c831e82ab1f7c3df824b2a6e0552045c203043d00ee0d78485007500460088550803f007c045402b803e00aa04ac011012905de00f8176805b0044016445580221f6a070c01f01c105a6008816888a700442ff44518022185a227c0110db10f6e00883da87e300441f843b980220ee2220c0110881111e008949e88870044298429180220a42030c01100c110ce0088b8281470044051402f802200ba215c01f0b3d10a6008842888170044a08440980223c5a203c0110fa50a4e0088292880b00445384403803e393a033c01100cd100600f898087ff00444ad43e9802215721f1c0111ea9006600f801887ab007c34b40cb803e032a1e7c0110ead0f1e00885cc8787004483943bd8022534a1ddc01128990ede0088a7a8763007c48843af802251ba1d6c0112575035600f80d48747007c47f42a980220aa210ac01104290e860088a3886fb004452a437b8022238a1b8c01111bd0db60088a6886d3004453c435f802229aa1acc01114d90d460088a7486730044513433380222a3a195c01115250c9e0088a3c864b0044529431f8022299218cc01114b50c5e0088a56862b0044530431380222b0217fc01115010be60088abc85e7004452e42f180222afa174c01115750b9e0088a9885c3004451d42db80222ab216cc01115410b460088a58857f004455442bd80222a0a157c01115490a960088ac685430044568429b80222aba147c01115690a260088a7684fb004454242638022292a128c01114bd08fe0088a24847700445374239802228fa11bc011146d08d60088a8684630044521422b8022293a112c0111445087e0088a4c8423004456a42018022298a0f9c011156d07c60088a2c83cb004454e41e3802229220eec01114a1075e00884a4839f004425341cd80222a5a0e4c01115a5070e0088ac88377004454f41b580222ae20cdc011159d06560088acc831b0044539418580222b2a0bfc011146905ee0088a8c82e7004454d417180222aca00fc011003d01ee1678143132e033a028c97300a201ea0a9cea104ae35444c5414f817e02aa0a4c3c7256234fa095d1bd05c245b208dc8bb0f6205fa069cfd3215a09cc89a40bf82921b4c06983b302360a9405f849303ad02fe0a480d30766046c3958381076e1fac40f86d3054a128c14e814f017e4efc095414f95422a8c52c91910a462a9a0a4c0d30766046c152814909260a740a7855d02a62a84522873107aa14945534153817e1c120a7c29d01a60a9449f8aad1782305c0608f0e82930a7406983b30c4e046c1528149177a2aa406086048293034c1d9811b1141034e0a482a317520a9454a8cbd0186332406989250bee1bc46e98523198905261518529053a2ffc1528a95198a189c65e80dd018a1392095c2a50aba317a055c0ab01af004425540ab81ae33fc5df852919de341409580ab198d04ae0fc812b0df60e0c232939481af148c06b85271a09035e06b8d0101522efa075c003048d0346138826f204103262e282bd0a7902de0b0868d04d2195418b40ad89a200544ab40a1a33a02dc05081bd0a36470c064846720260b2405690ef05d63e5c9288f828193146c8e191d50c8a0324750901308c6473c2e98f6b12ad032605081bd031247540ec819d1aa212c413140b78a36470c05081bd08f643ba050c4d523ae1a9c8ce40598bee092c06289f080270324009403fa1a63fd4139918e8027028404480d12c2e191c3228a0104461914323961701a202dc500829d028a0d4c00982a3023602e428088eb007e01640bd40d18d5a004a02cc67f01a100fe05b803f060203aa01fc03f0192585c322814900b202120a4c159014104d67d58273213500fe06496170c8e191409f803f140203ac02cc29d02f500fe322803f04e6004c02c86a50f21016609f80ea807f004c35686450c8e585c48e801300b21e643bd803f01920b3c05b80a102fa280409a8e551fe904d609f82cf05fa13ac720903481d702dc17e82cf2c2e09043238013014205f407581350d5a3eaa09ac64504e61ab484d40eb8c8a00fc0758273026a1d4c0909137079a052418785491bf104d632286ad231d03ae322891d290604843568ff481a318540098647023619240f18681016e0284b0b82a5003e191404487e10816110c2fc84e9090203ac06894a32215032612080a1017205b49a987cf0e2e032434f8135088a4b1424584a28277082c0da41358482028496f80b701920bf43e7830d2c2e191c3228629140206cc449813b0aee279a064c645048202849a9870b25be1f3c18680b72c2e02e409a81b3112604ec0648471094504ee3238645048202843e7961706a104d61a5924702530d2c09a40b78c8a585c3238180812f1a9c1a340139d42028405c8645054a004c0ca814f012e191c066864d0b52)) (q (ReplayFast.packedGroup 6 0x50740ce84e32a5204fc254817082c7585c76180490c8e191414e86490c7e2e740b581631f86407c35d8d8901420b3c16982eb140204d41a981651fe905ae31f86490c8e19148f391130d76362405082cf05a60bac500813506a6463c0b2c13303f20c741624163853a585c76180490c8a191c05f848f0c5209cc13690c108ea0d4c0fc84dd027310ec61f814e825f12043b292391562150c32481ce813f005404f900113fa3edc00190090b0e1ddc77b8fcb200e281c2f58e151fda0f84328812f002a3ff2097c79f05e61e4c1888ffe820b02ac0828086819b03340eb4105820a12c40cd41059406398457840cd8172128a05ec2f7019d02ae04384d30199021e04385a71ef5021e2f186f480671c045709629026d00c6b288c64804f009c15180311e0a08340cf849309a605ac71d80330272191c61f402782b200c4782820d033e0a140b58087001a14a4013801528fe06141849297015631a462c898328d502ae2c885b7017a02ac6468cf113ee0e24198869d03c102f6a3f860703d9009e2948087001a00c414281591e0a04fc26985430a46135442980bd187e0d9401384311b9502f667882d9049a33aa043c4d30a520834018819f02d639f40978159050a3c1405e8086819707cc0e240bd8a8606140eb84d51d420a6c2cd848303da4ea4a3582c506b633da043c543041a00c473e812f02b2061414281d701561354750829b09060b1404383e9030a0f843648532810f17cc1ff9006806707b405f4031806211f405c80cb03ad00c604480330172075c0c98047041a00c2019c1e7254a05dc0ac8529281100c61208033055100760b18529003a333404380310932058a018c00d003a3334018808789f632f2018c5e719aa00740e68ea113720e2c0609015073e54ec6ff401d803a058c91c84ad001a07342918529199e33540d5958310821e24afc401d82c614a40b18523199e00c46698499197a0d7c60084931996184c00686df039a03746418cd50d6a00743b6881d020a106c2ec4031806214a40b14031801a058c4fc8c830d1618a42ea8cd506be300430783a702c61ad41d2801d056216ec3b6803102de32f2018c1cd01be0e9c4d589af0dbe06ac90f8103056a0e6401880bd02ca021a1afc00d02c60a7466981cd06be333c294965119a90d7e291816282df123466541639d720034668872f02c60a74600934106be026c0b18647091e332c42288190bb20fac024843a82c70d7c75c8163180233446698733039a08148c0816f001a073c1fd9635245617a42a084ad087a333c6ef884486bf34e4668416384fe0aa2043c16307a1014e1af8b8700a611c41f38c5501be312c1ed80c30a46314c39984e480a7014c62480870a0e2c12043c441189e31240dc8b8707ce315462485bb06be3c142038073010e312a220c4fb1891101e2038c4a80a731342208c4d00a6112c62783fb2c6a1324728444b891a13dc6294441891a314a203c3e718aa17bc2948c5687cf0f9c20384931899101e1af83e7170e101c62580f30ece20e42918ca2880f14a41f3cc53037231243978b8706be123c6258c4d0186037c27243a9a7e605bc1fd83a909dd0f76750901487b70d7c6288c551896313475d88210ee203cc5c3439d81be3da21b7c6fd06dd0dee06283e286e31cd40e841dba5a24a8c0ed93de82c303043998160866b05b43174167882a059a079c1f701e50cb62c2867485ff1ca490b42f3885a0f9a07cc625104902c605880f885e3191464342e99d4600b2035c06b21a90b063c88f9a853706144cf420f8706083a01bc03707b907b60f68c3e8017002c1b342698c8e1102131c57d19f108d601689ea84430dcc19641ff818e113a0fcc6490dd907ce212835c81170f3c160808b07b506be18e86e8833735442d441958e5a18c20c8c4f10b31009e1ad8026830b30e401641098212179a0b8c00d07c6030439787b702e1055e1f881319e7e04c2016c64500590546728809b02ae05446bd8247044210ea0bdc0c707c5058645481d309c90556293828f265e0612056c0ad21d104667ca8435038902de14e94c4808700f40218fc480530d8c24c8523091a00a417f829b05d20bc439283a70d1624dc35a889104d2183c14c82f280530d8c05b860d005205c435a81a2816f1c941b181f3045606541538839112217dca0a40298c1a17bc39383631fb24a84435826310f651b46a7817b071a063200fc01f10ea046401482e10a0e0b6c2468499036a0c4c108860d0be63f62014c119016e007c43a882110820a8c1088523036a066c0b0802905b603940aa81c282c317cc319415583ba13ec16d848d062618340fc844b0a25046605b81c9066a0b8428084f705b6070c072c20b013649ea014c5bb005102de08c845502320b8428382db016e126410840b782320b8411a8155003e06ec1b184070db61f9c410888b0a0e13fc291819b05b6123418987d129b61dfc3f187eb02c207fc39888750d160e9c30682b1016e1af407286af032206ec398857f0c610646291819b0d7e0b6c24683130c1a07e41bd83711156064402a81af0b4211da0fcc43f036906be35e878b0f1e20143ac925f0466490c288847e81cb148c0cd82db091a0c4c1bd83710b3a16e43c5880501ca06d208cc11903923d6428082da82330e7c22d84fb038605bc08c401f846a05541b187ed003e) (q (ReplayFast.packedGroup 6 0x2dc422885125061fb4a17836306fe19140f183272c2e1f1a05bc06f0e6e081c2a0406f80220a8c03780b719b214a4151801d002201bc17380c5053a300c06e8cd70e5e139205bc2a300220a740378c0305ce037400e80c5016e335c1d79422816f0a8c00e85f7002201bc17380c50c8e191424c80b9197e3a8458c8f2480df0a8c00e829d009a01bc3b38819016e0c5c06280df0196301c24c80bf01a6301421f8479082a0a0c5b940d3853a0a8c05b80cb180e126405f80b900de1da43d6801d0c8e191406a82490a4a2dcc4828c0881970a7415180b7062e0074037876d10961da43c187671032004429f84a31aaa191c322829d05460c5c062820501be508c6049617123a1044026862928f2217443092190ec239ec065851d01ce2e547eb80d308c204647e740e7ac2e013407380f38d5a16b2073c2410546042a065c317018a287c0d98363048212bc4fe8719038e2dca05bc06f0ece206494182a3003a004430980e72b3e0a1c98891910bb24edc124843d01e6128c09781e5016e553c04d80ca825f004407984a308221dac3e882a3003a03140978ea10822013432386450c522474a3c88610ff204cc88594811c1104ce02e804d0b3a104431486470c8a2474a3c885d0e920fe44308761086a12bc40484f90b7a01f48fe84cd1f8104be02e804d0b3a0a8c32386450c52328466f86cf1d420aac48e947910ba1d2490c83f9118a061c34740f38c8e191424c80b9017e0356750897880df0a8c00e829d009a191c322862901aa01bc06280df01e64f5408081fd1d4224745b9812f083a053c24c8bae825f01cc02686470c8a18a42ec812f104209243df897911264c440a785bd084e16ba097c613025e1762037c2a303ca3a8424c80bf01720a74151831701ce184c02686470c8a25e4124806f050d04beae7828681ab0a8c00e80110a7e128c1f6808b016f02dc04d80cb108a04ba065c29d05460c5c9418260816f0a8c28281f080df06dc3de4011816e01bc008848f017e191c249829d05461914009961712f204dc0f281bb0196022c11880c702660bc426880d48197147424786451392032a09bc6450c8e123c05f8013053a01bcb0b8979018a04dc4e484e2826f0a7405b82a30c8e124c09b8c07091e02fc322801100de004cb0b8157018a25e4124804d01162ebc9d387690f061eb411a81b907fa09dc0b1842504ae1bbc05d416385ee071a0abc0c51812338c06e820513621d9c3b692831096150437b935112f102de0ab8137016e01bc249829d009a2df406280dd0d5a1c120abc137016e124c10f40fb81a23eea05bc7bb1d4201bc008848f017e191c249829d009a191405b81c90026031c06a842512f2095c4e4839106961bbc26981cb06a1035624780131d4202fc32384e2816f3a84008848f017e191c249829d054619141bd80b71e6e30b400980d4816f1cc405b40d58c7209244bc40b78546124c05b8363195a03ec33f82f0816f124c1bd82a3079e210a037c493053a0a8c026801d001a02dc045806f051e306c3b680c106fe1fa493886ab076902de00880d5016e06d206ac2a3003a1cdc0068011053a058c05bc2a3091e191c05f81570c7e1914761804902de13f405b85b30d3207e406a83ef0b2e2f8c377954a82c73c8460f4011891e02fc249829d0546004400e81631cea076412a87eb0ede140c14784b71835058e00880490022055c151801d0da6123c05f864709263b0c0b784fd016e1a645ac8ea1001a4e8c1c183e31269055e24780128023124c09b85f7091e004c32281571d4200447924157809a123c21280be826f123c28080be826704cc3c18847025d04ce1b193350d52149c0b9412f8e5e1502058c39f0e720e5436280b10136042c76192ab1ca20d84099863f0a7102c624c829d06c602c4097410b8c8e042c08c843a825f0d1409740b189320a8c10a839f0dde18fc1ca83ef0d8a3a842478649053a191c0b1815702ca0a6c28f8361035e11cc76180b10d7204da0b2c4d30b860d9c1a681ae82c70e7c3778ea1091e488c1cf8119053504be006801d078e1eec3f5876f00dd046621a8eb30e720a741a981f9028a126424782151d86019e03387210a1a35ca085c42f091e0a741a981f909ba3b0a05dcf271c960b02059c0131d8501be1478c1b07c63d7a026c629021602cc761806f0c8e04bc1648119017601bc3238645009a0b8a097c0bb0c8e1914750903a817718a4085814f01663b0c323864501763e64365841b23e20a742628fbe8233154c09c40bb80de191c16480b301763b0c322878c8217042c03786470c8a3a8417180c5025e02cc08c91b91f32063c0638224823301bc3238ea1091e0b249118118825f02cc7618ea1021601bc32386451ca2135ca23878d0591042eb0b806f0c8a191c0e280b30215046632386451401042e7618647087604bc05b40b380de191c32280731d42004c247811924462802037c64700de02cc05f809b03b202e4750850507c6066480240b38822004a037c16308223b0c02486470c8a01bc24994cb02d501be0b184110946191c15181630092059461f849308223b0c0248645016e01bc2d9840d09121a640bc81f9042a3a8409b80b3021505960b1816502df191c024864502d725846cb8ea11325059632384930546058c2088ec3009202dc03785b3081a05b434c961703f2) (ReplayFast.packedGroup 6 0x14040c340f59306018e0c3811d25fa081439993c100c61de402980f50361047611d8063830e018c007850106b204742568505080a0ce4b1a83fb016104760318187001e04740c68239025b0dbc499411d80c6061c007852706d1003e399820525fa59dcb2680c5242e2124422884710a24f0438186fd0c1a182c30484e50fae20e43d6881503a6075406c80db101e11b423783cb084615ec09681e30a2a11344e088110eaa04743c582b303d2003c32c41e3928a4f24226412d8432087413c400f8af6108c1e581e30f360474a6c8279043a0d0c00781fb089a20343fe88670fe20cb4384812c83f7145425988790659078e408887f089a0cb428a411d8f521e6c12794d904f1018e0c387330be2078c10281fb25fa4cf4b3b964d00c6211c9e083750c1215e43d688150ef2031417f811d08de03644078423051e1fbc13c428f8f4e093a0fdc18703c6014c1c0933c83c7061c197823883b70a6457741cf86e64cc2008c18706c60a3c008832f039e4cc41b441cf839e08ec0ed838f039e0db4008828f08b2061a0e7c187051e0d8c9988011851e061c0ed8299039e066c06e801103f602a49d381710ece0e3c11081e2851f079411c81db056e2e4c1c78b85056a0fc49bc828e856f0d8c0c3933d04710ad60c3820504710a3e14c8b6e83b70d8c0c3933500a5061e15a818703b631ec2f8872706a22e3c14781f727560ada0edc1db056f0a645f541db86a22e3c0fb828f0766061c9d393790ece310c33192830d8a076a15ac053171e0d440c3810718cd021e00380868557035c154c52901ba183c136872d27fa0fc457d8ad8854b278c3794267a00e40fc7e290211e4a0bb47cb4043808652ac87e41679636255208ac31b000e104421a852f00831a9c3568f6d23d1001e2088073020a0104a4087f124320a9406782bb02ce001c13382cf0ce2014417b82c1048244a408a830d118a0aa208ac661022a19a41638cf324a1099e02080730bf60412003c1670822010415282bb0872401c03980cf04de467c13382f7000e0b02133c0731eda0412003c2cf00a21bbc14b800706960e5c01188c082cf0aec0b387cb02ce01cc082804108220a941388267048a3db405082cf022a25fa133c167008209148a44167885e10440398105008252040b387f30e9a16241208d4a82cf17cc15280cf0082104403981051eda0b7c167826704e609c415d842f04820aac15a8167228a459408a9196856b0aacad09123022a4482020c073020a0a94067804105761044872858107be1fc43a48241048a429418d842f21ba15b426390e085573f2c0b38ffe854b01cc08282a50b02026c15d8411056a52041398f6d0fe6099c167874d048209144cb8fcb173a59042f98167085e0aaa15ac073020a0a942c082bb082210bc21c90dd05620f643f8831b0e92133c870856d04824292158c3d701e2599429a42aba28a39847ff42a580e6041415d841121ca52043f88749054a09042679129236a15b4154c42f235d0a9615d8245288d0a8e090874a854327f41758084833306642f881dc84570cfc115429d85c217c40f6428f91ba0d42144c14f05b62f0404a837119910a1e13f81f2812b0b6c14c8c1701ba053c3078bc103ee1cb42b28cf08023004404a40ff802203fa0b4c01102d10a0e008845283ff00440ff42778022190a136c01119ed0986008842884ab0044204424d80220c22074c01101d108d60088c74846300444ce422b802226e2114c01113ad085600889b28423004446a420780221a72100c011078507e6008929083e7004415441ed80220e820f2c0111721078e0088c4483c300445d241d780222ca20e7c01117d907360088afe8397004463841c580222f6a0ddc01116d106e60088c26836f004415241af80220a820cdc01105110666008822a832700445874187802231e20bdc01115d505e6008821082ef0044100417380222fea0b8c01118f905be0088c2a82d700445bf416580222f4a0b1c01116c9055e0088a1a82ab004450b413d80222ce209cc01117ad04de0088bde826700440eb40d78022035a097c011183904660088c688217004468f40f3802232ba073c01116d903560088ce481a7004469840cb8022348a05fc0111a6902e60088cba816f004461740b3802231da058c011039d022e1d1832280df25dc1cd404d8a5e19ac88b4013804e0672008c6470026004424c80b9017e585c333808b00930314060800c802302cc045806f00220a74026804900e6026c35680b1056d0126b0b829d00de022c1018011009202dc1b180cb076a1fac3b78103114255e2065c6ad009902de079804c809318a400986470272022c06280488167004425140138026004414e80b31d86137405a835503f102ceb0b801300220a740268645143e1a8c08d8ec309ba531497480b503f204f41a788a4802710bc00940b181be0374abc850515f1022e008808b093202e405894cb1d8502c63228647011602e424c80bf1d4201347a38667084a10641398f92811702dc00882f9053a0c5410f806f0162072478387eb0f0e0a8c045931104523d24124837f1d86004c04d8ea102f608dc2d48189038d02c605b801105f20a7418a82a300de022c98882291e920924acf83330c8a585c50f8391016202ca045c21f06fe022c3de92830f0e1f8c7838155039102de0378011053a)))) (q (q (ReplayFast.packedGroup 6 0x35c29489248247002c123411993fa0bb408d40c986b604aa05ac2eb0379019e16b89fc809b013487280bd2379015e0a78c1124ee329a005c00b1872015c336800b0482046414580c9016a07cc0a0874304264a940338353028a1ba492282850759046675089fd0246015a02dc4010021015e1208ea100b602d40a8813d025a3a8402d80b502a2046c0058529040e3f1426a815100b602d475080571c1204b44fe922d0109015e09681511d42016c05a811b000624744fe800b0a52090425781191126015c0a6820709ae3f146a68fac829b016c05a8ea102a2090409e41199d42016c05a81510482046409ec14d027904660058ea100b602d40a8811b0482135c27e86d1023104b6750805b016a054408d8003048225e205ac00b1d420a2c06481f30e86084c952824106a602d40f7801107c2135410480bb930a030a02dcea100b60544096805b09aa002c14581f3254a02d400882410486032402d814d11b605442948ea1017605741398207222a1074883415da22e0d6c8de41519872002a0a6c00b00ce13c40a6406780160a2c0f9874304264a941a98145016a1ba46f786650c7a1234033414d9d4204b626a811a82333c14061405b80b603247508119030a046a08cc00300b6032475080fb830a0a5a064c00b0516032495281f28193002c29480b50696159c1cb405b801614a402d85e7048201dc0ce862d018502d614581f3071a159a02dc011001614a42f3808304823a840ce80b503e60a2c02d40b5833a3a841c6856700b71b44061401981f6402a005c00b0032016c14581f30ace0d2c05a94c505061224243896f0642221a02dc00b01ae109c08c842d085e00b4750883702a2030a00ccea1005a287c005802d1d420a2c0f994c50482281c12b926902b9002e0168ea1023202c406b8471245607cc1218241025a058c02d828307820d4c0a2838d071e07bc37480110192002c93486651866156400c852a81933a8401680b108e204649158243048204b40b180d700b607cc0a28353071e0464a24852a80b7046491581f3029a05c424580af03ce077c0f592ef0d8e461c96885590192016a0b8c1192456058c0a682c30482090c1d88595087505367508a0704860532096c8930b52280450f812d0d4a046a0b1c119052a111424540838606020c008415d831e030a0a0c30706ce004209ec6d1033a030a096c003030a25e42578a010f82201c3b18719010a135c18085af00220cf46f341199d420462091c243023b1a945004119848606143bb8296820f07144d28bdc81cf141c60940d9885e16d2048c09106160042061c1d9001f003c06c80e70062030c0dd802d02f61eec09e81070a4e1cbc1b58162820f0e141b9801103ae036e33f84f481b300c400780c3037608140628835284604f406e82990399030e018800f0a52039c2fb872502f6574c291816280c71c9c1c58013929a21cc44d9338801f17cc01880c5001e1cb403180130a52241c4858ae901ae4d3c4a58411101e074c06c80db020e0f4419d814126b1004e2f9806307663a8401880c50bce065c80a80130735018e3968031001e030c08c8ae92cce018a08ccea10062031429485e70207401c07ac6ad0d4e40ec001903e81871cb4018800f15be2cdc2948b3b2ba6148c59a4013868207cc13f872d0062004c3f4886f0c6a18cc30485bb0185004eaf0883b0a1e0d8c0b380130d09030e10187eb0fca1dbc3d681010206203c06c80db01021d6c3ae92210f2a093c13d827906f2213a059c48d0755018e14c8afc80a70d8c952400f8be600c4062803100a63d6c9988385001d014e29f80d7016200c40ae8ad711ca104423882050e664bf46af92172cee139442488470e06182c30481d501b2036c407882f102a11bc236857b087a078c91583eb07f6139c572403183da0894029817f03560764018823705261ccc94c88470f06205406385f3025a357c454865308de15ec091838510ca035a018c52905c200c40f681f100a605fc112820f1e0d00c629482e1053a07b439382250716014c0bf9415113221bc01840538a46014c29382e080a7089411b832f03d900c64518299047d004e13089b480230044031803102e207940fb811d0396123402980730025014e018801100c6079407a80530a4602cc0d581190186061e0fb92a506c64c320b8c0310022018c0c981fd023a072c2468507029d04760188119023a004403181e50a46030c05982a7107a1db49ea4031802205c4031811d030e148c0184171830e00440b88523091a047439280630bde0634ae98c6c831b018c0c380c3023a07dc1ce4187802205c4291848d023a00345c58b8d053e1a8cad3417181ea014c031801102e21de40c382a882e303d40298063030e0aac0b88299023a018c5f385bb00f238a40629632830f03d402980110227009c08980a482e3018c15580f503b6014a08ec01101ea014c29481710e5a018c5c981f701820a645f78983275503d600885290bce0ecc008852918620e7c13683f107b9018e031811d03360044294836905320c9430781a30d6a03d208ec06306c64a9400840f58a460632031c19b002214a41b480530be20e04228854a8023018c0298011030e1eec0f240638022061c2808505046a053c07281928023004403185f31409004608e801101ea018c2f9802d18b202c41d48ff2823b) (ReplayFast.packedGroup 6 0x19cc15e8331237901ee39980e5278a13dc0e14021aa760042007c0210016003c750809b0b8603ac029851d05350086294800b001a3a840ec809b254a170c075805302760d2c01087ab036a004406083e080a7061400585a9023606cc25783c91c110086952800b013603ac6f78ea102760d2c3d5801107c203040144013802601ec0524013814a0284029801303e600843d580111d42084c3a1800f1bde026c2468e511cfa04fc26a80e907c20314a7f8326814b014c20880130a5202dc18f81350e5a183406f8b8117d2307a050c053002614a405080b7063e1cb40fe848d183e308c08880df0ac9028603d801303e600843d5801100a619cc294812b091a21f40b58b79100501ee00985230632003409796511831014e00981f300421eac008852900f6141c04a867300a6302a03dc1f300263a84036c0c3004f009c0524053802607cc01087ab00220e1c0298529025621f40b58b750b76168a029c33d0259004e0f9813d0336301c010831502de014c1b1838f16fa004c616405380da066c60380211d420c540168b7d018240541c2838b0022036c029406d82de17cc60d4053830230b2010c02102e6014c0368efb01da04ec03d80858022002c0b6833506521bbc75f808480f7014c2948173004201b409e80ed02763bec0088bf306623a842d4406d8a5200c40e68afd039e2b5a029c05302e604f40958c2d062a05bc5be81f7018217c49ad405793fa047408d405380ae014c7508185004205cc95280a100da01ec56b40a1830a0084018807b8276008c00180fa80db06a435b8185001607dc060930d24ea01cc3ee80eb0692092401140579d420614005802102e62c0418f8b81035203049528187027601cc07580228043008402b831f001601b41678b81018201ec5fa83370a0e0a2475085c306ad01ee0108057001601ea036c057004205cc005801100da2fd403dd4a509fe30a2036c31f03fa0ab4a6d87d50f0e01b4a80932880af04f429480e700ae01ec1c98011067a001c0b1407b80ae000c0b9813d0a522df41b9831501820284356837680af05cc09e852916fa0dcc016873d00ae1bcc4ab86c30d8210aa02bc13d0a520c545be80c102fa0e4c008833d0286276c03d80cf1346502c1f040218042015c18a817306ea05dc5be80138026306a0bbc02102dd015e0b9805702ee07f4392812f018a17dc9ad816a80af17c4393817300a605f4291946d113622643c3886f032e015c24681ab16f218d20d5c1a92bf1065e1938319008a541202bc50716ea594402b417396e207cc0cb818117f22ff40b9837d00a6004c5fb41978a52065c5fc419b876607ca0cbc13d03e50606010813d181206042828b010a020a24a9d80110e3e3d5a09ec021027a065c2828b00832f04f4010850109ee0a240728c28827b141409e80c3032e13dc5bd419781ca14045ba413d8302030c09e84f70a0206e4072814e804300840c0c1f30a0213dc28282d104a203940184021815200842808b750a0a13dc56b80e516f500860b58b7300422dd42dd8c3c80432dcc2828ad70da654ec0109334826b14a460b848d184504ae3968725016d04961329502813b063c04e4121803607ca087c15900210246087809080271c9c2f78012821f575404141058456030a042c1850236021417789fc80db2e04025c1dd026e1cb4006860f01ba07f42b2404583ee07d4018403f830a3d141398f8e807b21c41db821102ce3d6c4b5401d847a022ca8a80248037006c750801d030a002c1238073020a3a8400d80fb0532007427d8507008a061435686a7009601b4703810f007e00f43778124807f0614348847b007e2f3c09a410f851a006c0058299048e011400780d70dde1514047806e807b06143568e07231603ec00582470a0e3f0c889898f007a119c032819b0446102a036c6ad0d4e012c0c2800b09ae043c2658197007e0b5403690b105724432036c12105aa0f3471b85830eea0f148fc401b9d420614001801b0047046c35389fc8037011400d828d003a141c06b8e870185006e02282650006093412281410696385412f8023059a006c9158132808b04ac036804502bb06140c0412b825601b400e8ea102b9068e28380c282ff17c40b3415d89a205fa095c06d030a025e4ab944704e20c6a036c185000601b404b8a0680db0074122806d00063a2c048406d830a287c50c84210ffe09aa02fc18520e241141398fa08097061416e911480570e4c008401d853204ac02f814f0056007429481bf19890076015805f029e0a2400e933d19890076015804b11320a240a78523198624dc00e404b809600ac02f814f0e5a002c3d7886f28a232fc73582490bba32f2015c02b02ba0a22015c04b029e00ac0d1405f809600ac0a7805f00da0afc294828903470e0463987e910de1f9443d86330d46355a036c05f00562282025c15d040d00ae13f806d009600aa0cdc185083e00fc5ce8197249e4a9c3ec4197830a266a0c9c1c90be206ba0c6c38d002105fe0c284e32a9609d4365417b830a034400c827521f905c61c8801082c7002c0754069860a480c008401b801652940348c61003637040ba4105820a107c5ce40458886020c0488661008a002c9288ebf1b8e0ee42aa87170e264d4c2d8415d8a52035a0a8c509029b0614056900b04e6471209ed38101d904b63d580108257)) (q (ReplayFast.packedGroup 6 0x6004805100be000c208801b000201a42088033005e07cc1418ea107820e3402982f513d90146004803500660b3c9fb8793243200040178c3f00c209fc121842108360142030c009005e30fc20880330002000c0f980691d420e34310805784ca096a028d131234645cc02a830f045d01362108041a0461a9c7fe40338022013401981851d420102026c02f0b6e048a019c00106ce000c019404189aa00041f08273019100060008009802a017a000c0090022061402f800300020102004c0010012006c20882cf1eda3a840bd814c8013000402f8003001200440c280419d420d1c1768a068013017c0018001059e07cc75082e9001209bc13880f5140d00ee968881b2ad50026017814b0342089c3cc87f902a605347728346800b00bc0b1400180be000c00082fb000a0efc1e081291d42000417d8011030a0462002c00100be2f3c0028001042e0bec1cf852901610016223805e800300bc0b18ea1000a0aec0008005082200bc7b6840f0a5e01340058273013a049c7e54001830a01040028411005e00ec0d082270f321dec3b0805120ee01f4040800104860022000c00120b100260179077034200ec02082270f321d8420880810ef600240008448808314bc05e90fe800b0014297810900ad00160c280411f2e00bc01d81a1044e1e643fc84691eda0d74002946b112a104c78f40418082017e0178122801300bc01d91e700124242028c02f007f00fc78e404180360494704402f9d4201440398087005e004402f804105ca0bb426a82bb00e6405c13982c080bf00bc02f801100a201cc04386ff09aa0d6a02fcea100a201cc043802f002201841e083bf05d60b4c15d82a10252017a030c05100e6021c017801100e214ba028cea100a213541228109026209cca234051805e00440398051015613442974051805e042400880510082281a028c061048a00bc084801100ca3fe43e1812104160f0416589fb00a2006c150807702760d4c24e8a33040e2764ae64065805e0424008855500c2048414c82a1077e0f04094825d04b20514b168d6480c300bc08480110a5e015e02680cf05ee09cc804404185ca02d2019c96512fd00be037815900de134c017824500de0b3c03980330822021c02b92a50602010202bcea1006607cc0398087057602342088241048a01bc167840129723db4077807b02f60542019c02f0a520914037840b0886155403080650bce00cc14c87ab254a09641808056806709040f980cd010648ac07f8032805f00bc21a80d6805f01bc06b802f1d420234208802d059e10047b6842f0162382406880af02a20e341fa402f83e6035c046824100de100421780b1005e02bc735407b85f60c040868403086501be037843500de026c03780c3048a01cc0438411059e3db4356807a810709541298e6a80f70624848406f81ae01ec08980d700f6083429481f3011e090409980f71cd6051c03780830cc2028c042407b8aaa091406b85290bce3a8409087ab053201ea042c0830482022404781f301c2021404885b10e263e7a042c1f302da0a44350878080f7096414b40638532028202ec29900f5010e03180c11d4201740218047001607dc123829900060054016801301ba4e9c32b8267046207e2031c047008603047508085045204fc02e816103a207e4671806319a10176750804701ae017405487bb01aa0a64282807a80bb010c02380d708220304005802d017e07e4085838b1e4a3f5c4a6811700aa226c0d69205200d010e02380d708220304005802d00e602ec08087690f5a017405f838b1d4210d4217843903f23f5c7e2903b00864084815827b0136380c2e48281042a03f202ec0b100e60304080876f10e602ec02380d71d4211c4208800b005a10d4217843903f218cc7eb8fc50e1a010c815805d07ee098c80340bb80e6011c06081010eda212c1189340807b011c0058229007a4d3ca5283f2808f035c06080d300320d8c0238073048a045409f855f03a603f2042c19d0175011e0918ea10032011c0f980d301ae030400580b11cd603e470a92c507c205c200cc04701a6035c060802d0cee0214750834700162e5412b8247140e00541e48018810b07cc0058093048a0ee40ae404781a6035c060802d0e7a13d406d80470de63a8406f4047805a13d41c98047028204549058436808f0e4c00883bf0e7a3a8402383e10252502c04287f481b7036c1c9801101ae0a64033814300260d8c06081f712ba071a06dc0d3005a1cf406b800b0de61b0c36080da81bf287c14c89f281b710ac12340d38dde3a84001815c818b19fc00840b78532004a052c0c103ee03749d382210ecd02860f98067818601ec076849d02763bec007802d0022026c9348e511d42058ca05806680f7030c03d80e5001e02840e284f70271028603d80e50142029427b80d2814b039405484f7036d028604d820b00f6067c0af8e5102c63a8409f800b001e104400981af017e05540ab80dd01820e2c09880150b5e10b407180fd1fa206940d383d080f7026c007802d00263a8403d80a117ba0724728813f02c6008c12492a30f7a1e1c3b781c081433a84009809b0be2394409f8163014217c401694470b6e00544df83e304cd0286307802d043e511c2db81950316008a03dc00f002601ec04d80e524d2026c0b185f1005a0f94a9d801109ee) (q (ReplayFast.packedGroup 6 0x5f427f8201036e14a495294a5005205e2001c005030a000c75080070a52015c03281ff0331001e0008009000600447508505016e0014006800704f9000e004800f00050036002800b294a0ef2002c1850016000c0048005002614a475085c3001a032c056800f867a0042006c001002614a4004848d000a00342f98d0f0e5a17b42f2800b0b863a842088185000602dc00881fd067a4ec4043804f001e019450185d900ea19bc18880368023018c00040078002001c20881850016000c02b804f001e091c2f285ed043608b400a8a0713fa019450183bf078202c40a4865100a50016004800b00061b4c339800f067a0012007c00701d60102006cea1030a012408140098002035c2948ea1001a002404a400d80360002004c50700d9001602e80008007000400492a506c604b429480b7001a001430780030e5a003c246804b02fa0114008832b196203742b24011849626b40da8313018e00e2002c1790172029409b400380020024294800d012a4a947508185016e04b42dd8011013a00140018022802300040068009016e4a9409685290022005a006c00100124a9405b8363025a14a400e848d003202ac00680a5013e03ca006c1e1001a01640b2401d8002002400dd2a51d4202dc1b18019004e068c0a74019830a228c2f8886b00ae21ec353928c80230004294812d012a006400592a5002226b400f94a509f6070a00ccb2b00f20caa00bc001012a002c05b860f0b7600440228017048a099403d808300de092c140892d0655005e0c2800b048e047c2aa81831401004630781dd15da03744974009800200b405b80170b6e005400182450486004400c800900361414033401b8a02081a004c02d003200440048192803300cc02b40098002010c00c8067001212ec5744019808600b40088ea1106e0924114922503890046000802b0e7a00ec27a8010802f000405b8013002e141427b85010062019c157820b021e54fa00bc001005a005c01580c5012d005e000800b005a064c00b82bf00ce0ef4a52827d066e015a00bc1af005a16ec0344013800202dc06b80670a0a000403381fd01ba010c0e2860f0e5a15940064009800200ac000818d020d001600084751402063404e40018012000429489e51d06004c00182450486006c02f4001805a0024002817d050e004c00a8003048a090c0d0819d1cfa04842e08001002e05b469380af010a09a200bc07f00860cec4e740138242001404d8122801300140108120800b0a1c0028009002a000c1228243030a048400980250de9004e0c2808d014200cc2f8801d0a52011c00b4009800a061409080090016091c003808d0142004c00e85290032005a00ec0a31da1004e2f8838700390016143812100160014043802f002a000c01240058016048400282bb0a52004c0178015000600d2012c0710082013c77287f1243239ec012400582420014043802d0822004c14380570016091c075804f002a0104053805500e238647728ed90fe21fec02192190ec608cc040854f0ea214142f881c4804b10b403b4005805a04840098287001600bc2e080030b7e00f401f800501160134012881b00d602a2026c07d011605d4012805a807f0244061403d802a00d6082803380a200fc03083c9007900be0058247002701cc0908007006614a400983b7042200bc0b38727018607f468a80b28067048400380350027048415d824504820a1c045808f0132024c0448013004a0f5406c40018822021c038804f0002220200dc1530066006c1e4804c801f09fc007406784fe019a000c00105610046152801081630b3c09440af859e0ca2056c00101e102ae13f8168815316ac00840a3859e1a12050c2cf04ed005e1678016813f000408b4013882e004a04ec27f027500960128012812703bc0094091800218b2047c8d3002101fe167807e811b0b3c1dd408b802654540084089a9720042042c2530025020e13f825a80fb0bec008407b80023cea03bc00121b901c600090da80df000479e406b82b60042034c001222501960008fb680c3000487e405f8002436202bc00121c9014e00090c680a30004859404f80024292026c001214d010600090e6807f00047a7403d8002445a019c00121e5007600090f08037000405640098246026c0038009077601cc4ca803d002d002609180930482026c0f980070012006c01982fb0602165c00e80348067006c0498007022a0bf4019803592d60edc05d88708037000400d83010635006e294918b059e024c0038411022a0bf400d802f0067545411e808b0d020092017c17f0421006e000806b21fa0a8c8294009886a048a002c3b7008621c2000cea100be0014017805f002a000401f800908220132004c05f005e000401980d702420a643d58057095d00160c8802c800306140028ea100a200d401982cf0012068411387990ff2013c0208001085a04cc2408ee507a500060048001003501460009446809f017c001805f000200bc004946b006a00cc16781a1044e1e643b087f9009e090c0c78c46809f46a477291bc809b013c01940418012017c001800100660b3c234801ba3521a9c8f540018002002401982cf005e006c005816304e617cc123814f1d42010404f842d1fa2063c49d401b801200bc0b182731d420132000c0010012017c0018033059e362475082730081) (ReplayFast.packedGroup 0 0x10016001400480030022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33861 : (runProg 6 (evenMask 217) (s33861,get4 s33861 0) p33861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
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
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h60 h78 h82 h84 h86 h88 h92 h102 h104 h106 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R Z6974 u92 92),(R u1 Z3 1)⟩,⟨(R u15 Z765 15),Z4648,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1800,(R Z5455 u102 102),Z1800,Z1800⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6186 u82 82) u92 92),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R Z165 u20 20),Z3854,Z7119,(R Z165 u20 20)⟩,⟨Z1141,Z4830,Z1141,Z1141⟩,⟨(R u104 Z2004 104),Z5598,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u106 Z3011 106),(R Z6452 u92 92),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4098,(R Z7257 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1333,Z4965,Z1333,Z1333⟩,⟨(R u60 (R u44 Z2259 44) 60),Z5783,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R u63 Z3240 63),Z6702,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z573,Z4426,Z7602,Z573⟩,⟨(R u22 Z1515 22),(R Z5101 u78 78),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2547 49),Z6032,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,Z6830,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3688,Z6999,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4726,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z1833 44),Z5484,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u127 Z2849 127),(R Z6222 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R Z7173 u82 82),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4859 u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5659,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u60 (R u44 Z3083 44) 60),(R Z6490 u92 92),(R u60 (R u44 Z3083 44) 60),(R u60 (R u44 Z3083 44) 60)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4148 u78 78),(R Z7320 u92 92),(R u1 Z414 1)⟩,⟨Z1387,Z4991,Z1387,Z1387⟩,⟨Z2347,(R Z5813 u102 102),Z2347,Z2347⟩,⟨(R u127 Z3263 127),Z6723,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4500,(R Z7642 u92 92),(R (R Z617 u92 92) u108 108)⟩,⟨Z1553,(R Z5130 u78 78),Z1553,Z1553⟩,⟨(R u49 Z2610 49),Z6067,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3503,Z6888,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R Z7037 u82 82),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4756 u78 78),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1874,Z5526,Z1874,Z1874⟩,⟨(R u104 Z2897 104),Z6284,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u22 Z261 22),Z4002,(R Z7199 u82 82),(R u22 Z261 22)⟩,⟨Z1265,Z4882,Z1265,Z1265⟩,⟨(R u106 Z2113 106),Z5711,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3151 127),Z6547,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z465,Z4314,(R Z7423 u92 92),Z465⟩,⟨Z1447,Z5015,Z1447,Z1447⟩,⟨(R (R Z2478 u40 40) u46 46),Z5955,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3299 127),(R (R Z6752 u82 82) u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4544,Z7691,(R Z693 u46 46)⟩,⟨(R u88 Z1647 88),(R Z5156 u78 78),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u84 Z2689 84),Z6110,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3553,(R Z6911 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,Z7080,(R u65 Z116 65)⟩,⟨Z1075,Z4809,Z1075,Z1075⟩,⟨Z1930,Z5550,Z1930,Z1930⟩,⟨(R u113 Z2947 113),Z6344,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4046,(R (R Z7232 u82 82) u92 92),(R u15 Z314 15)⟩,⟨Z1297,(R Z4911 u78 78),Z1297,Z1297⟩,⟨(R u44 Z2193 44),Z5747,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3203 u46 46),Z6595,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z518 15),Z4356,(R Z7567 u92 92),(R u15 Z518 15)⟩,⟨Z1499,Z5046,Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z5995,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R Z6806 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z745 79),(R Z4597 u102 102),Z7742,(R u79 Z745 79)⟩,⟨(R Z1737 u42 42),Z5418,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2750,Z6146,Z2750,Z2750⟩,⟨Z3613,Z6937,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R Z6981 u92 92),(R u1 Z9 1)⟩,⟨(R u79 Z789 79),Z4692,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1813,Z5463,Z1813,Z1813⟩,⟨(R u63 Z2808 63),(R Z6194 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u84 Z175 84),Z3862,Z7126,(R u84 Z175 84)⟩,⟨(R Z1154 u24 24),Z4839,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2010 104),Z5605,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 (R u60 Z3024 60) 63),(R Z6458 u92 92),(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4106,(R Z7269 u82 82),(R u88 Z382 88)⟩,⟨(R Z1339 u82 82),(R Z4970 u102 102),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u44 (R Z2264 u42 42) 44),(R Z5791 u102 102),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨(R u127 Z3248 127),Z6708,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4448,Z7611,(R u44 Z581 44)⟩,⟨Z1519,(R (R Z5106 u78 78) u102 102),Z1519,Z1519⟩,⟨(R u49 Z2551 49),Z6038,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,Z6839,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,Z7006,(R u65 Z31 65)⟩,⟨Z917,Z4738,Z917,Z917⟩,⟨Z1847,Z5498,Z1847,Z1847⟩,⟨Z2859,(R Z6228 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z225 65),Z3885,(R Z7178 u82 82),(R u65 Z225 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4864,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u104 Z2081 104),Z5668,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u60 (R u44 Z3088 44) 60),Z6503,(R u60 (R u44 Z3088 44) 60),(R u60 (R u44 Z3088 44) 60)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4156 u78 78) u102 102),(R Z7341 u92 92),(R u1 Z424 1)⟩,⟨(R Z1392 u92 92),Z4999,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u110 (R u106 Z2386 106) 110),Z5853,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u63 Z3267 63),(R Z6731 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4516,(R Z7650 u92 92),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5138 u78 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),Z6079,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3525,Z6893,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R Z7042 u82 82),(R u65 Z65 65)⟩,⟨Z1023,(R Z4760 u78 78),Z1023,Z1023⟩,⟨Z1894,Z5532,Z1894,Z1894⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6298,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z269,Z4012,(R Z7216 u82 82),Z269⟩,⟨Z1285,Z4893,Z1285,Z1285⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5716,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u127 Z3163 127),Z6560,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4322,(R Z7431 u92 92),(R Z483 u42 42)⟩,⟨Z1471,(R Z5021 u102 102),Z1471,Z1471⟩,⟨(R u49 Z2511 49),(R Z5963 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,(R Z6756 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R Z697 u46 46),(R Z4556 u102 102),Z7697,(R Z697 u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5161 u78 78) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),Z6120,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3561,Z6917,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,Z7097,(R u65 Z127 65)⟩,⟨(R u22 Z1084 22),Z4814,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5556 u102 102),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u113 Z2956 113),(R Z6402 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4052 u78 78),(R Z7238 u82 82),(R u79 Z328 79)⟩,⟨Z1301,(R Z4917 u78 78),Z1301,Z1301⟩,⟨Z2229,(R Z5755 u102 102),Z2229,Z2229⟩,⟨(R u110 Z3219 110),Z6618,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u79 Z539 79),Z4370,(R Z7572 u92 92),(R u79 Z539 79)⟩,⟨Z1503,Z5051,Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z6006,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3393,Z6810,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z749 79),(R Z4608 u102 102),Z7767,(R u79 Z749 79)⟩,⟨(R Z1761 u102 102),(R Z5422 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u22 Z2762 22),Z6159,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3617,Z6944,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,Z6986,(R u65 Z19 65)⟩,⟨(R u79 Z793 79),Z4700,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1818,Z5468,Z1818,Z1818⟩,⟨(R u63 Z2820 63),(R Z6199 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z182,Z3873,Z7134,Z182⟩,⟨(R u88 Z1162 88),Z4846,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2063 104),Z5614,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3056 127),(R Z6470 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4118,(R Z7282 u82 82),(R u88 Z391 88)⟩,⟨Z1344,Z4978,Z1344,Z1344⟩,⟨Z2315,(R Z5802 u102 102),Z2315,Z2315⟩,⟨(R u127 Z3253 127),Z6713,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z586,Z4468,Z7631,Z586⟩,⟨Z1533,(R Z5112 u78 78),Z1533,Z1533⟩,⟨(R u113 Z2572 113),Z6050,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,Z6853,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,Z7013,(R u1 Z36 1)⟩,⟨(R Z939 u20 20),(R Z4742 u102 102),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1854,Z5509,Z1854,Z1854⟩,⟨(R Z2881 u24 24),Z6234,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3978 u78 78),(R Z7185 u82 82),(R u65 Z233 65)⟩,⟨Z1248,(R Z4870 u102 102),Z1248,Z1248⟩,⟨Z2096,(R Z5679 u102 102),Z2096,Z2096⟩,⟨Z3124,Z6530,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),(R Z4170 u78 78),Z7353,(R u65 Z437 65)⟩,⟨(R u60 Z1398 60),Z5004,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5861,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u60 Z3271 60) 63),Z6737,(R u63 (R u60 Z3271 60) 63),(R u63 (R u60 Z3271 60) 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4520 u102 102),(R Z7659 u92 92),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5145 u78 78),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z6094,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3533,(R Z6901 u82 82),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3764,(R Z7050 u82 82),(R Z87 u82 82)⟩,⟨Z1063,(R Z4767 u78 78),Z1063,Z1063⟩,⟨Z1912,Z5537,Z1912,Z1912⟩,⟨(R u49 Z2921 49),Z6310,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z4020,(R Z7221 u82 82),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1289,Z4898,Z1289,Z1289⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z5721 u102 102),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3175,Z6568,Z3175,Z3175⟩⟩,⟨⟨(R u106 Z489 106),Z4332,Z7441,(R u106 Z489 106)⟩,⟨Z1481,(R Z5026 u102 102),Z1481,Z1481⟩,⟨(R u49 Z2518 49),(R Z5982 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R Z6763 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z730 15),Z4572,Z7710,(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5168 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2731 113),Z6126,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,Z6923,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3830,Z7105,Z139⟩,⟨(R u22 Z1094 22),Z4820,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1977,Z5563,Z1977,Z1977⟩,⟨Z2972,Z6414,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z341 79),Z4074,(R Z7246 u82 82),(R u79 Z341 79)⟩,⟨Z1305,Z4953,Z1305,Z1305⟩,⟨(R Z2238 u108 108),(R Z5760 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u110 Z3223 110),Z6622,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4386 u102 102),Z7587,(R u79 Z550 79)⟩,⟨Z1507,(R Z5090 u78 78),Z1507,Z1507⟩,⟨(R u113 Z2538 113),Z6019,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3399,Z6817,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z757 79),(R Z4620 u102 102),Z7794,(R u79 Z757 79)⟩,⟨Z1785,Z5432,Z1785,Z1785⟩,⟨(R u22 Z2768 22),Z6166,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3632,Z6961,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,Z6992,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4710,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 Z1826 44),(R Z5476 u102 102),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u127 Z2840 127),(R Z6204 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u84 Z186 84),Z3877,Z7150,(R u84 Z186 84)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4851,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u104 Z2073 104),Z5646,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z3063 127),(R Z6484 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4136 u78 78),Z7294,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1366,Z4983,Z1366,Z1366⟩,⟨(R u110 Z2326 110),(R Z5807 u102 102),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3258 127),(R Z6719 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4478 u102 102),(R Z7635 u92 92),(R Z613 u108 108)⟩,⟨(R Z1549 u78 78),(R (R Z5118 u78 78) u102 102),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2594,Z6058,Z2594,Z2594⟩,⟨Z3495,Z6881,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7026,(R u1 Z40 1)⟩,⟨(R u84 Z951 84),Z4748,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z1863 104),Z5517,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6250,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z244,Z3994,(R Z7191 u82 82),Z244⟩,⟨Z1259,(R Z4875 u102 102),Z1259,Z1259⟩,⟨(R Z2107 u42 42),Z5704,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3136 63),Z6536,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4178 u78 78),(R Z7411 u92 92),(R u65 Z449 65)⟩,⟨Z1406,Z5009,Z1406,Z1406⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5886 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),Z6747,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z677,Z4536,(R Z7685 u92 92),Z677⟩,⟨Z1629,(R Z5151 u78 78),Z1629,Z1629⟩,⟨(R u60 Z2658 60),(R Z6102 u82 82),(R u60 Z2658 60),(R u60 Z2658 60)⟩,⟨Z3539,(R Z6906 u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,Z7058,(R u1 Z101 1)⟩,⟨(R Z1070 u86 86),Z4803,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1919 u102 102),(R Z5542 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2935,Z6338,Z2935,Z2935⟩⟩,⟨⟨(R u15 Z302 15),Z4034,(R (R Z7227 u82 82) u92 92),(R u15 Z302 15)⟩,⟨Z1293,(R Z4907 u78 78),Z1293,Z1293⟩,⟨(R (R u106 Z2186 106) u108 108),Z5731,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3199,Z6590,Z3199,Z3199⟩⟩,⟨⟨(R u106 Z501 106),Z4346,Z7460,(R u106 Z501 106)⟩,⟨Z1494,Z5032,Z1494,Z1494⟩,⟨(R u113 Z2526 113),Z5990,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,Z6782,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z741 15),Z4580,Z7732,(R u15 Z741 15)⟩,⟨(R Z1733 u42 42),(R Z5183 u78 78),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2739 113),Z6134,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,Z6933,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z159,Z3842,(R Z7115 u92 92),Z159⟩,⟨(R (R u22 Z1099 22) u24 24),Z4825,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R Z1999 u40 40),Z5581,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u106 Z3001 106),Z6442,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z349,Z4082,(R Z7251 u82 82),Z349⟩,⟨Z1311,Z4958,Z1311,Z1311⟩,⟨(R u44 Z2249 44),Z5775,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3235 63),Z6663,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4406,Z7595,(R u79 Z557 79)⟩,⟨(R u22 Z1511 22),(R Z5094 u78 78),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2543 49),Z6026,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R Z6826 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z761 15),Z4636,Z7840,(R u15 Z761 15)⟩,⟨Z1789,Z5450,Z1789,Z1789⟩,⟨Z2774,(R Z6174 u82 82),Z2774,Z2774⟩,⟨Z3639,Z6970,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R Z6976 u92 92),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),Z4676,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1808,Z5456,Z1808,Z1808⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6188 u82 82) u92 92),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z166 u20 20),Z3859,Z7120,(R Z166 u20 20)⟩,⟨Z1142,Z4832,Z1142,Z1142⟩,⟨(R u104 Z2006 104),(R Z5599 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3013 u124 124),(R Z6454 u92 92),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4100,(R Z7262 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1335 u82 82) u92 92),Z4966,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u44 Z2260 44),Z5785,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u63 Z3241 63),Z6703,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z577,Z4428,Z7604,Z577⟩,⟨Z1516,(R Z5102 u78 78),Z1516,Z1516⟩,⟨(R u49 Z2548 49),(R Z6034 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,Z6836,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3697,Z7000,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4733 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1834,Z5487,Z1834,Z1834⟩,⟨(R u127 Z2850 127),(R Z6223 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3882,(R Z7175 u82 82),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4860,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5660,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u60 (R u44 Z3085 44) 60),(R Z6492 u92 92),(R u60 (R u44 Z3085 44) 60),(R u60 (R u44 Z3085 44) 60)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4150 u78 78),(R Z7332 u92 92),(R u1 Z415 1)⟩,⟨(R Z1388 u92 92),Z4992,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z5815 u102 102),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨Z3264,Z6728,Z3264,Z3264⟩⟩,⟨⟨Z618,Z4502,(R Z7643 u92 92),Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5134 u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),Z6070,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,(R Z6889 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z7038 u82 82),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4757 u78 78),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1886,Z5528,Z1886,Z1886⟩,⟨(R u88 Z2898 88),Z6286,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z262,Z4006,(R Z7200 u82 82),Z262⟩,⟨Z1268,Z4889,Z1268,Z1268⟩,⟨Z2135,Z5712,Z2135,Z2135⟩,⟨(R u127 Z3152 127),Z6548,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z471,Z4316,(R Z7424 u92 92),Z471⟩,⟨Z1452,Z5017,Z1452,Z1452⟩,⟨(R u110 (R u104 Z2494 104) 110),Z5958,(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨(R u127 Z3300 127),(R Z6753 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4550,Z7694,(R Z694 u46 46)⟩,⟨(R Z1655 u92 92),(R (R Z5157 u78 78) u102 102),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u84 Z2692 84),Z6111,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3555,(R Z6914 u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,Z7081,(R u65 Z117 65)⟩,⟨(R u22 Z1081 22),Z4810,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1931,(R Z5553 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2952 113),Z6346,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4047,(R (R Z7235 u82 82) u92 92),(R u15 Z315 15)⟩,⟨Z1298,(R (R Z4912 u78 78) u102 102),Z1298,Z1298⟩,⟨(R u44 Z2198 44),Z5749,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u110 Z3211 110),Z6598,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u15 Z524 15),Z4358,(R Z7568 u92 92),(R u15 Z524 15)⟩,⟨Z1500,Z5047,Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z5996,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,Z6807,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z746 79),(R Z4600 u102 102),Z7747,(R u79 Z746 79)⟩,⟨(R u106 Z1752 106),Z5419,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2753,Z6147,Z2753,Z2753⟩,⟨Z3614,Z6938,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3665,Z6982,(R u1 Z10 1)⟩,⟨(R u79 Z790 79),Z4694,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1814,(R Z5464 u102 102),Z1814,Z1814⟩,⟨(R u63 Z2811 63),(R Z6195 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z176,Z3864,Z7127,Z176⟩,⟨(R u88 Z1156 88),(R Z4840 u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2029,Z5607,Z2029,Z2029⟩,⟨(R u63 (R u60 Z3025 60) 63),(R Z6460 u92 92),(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4107,(R Z7270 u82 82),(R u88 Z385 88)⟩,⟨(R (R Z1340 u82 82) u92 92),Z4973,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2295,(R Z5792 u102 102),Z2295,Z2295⟩,⟨(R u127 Z3249 127),Z6710,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z582,Z4456,Z7620,Z582⟩,⟨(R u22 Z1520 22),(R Z5107 u78 78),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2568 113),Z6040,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3460,Z6840,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3704,Z7007,(R u65 Z32 65)⟩,⟨Z934,Z4739,Z934,Z934⟩,⟨Z1848,Z5503,Z1848,Z1848⟩,⟨Z2860,(R Z6230 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z226 65),Z3886,(R Z7179 u82 82),(R u65 Z226 65)⟩,⟨Z1235,Z4865,Z1235,Z1235⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5671,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u60 Z3089 60),Z6522,(R u60 Z3089 60),(R u60 Z3089 60)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4158 u78 78),Z7343,(R u1 Z426 1)⟩,⟨Z1393,Z5001,Z1393,Z1393⟩,⟨(R u110 (R (R Z2398 u78 78) u102 102) 110),Z5854,(R u110 (R (R Z2398 u78 78) u102 102) 110),(R u110 (R (R Z2398 u78 78) u102 102) 110)⟩,⟨(R u63 Z3268 63),Z6733,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4517 u102 102),(R Z7651 u92 92),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5139 u78 78) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),Z6090,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3527,Z6898,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R Z7043 u82 82),(R u65 Z66 65)⟩,⟨(R u22 Z1025 22),(R Z4763 u78 78),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1896,(R Z5533 u102 102),Z1896,Z1896⟩,⟨Z2912,(R Z6302 u92 92),Z2912,Z2912⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4014 u102 102),(R Z7217 u82 82),(R (R Z294 u78 78) u86 86)⟩,⟨Z1286,Z4894,Z1286,Z1286⟩,⟨(R u106 Z2170 106),(R Z5717 u102 102),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3164 127),Z6562,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4326,(R Z7432 u92 92),(R Z484 u42 42)⟩,⟨Z1478,(R Z5023 u102 102),Z1478,Z1478⟩,⟨(R u49 Z2512 49),(R Z5964 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3319,(R Z6758 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z726 15),Z4560,Z7702,(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5162 u78 78) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6122 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3566,(R Z6920 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,Z7098,(R u65 Z128 65)⟩,⟨(R u22 Z1085 22),Z4815,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z1947 u40 40),(R Z5558 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2958 113),(R Z6404 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4062,(R Z7239 u82 82),(R u79 Z331 79)⟩,⟨Z1302,(R Z4918 u78 78),Z1302,Z1302⟩,⟨Z2235,(R Z5756 u102 102),Z2235,Z2235⟩,⟨(R u110 Z3220 110),Z6619,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u79 Z543 79),Z4374,(R Z7575 u92 92),(R u79 Z543 79)⟩,⟨Z1504,Z5053,Z1504,Z1504⟩,⟨(R u113 Z2535 113),Z6007,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3394,Z6812,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z751 79),(R Z4610 u102 102),Z7768,(R u79 Z751 79)⟩,⟨Z1765,Z5427,Z1765,Z1765⟩,⟨(R u22 Z2763 22),Z6160,(R u22 Z2763 22),(R u22 Z2763 22)⟩,⟨Z3618,Z6945,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,Z6989,(R u65 Z20 65)⟩,⟨(R u79 Z794 79),Z4706,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u44 Z1820 44),Z5469,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u63 Z2826 63),(R Z6200 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u84 Z183 84),Z3874,Z7135,(R u84 Z183 84)⟩,⟨Z1167,Z4848,Z1167,Z1167⟩,⟨(R u104 Z2064 104),Z5616,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3057 127),(R Z6471 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4120,(R Z7290 u82 82),(R u104 Z392 104)⟩,⟨Z1349,Z4980,Z1349,Z1349⟩,⟨(R Z2317 u46 46),(R Z5803 u102 102),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3254 127),(R Z6714 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z593,Z4470,Z7632,Z593⟩,⟨Z1539,(R Z5114 u78 78),Z1539,Z1539⟩,⟨(R u113 Z2573 113),(R Z6054 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,Z6854,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,Z7015,(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z4745,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1856 104),Z5510,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6236,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3980 u78 78),(R Z7186 u82 82),(R u65 Z237 65)⟩,⟨Z1254,(R Z4871 u102 102),Z1254,Z1254⟩,⟨Z2102,Z5697,Z2102,Z2102⟩,⟨(R u63 Z3126 63),Z6532,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4172 u78 78),Z7368,(R u65 Z440 65)⟩,⟨Z1400,Z5006,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5863,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),Z6738,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4522,(R Z7665 u92 92),(R u79 Z658 79)⟩,⟨Z1606,(R Z5147 u78 78),Z1606,Z1606⟩,⟨(R u113 Z2636 113),Z6095,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3534,(R Z6902 u82 82),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3765,(R Z7051 u82 82),Z88⟩,⟨Z1064,Z4799,Z1064,Z1064⟩,⟨Z1913,Z5538,Z1913,Z1913⟩,⟨(R u49 Z2926 49),Z6311,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z4028,(R Z7224 u82 82),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1290,Z4900,Z1290,Z1290⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z5722 u102 102),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3177,Z6570,Z3177,Z3177⟩⟩,⟨⟨(R u106 Z495 106),(R Z4334 u102 102),Z7442,(R u106 Z495 106)⟩,⟨Z1482,(R Z5028 u102 102),Z1482,Z1482⟩,⟨(R u49 Z2522 49),(R Z5983 u92 92),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3325,Z6769,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),Z4574,Z7711,(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5169 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2732 113),Z6128,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3577,Z6924,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z141,Z3831,Z7106,Z141⟩,⟨(R u22 Z1095 22),Z4821,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1989,Z5573,Z1989,Z1989⟩,⟨(R u60 Z2978 60),Z6426,(R u60 Z2978 60),(R u60 Z2978 60)⟩⟩,⟨⟨(R u79 Z343 79),Z4076,(R Z7247 u82 82),(R u79 Z343 79)⟩,⟨Z1306,Z4955,Z1306,Z1306⟩,⟨(R Z2240 u108 108),Z5762,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3225,Z6623,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z551 79),Z4392,Z7588,(R u79 Z551 79)⟩,⟨(R u22 Z1508 22),(R Z5091 u78 78),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2540 113),Z6020,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3410,(R Z6818 u92 92),Z3410,Z3410⟩⟩,⟨⟨Z758,Z4628,Z7806,Z758⟩,⟨Z1786,Z5439,Z1786,Z1786⟩,⟨(R u22 Z2769 22),Z6168,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3633,Z6962,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,Z6993,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4711,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 Z1827 44),(R Z5477 u102 102),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u127 Z2841 127),(R Z6210 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u84 Z187 84),Z3878,Z7170,(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4854,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2074 104),Z5653,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z3068 u124 124),(R Z6486 u92 92),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4140 u78 78),(R Z7295 u92 92),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1381,Z4987,Z1381,Z1381⟩,⟨(R u110 Z2328 110),(R Z5808 u102 102),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3259 127),Z6720,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4492,(R Z7637 u92 92),(R (R Z614 u92 92) u108 108)⟩,⟨(R (R Z1550 u78 78) u86 86),(R Z5127 u78 78),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u49 Z2597 49),Z6062,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3496,Z6883,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,Z7034,(R u1 Z41 1)⟩,⟨(R u84 Z952 84),Z4750,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1868 u108 108),Z5518,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2886,Z6256,Z2886,Z2886⟩⟩,⟨⟨Z247,Z3996,(R Z7192 u82 82),Z247⟩,⟨Z1260,Z4878,Z1260,Z1260⟩,⟨(R Z2108 u42 42),Z5706,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3137 63),Z6538,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4180 u78 78),Z7412,(R u65 Z450 65)⟩,⟨(R u60 Z1407 60),Z5011,(R u60 Z1407 60),(R u60 Z1407 60)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5890,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6748 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z683,Z4538,(R Z7686 u92 92),Z683⟩,⟨(R Z1630 u24 24),(R Z5152 u78 78),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u60 Z2664 60),(R Z6103 u82 82),(R u60 Z2664 60),(R u60 Z2664 60)⟩,⟨Z3540,(R Z6907 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,Z7069,(R u1 Z103 1)⟩,⟨(R Z1071 u86 86),(R Z4804 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1920 u102 102),Z5545,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2940 113),Z6339,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4036,(R (R Z7228 u82 82) u92 92),(R u15 Z305 15)⟩,⟨Z1294,(R Z4908 u78 78),Z1294,Z1294⟩,⟨Z2189,Z5739,Z2189,Z2189⟩,⟨(R Z3200 u46 46),Z6591,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u106 Z505 106),Z4348,Z7478,(R u106 Z505 106)⟩,⟨Z1495,Z5042,Z1495,Z1495⟩,⟨(R u113 Z2527 113),Z5991,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,Z6784,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z742 79),Z4588,Z7733,(R u79 Z742 79)⟩,⟨(R Z1734 u42 42),(R Z5187 u78 78),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2743 113),Z6135,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3594,(R Z6934 u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3847,(R Z7116 u92 92),(R Z162 u20 20)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4827,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2001 u40 40),Z5583,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3008 106),Z6446,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z353,(R Z4086 u102 102),(R Z7254 u82 82),Z353⟩,⟨Z1320,Z4960,Z1320,Z1320⟩,⟨(R u60 (R u44 Z2250 44) 60),Z5778,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R u63 Z3237 63),Z6664,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z562,Z4408,Z7596,Z562⟩,⟨Z1512,(R Z5096 u78 78),Z1512,Z1512⟩,⟨(R u49 Z2544 49),Z6028,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,(R Z6827 u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z762 15),Z4638,Z7852,(R u15 Z762 15)⟩,⟨Z1796,Z5451,Z1796,Z1796⟩,⟨(R Z2800 u102 102),(R Z6176 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3641,(R Z6971 u92 92),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R Z6979 u92 92),(R u1 Z6 1)⟩,⟨(R u15 Z767 15),Z4680,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1809,Z5459,Z1809,Z1809⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6190 u82 82),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z167 u20 20),Z3860,Z7122,(R Z167 u20 20)⟩,⟨(R Z1151 u24 24),Z4834,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 Z2007 104),Z5600,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3018,(R Z6455 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4104,(R Z7263 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1336 u82 82) u92 92),Z4968,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z5787,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨(R u63 Z3244 63),Z6704,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z579,Z4432,Z7606,Z579⟩,⟨(R u22 Z1517 22),(R Z5103 u78 78),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2549 49),(R Z6035 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3455,Z6837,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3699,Z7001,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4736,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 Z1838 44),Z5495,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u127 Z2852 127),(R Z6224 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3883,(R (R Z7176 u82 82) u92 92),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4862,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5662,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u60 Z3086 60),Z6494,(R u60 Z3086 60),(R u60 Z3086 60)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4152 u78 78),(R Z7333 u92 92),(R u1 Z420 1)⟩,⟨(R Z1389 u92 92),(R Z4993 u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u110 Z2377 110),Z5823,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 (R u60 Z3265 60) 63),Z6729,(R u63 (R u60 Z3265 60) 63),(R u63 (R u60 Z3265 60) 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4510,(R Z7644 u92 92),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5135 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),Z6071,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3506,Z6890,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R Z7040 u82 82),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4758 u78 78),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1892,Z5529,Z1892,Z1892⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6288,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u22 Z263 22),Z4008,(R Z7201 u82 82),(R u22 Z263 22)⟩,⟨Z1282,Z4890,Z1282,Z1282⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5713,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u127 Z3154 127),Z6558,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z476,Z4318,(R Z7425 u92 92),Z476⟩,⟨Z1468,Z5018,Z1468,Z1468⟩,⟨(R u110 (R u104 Z2495 104) 110),Z5960,(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨(R Z3316 u124 124),(R Z6754 u82 82),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z695 u46 46),Z4552,Z7695,(R Z695 u46 46)⟩,⟨Z1659,(R (R Z5159 u78 78) u102 102),Z1659,Z1659⟩,⟨(R Z2694 u124 124),Z6112,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3559,(R Z6915 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R Z7095 u92 92),(R u65 Z118 65)⟩,⟨(R u22 Z1082 22),Z4812,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1934,(R Z5554 u102 102),Z1934,Z1934⟩,⟨(R u113 Z2953 113),Z6347,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4049 u78 78),(R (R Z7236 u82 82) u92 92),(R u15 Z318 15)⟩,⟨Z1299,(R Z4915 u78 78),Z1299,Z1299⟩,⟨(R u44 Z2199 44),Z5751,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u110 Z3213 110),Z6600,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u15 Z529 15),Z4366,(R Z7569 u92 92),(R u15 Z529 15)⟩,⟨Z1501,Z5048,Z1501,Z1501⟩,⟨(R u113 Z2532 113),Z5998,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,Z6808,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),(R Z4604 u102 102),Z7757,(R u79 Z747 79)⟩,⟨(R u106 Z1753 106),Z5420,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u22 Z2757 22),Z6148,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3615,Z6940,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,Z6983,(R u1 Z12 1)⟩,⟨(R u79 Z791 79),Z4696,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1815,Z5465,Z1815,Z1815⟩,⟨(R u63 Z2814 63),(R Z6196 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u84 Z177 84),Z3866,Z7128,(R u84 Z177 84)⟩,⟨(R u88 Z1158 88),Z4844,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2061 104),(R Z5608 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z3031 63),(R Z6462 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u104 Z386 104),Z4108,(R Z7280 u82 82),(R u104 Z386 104)⟩,⟨Z1341,Z4975,Z1341,Z1341⟩,⟨Z2312,(R Z5793 u102 102),Z2312,Z2312⟩,⟨(R u127 Z3250 127),Z6711,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u44 Z583 44),Z4460,Z7622,(R u44 Z583 44)⟩,⟨Z1527,(R Z5110 u78 78),Z1527,Z1527⟩,⟨(R u113 Z2569 113),Z6042,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3462,Z6845,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,Z7008,(R u65 Z34 65)⟩,⟨Z935,Z4740,Z935,Z935⟩,⟨(R u104 Z1850 104),Z5505,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2870,(R Z6231 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z227 65),Z3895,(R Z7180 u82 82),(R u65 Z227 65)⟩,⟨Z1236,Z4867,Z1236,Z1236⟩,⟨Z2083,(R Z5676 u102 102),Z2083,Z2083⟩,⟨(R u60 (R u44 Z3091 44) 60),Z6524,(R u60 (R u44 Z3091 44) 60),(R u60 (R u44 Z3091 44) 60)⟩⟩,⟨⟨Z429,(R Z4160 u78 78),Z7344,Z429⟩,⟨Z1395,Z5002,Z1395,Z1395⟩,⟨Z2401,Z5857,Z2401,Z2401⟩,⟨(R u63 (R u60 Z3269 60) 63),Z6735,(R u63 (R u60 Z3269 60) 63),(R u63 (R u60 Z3269 60) 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4518 u102 102),(R Z7657 u92 92),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5140 u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),Z6091,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3528,Z6899,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7044 u82 82),(R u65 Z68 65)⟩,⟨(R u22 Z1027 22),(R Z4764 u78 78),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1897,Z5534,Z1897,Z1897⟩,⟨(R u49 Z2917 49),(R Z6304 u92 92),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4016 u102 102),(R Z7218 u82 82),(R (R Z295 u78 78) u102 102)⟩,⟨Z1287,Z4895,Z1287,Z1287⟩,⟨(R u106 Z2171 106),(R Z5719 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3165 127),Z6563,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4328,(R Z7433 u92 92),(R Z485 u42 42)⟩,⟨Z1479,(R Z5024 u102 102),Z1479,Z1479⟩,⟨(R u49 Z2514 49),Z5970,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,(R Z6761 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z728 15),Z4565,Z7706,(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5164 u78 78) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6123 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,Z6921,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,Z7101,(R u65 Z129 65)⟩,⟨(R u22 Z1086 22),Z4816,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5561,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2965,Z6406,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),Z4064,(R Z7240 u82 82),(R u79 Z335 79)⟩,⟨Z1303,(R Z4920 u78 78),Z1303,Z1303⟩,⟨(R Z2236 u108 108),(R Z5757 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3221,Z6620,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z544 79),Z4378,(R Z7576 u92 92),(R u79 Z544 79)⟩,⟨(R u22 Z1505 22),Z5055,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2536 113),Z6008,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,Z6815,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z752 79),(R Z4612 u102 102),Z7773,(R u79 Z752 79)⟩,⟨Z1770,Z5428,Z1770,Z1770⟩,⟨(R u22 Z2766 22),Z6163,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3619,(R Z6959 u92 92),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,Z6990,(R u65 Z21 65)⟩,⟨(R Z810 u78 78),Z4708,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1821,Z5470,Z1821,Z1821⟩,⟨(R u127 Z2834 127),(R Z6202 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u84 Z184 84),Z3875,Z7136,(R u84 Z184 84)⟩,⟨Z1168,Z4849,Z1168,Z1168⟩,⟨(R u104 Z2065 104),(R Z5619 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3061 127),(R Z6472 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4130 u78 78),(R Z7291 u82 82),(R u88 Z393 88)⟩,⟨Z1355,Z4981,Z1355,Z1355⟩,⟨(R Z2318 u46 46),(R Z5804 u102 102),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3256 127),Z6716,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z602,Z4472,(R Z7633 u92 92),Z602⟩,⟨(R (R Z1547 u78 78) u86 86),(R Z5116 u78 78),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R u113 Z2575 113),(R Z6055 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,Z6860,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,Z7024,(R u1 Z38 1)⟩,⟨(R Z941 u20 20),Z4746,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z1857 104),Z5511,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6244,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3990,(R Z7189 u82 82),(R u65 Z238 65)⟩,⟨Z1256,(R Z4872 u102 102),Z1256,Z1256⟩,⟨(R Z2104 u42 42),Z5698,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3127 63),Z6534,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4174 u78 78),Z7375,(R u65 Z446 65)⟩,⟨(R u60 Z1401 60),Z5007,(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5870,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),Z6739,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4524,(R Z7676 u92 92),(R u79 Z660 79)⟩,⟨(R Z1627 u24 24),(R (R Z5148 u78 78) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2645,Z6098,Z2645,Z2645⟩,⟨Z3536,(R Z6904 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R Z7052 u82 82),(R u1 Z91 1)⟩,⟨Z1065,Z4801,Z1065,Z1065⟩,⟨Z1917,Z5539,Z1917,Z1917⟩,⟨(R u49 Z2930 49),Z6314,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z4030,(R Z7225 u82 82),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1291,Z4902,Z1291,Z1291⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z5724 u102 102),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3195,Z6578,Z3195,Z3195⟩⟩,⟨⟨Z499,(R Z4336 u102 102),Z7451,Z499⟩,⟨Z1491,Z5030,Z1491,Z1491⟩,⟨(R u49 Z2524 49),(R Z5984 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,Z6780,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z735 15),Z4576,Z7730,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5179 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2733 113),Z6130,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3578,Z6929,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z146,Z3832,(R Z7107 u92 92),Z146⟩,⟨(R u22 Z1096 22),Z4822,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1990,Z5574,Z1990,Z1990⟩,⟨(R Z2990 u42 42),Z6438,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z4078,(R Z7248 u82 82),(R u79 Z344 79)⟩,⟨Z1307,Z4956,Z1307,Z1307⟩,⟨Z2241,Z5763,Z2241,Z2241⟩,⟨(R u63 Z3232 63),Z6626,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4400,Z7589,(R u79 Z555 79)⟩,⟨(R u22 Z1509 22),(R Z5092 u78 78),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2541,Z6022,Z2541,Z2541⟩,⟨Z3412,(R Z6819 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z759 15),Z4632,Z7815,(R u15 Z759 15)⟩,⟨Z1787,Z5442,Z1787,Z1787⟩,⟨(R u22 Z2771 22),(R Z6170 u82 82),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3635,Z6968,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,Z6995,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4712,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1828,(R Z5478 u102 102),Z1828,Z1828⟩,⟨(R u127 Z2846 127),(R Z6211 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z189,Z3879,Z7171,Z189⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4855,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 Z2075 104),(R Z5654 u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u60 (R u44 Z3079 44) 60),(R Z6487 u92 92),(R u60 (R u44 Z3079 44) 60),(R u60 (R u44 Z3079 44) 60)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4142 u78 78),Z7296,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1382,Z4988,Z1382,Z1382⟩,⟨(R u110 Z2329 110),(R Z5810 u102 102),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3260 127),Z6721,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4496,(R Z7640 u92 92),(R (R Z615 u92 92) u108 108)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5128 u78 78),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u49 Z2598 49),Z6063,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,(R Z6884 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,Z7035,(R u1 Z42 1)⟩,⟨Z961,(R Z4753 u78 78),Z961,Z961⟩,⟨Z1871,Z5521,Z1871,Z1871⟩,⟨(R u104 Z2888 104),Z6264,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z249,Z3998,(R Z7193 u82 82),Z249⟩,⟨Z1262,Z4879,Z1262,Z1262⟩,⟨(R u106 Z2110 106),(R Z5708 u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3138 63),Z6539,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4186 u78 78),Z7421,(R u65 Z452 65)⟩,⟨(R u60 Z1410 60),(R Z5012 u102 102),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5951,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),(R Z6749 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z688,Z4540,(R Z7687 u92 92),Z688⟩,⟨(R Z1631 u24 24),(R Z5153 u78 78),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2670 u20 20),(R Z6104 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3542,(R Z6908 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R Z7070 u92 92),(R u1 Z104 1)⟩,⟨(R Z1072 u86 86),Z4805,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1922 u102 102),Z5547,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2943 113),Z6340,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4038,(R (R Z7229 u82 82) u92 92),(R u15 Z308 15)⟩,⟨Z1295,(R Z4909 u78 78),Z1295,Z1295⟩,⟨(R u44 Z2191 44),Z5742,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3201 u46 46),Z6592,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z506 u78 78),Z4352,Z7486,(R Z506 u78 78)⟩,⟨Z1496,Z5043,Z1496,Z1496⟩,⟨(R u113 Z2528 113),Z5992,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,Z6791,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z743 79),(R Z4590 u102 102),Z7738,(R u79 Z743 79)⟩,⟨Z1735,(R Z5189 u78 78),Z1735,Z1735⟩,⟨(R u113 Z2744 113),Z6136,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3595,Z6935,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z163,Z3848,(R Z7117 u92 92),Z163⟩,⟨(R (R u22 Z1102 22) u24 24),Z4828,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R Z2002 u40 40),Z5585,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3009,Z6448,Z3009,Z3009⟩⟩,⟨⟨(R Z374 u24 24),(R Z4088 u102 102),(R Z7255 u82 82),(R Z374 u24 24)⟩,⟨Z1321,Z4962,Z1321,Z1321⟩,⟨(R u44 Z2251 44),Z5779,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u63 Z3238 63),Z6667,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z565,Z4410,Z7597,Z565⟩,⟨Z1513,(R Z5098 u78 78),Z1513,Z1513⟩,⟨(R u49 Z2545 49),Z6030,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,(R Z6828 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z763 15),Z4640,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1798,Z5453,Z1798,Z1798⟩,⟨(R Z2801 u86 86),(R Z6182 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3642,(R Z6972 u92 92),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R Z6980 u92 92),(R u1 Z8 1)⟩,⟨(R u15 Z768 15),Z4684,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1812,Z5460,Z1812,Z1812⟩,⟨Z2806,(R Z6192 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z172,Z3861,Z7125,Z172⟩,⟨(R Z1153 u24 24),Z4837,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2009 104),Z5604,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 (R u60 Z3019 60) 63),(R Z6456 u92 92),(R u63 (R u60 Z3019 60) 63),(R u63 (R u60 Z3019 60) 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4105,(R Z7264 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1338 u82 82) u92 92),Z4969,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z5790 u102 102),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨(R u63 Z3247 63),Z6706,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4436 u102 102),Z7609,(R u44 Z580 44)⟩,⟨(R u22 Z1518 22),(R Z5104 u78 78),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2550 49),(R Z6036 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,Z6838,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3701,Z7003,(R u65 Z30 65)⟩,⟨(R Z888 u20 20),Z4737,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1845 104),Z5496,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2855,(R Z6226 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R Z7177 u82 82),(R u65 Z221 65)⟩,⟨(R u88 Z1228 88),Z4863,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5667,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u60 (R u44 Z3087 44) 60),Z6498,(R u60 (R u44 Z3087 44) 60),(R u60 (R u44 Z3087 44) 60)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4154 u78 78) u102 102),(R Z7334 u92 92),(R u1 Z421 1)⟩,⟨(R Z1390 u92 92),Z4998,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u110 (R u106 Z2380 106) 110),Z5824,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u63 Z3266 63),Z6730,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4514,(R Z7649 u92 92),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5137 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),Z6078,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,Z6891,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R (R Z7041 u82 82) u92 92),(R u65 Z63 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R Z4759 u78 78) u102 102),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z1893,Z5531,Z1893,Z1893⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6292,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u22 Z267 22),Z4010,(R (R Z7215 u82 82) u92 92),(R u22 Z267 22)⟩,⟨Z1283,Z4891,Z1283,Z1283⟩,⟨(R u110 (R u106 Z2168 106) 110),Z5714,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u127 Z3162 127),Z6559,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4320,(R Z7428 u92 92),(R Z481 u42 42)⟩,⟨Z1470,Z5020,Z1470,Z1470⟩,⟨(R u49 Z2509 49),(R Z5962 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R Z6755 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R Z696 u46 46),(R Z4553 u102 102),Z7696,(R Z696 u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5160 u78 78) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,Z6118,Z2700,Z2700⟩,⟨Z3560,(R Z6916 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,Z7096,(R u65 Z126 65)⟩,⟨(R u22 Z1083 22),Z4813,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1943,(R Z5555 u102 102),Z1943,Z1943⟩,⟨(R u113 Z2955 113),Z6348,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4050 u78 78),(R (R Z7237 u82 82) u92 92),(R u15 Z320 15)⟩,⟨Z1300,(R Z4916 u78 78),Z1300,Z1300⟩,⟨Z2215,(R Z5753 u102 102),Z2215,Z2215⟩,⟨(R u110 Z3217 110),Z6607,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u15 Z531 15),Z4368,(R Z7570 u92 92),(R u15 Z531 15)⟩,⟨(R u22 Z1502 22),Z5050,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2533 113),Z5999,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3392,Z6809,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z748 79),(R Z4606 u102 102),Z7766,(R u79 Z748 79)⟩,⟨(R u106 Z1758 106),Z5421,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2761,Z6158,Z2761,Z2761⟩,⟨Z3616,Z6943,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,Z6984,(R u1 Z18 1)⟩,⟨(R u79 Z792 79),Z4698,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1817,Z5467,Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R Z6198 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u84 Z181 84),Z3868,Z7129,(R u84 Z181 84)⟩,⟨(R u88 Z1159 88),Z4845,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2062 104),Z5613,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3037 63),(R Z6463 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4112,(R Z7281 u82 82),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1343,Z4976,Z1343,Z1343⟩,⟨Z2313,(R Z5795 u102 102),Z2313,Z2313⟩,⟨(R u127 Z3252 127),Z6712,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4466,Z7630,(R u44 Z585 44)⟩,⟨Z1530,(R Z5111 u78 78),Z1530,Z1530⟩,⟨(R u113 Z2570 113),Z6043,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,Z6846,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3719,Z7010,Z35⟩,⟨(R Z938 u20 20),Z4741,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1851 104),Z5507,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2880 u40 40),(R Z6232 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3976,(R Z7182 u82 82),(R u65 Z232 65)⟩,⟨Z1239,(R Z4868 u102 102),Z1239,Z1239⟩,⟨Z2095,(R Z5677 u102 102),Z2095,Z2095⟩,⟨(R u60 Z3093 60),Z6526,(R u60 Z3093 60),(R u60 Z3093 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4168 u78 78),Z7351,(R u65 Z434 65)⟩,⟨Z1397,(R Z5003 u102 102),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5859,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 (R u60 Z3270 60) 63),(R Z6736 u92 92),(R u63 (R u60 Z3270 60) 63),(R u63 (R u60 Z3270 60) 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4519 u102 102),(R Z7658 u92 92),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5144 u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z6092,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3531,Z6900,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R Z7047 u82 82),(R u65 Z70 65)⟩,⟨Z1049,(R Z4765 u78 78),Z1049,Z1049⟩,⟨Z1911,Z5536,Z1911,Z1911⟩,⟨(R u49 Z2920 49),Z6306,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4018,(R Z7219 u82 82),(R (R Z296 u86 86) u102 102)⟩,⟨Z1288,Z4897,Z1288,Z1288⟩,⟨(R u106 Z2172 106),(R Z5720 u102 102),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3166 127),Z6566,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z488,Z4330,Z7434,Z488⟩,⟨Z1480,(R Z5025 u102 102),Z1480,Z1480⟩,⟨(R u49 Z2515 49),Z5978,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3323,(R Z6762 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z729 15),Z4568,Z7709,(R u15 Z729 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5166 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6124 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3574,Z6922,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,Z7104,(R u65 Z130 65)⟩,⟨(R u22 Z1093 22),(R Z4817 u102 102),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5562,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u60 Z2969 60),Z6410,(R u60 Z2969 60),(R u60 Z2969 60)⟩⟩,⟨⟨(R u79 Z340 79),Z4072,(R Z7245 u82 82),(R u79 Z340 79)⟩,⟨Z1304,Z4952,Z1304,Z1304⟩,⟨(R Z2237 u108 108),(R Z5758 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u110 Z3222 110),Z6621,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z545 79),Z4384,(R Z7577 u92 92),(R u79 Z545 79)⟩,⟨Z1506,(R Z5088 u78 78),Z1506,Z1506⟩,⟨(R u113 Z2537 113),Z6018,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,Z6816,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z753 79),(R Z4618 u102 102),Z7774,(R u79 Z753 79)⟩,⟨Z1784,Z5430,Z1784,Z1784⟩,⟨Z2767,Z6164,Z2767,Z2767⟩,⟨Z3620,Z6960,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,Z6991,(R u65 Z22 65)⟩,⟨Z811,Z4709,Z811,Z811⟩,⟨Z1822,Z5472,Z1822,Z1822⟩,⟨(R u127 Z2837 127),(R Z6203 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z185,Z3876,Z7144,Z185⟩,⟨Z1181,(R Z4850 u102 102),Z1181,Z1181⟩,⟨(R u104 Z2066 104),(R Z5621 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3062 127),(R Z6482 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4134 u78 78),(R Z7292 u82 82),(R u104 Z394 104)⟩,⟨Z1364,(R Z4982 u102 102),Z1364,Z1364⟩,⟨(R Z2319 u46 46),(R Z5806 u102 102),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3257 127),Z6718,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4474,(R Z7634 u92 92),(R Z612 u92 92)⟩,⟨(R Z1548 u86 86),(R Z5117 u78 78),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2593 u82 82),(R Z6056 u92 92),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3493,Z6861,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3732,Z7025,(R u1 Z39 1)⟩,⟨(R u84 Z948 84),Z4747,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1860,Z5515,Z1860,Z1860⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6248 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3992,(R (R Z7190 u82 82) u92 92),(R u65 Z239 65)⟩,⟨Z1257,(R Z4873 u102 102),Z1257,Z1257⟩,⟨(R Z2105 u42 42),Z5702,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3128 63),Z6535,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4176 u78 78),Z7395,(R u65 Z447 65)⟩,⟨(R u60 Z1404 60),Z5008,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5882,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),Z6746,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z669 u78 78),Z4534,(R Z7677 u92 92),(R Z669 u78 78)⟩,⟨(R Z1628 u24 24),(R Z5149 u78 78),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2647,Z6099,Z2647,Z2647⟩,⟨Z3538,(R (R Z6905 u82 82) u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3771,Z7057,(R u1 Z92 1)⟩,⟨Z1069,Z4802,Z1069,Z1069⟩,⟨(R Z1918 u102 102),Z5541,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2932 49),Z6319,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,Z4032,(R Z7226 u82 82),Z300⟩,⟨Z1292,(R Z4906 u78 78),Z1292,Z1292⟩,⟨(R u106 Z2182 106),Z5728,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3198 u46 46),Z6579,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u106 Z500 106),Z4340,Z7459,(R u106 Z500 106)⟩,⟨Z1493,Z5031,Z1493,Z1493⟩,⟨(R u113 Z2525 113),Z5986,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,(R Z6781 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z739 15),Z4578,Z7731,(R u15 Z739 15)⟩,⟨Z1712,(R Z5180 u78 78),Z1712,Z1712⟩,⟨(R u113 Z2738 113),Z6132,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,Z6930,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z152,Z3837,(R Z7108 u92 92),Z152⟩,⟨(R (R u22 Z1097 22) u24 24),Z4823,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R Z1998 u40 40),Z5578,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u106 Z2997 106),Z6440,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z346 79),Z4080,(R Z7249 u82 82),(R u79 Z346 79)⟩,⟨Z1308,(R Z4957 u102 102),Z1308,Z1308⟩,⟨(R u60 (R u44 Z2248 44) 60),Z5774,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u63 Z3234 63),Z6662,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4404,Z7591,(R u79 Z556 79)⟩,⟨Z1510,(R (R Z5093 u78 78) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2542 49),Z6023,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3413,(R Z6820 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z760 15),Z4634,Z7817,(R u15 Z760 15)⟩,⟨Z1788,(R Z5445 u102 102),Z1788,Z1788⟩,⟨(R u22 Z2773 22),(R Z6172 u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3637,Z6969,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,Z6998,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4718,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z1832 44),(R Z5480 u102 102),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u127 Z2847 127),(R Z6212 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z194,Z3880,Z7172,Z194⟩,⟨(R u88 Z1218 88),Z4858,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 Z2076 104),Z5655,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u60 (R u44 Z3081 44) 60),(R Z6488 u92 92),(R u60 (R u44 Z3081 44) 60),(R u60 (R u44 Z3081 44) 60)⟩⟩,⟨⟨Z406,(R Z4146 u78 78),Z7305,Z406⟩,⟨Z1383,Z4990,Z1383,Z1383⟩,⟨(R u110 Z2330 110),(R Z5811 u102 102),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3261 127),Z6722,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4498,(R Z7641 u92 92),(R (R Z616 u92 92) u108 108)⟩,⟨(R (R Z1552 u78 78) u86 86),(R (R Z5129 u78 78) u102 102),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨(R u49 Z2608 49),Z6066,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3500,Z6886,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,Z7036,(R u1 Z43 1)⟩,⟨Z969,(R Z4754 u78 78),Z969,Z969⟩,⟨Z1873,Z5522,Z1873,Z1873⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6272,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z256,Z4000,(R Z7196 u82 82),Z256⟩,⟨Z1264,Z4880,Z1264,Z1264⟩,⟨(R u106 Z2112 106),Z5709,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3140 63),Z6546,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,(R Z4188 u78 78),Z7422,Z459⟩,⟨(R u60 Z1413 60),Z5013,(R u60 Z1413 60),(R u60 Z1413 60)⟩,⟨Z2454,Z5954,Z2454,Z2454⟩,⟨(R u127 Z3298 127),(R Z6751 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z692,Z4542,Z7688,Z692⟩,⟨(R u88 Z1646 88),(R Z5154 u78 78),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u84 Z2683 84),Z6108,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3543,(R Z6909 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z7071,(R u65 Z115 65)⟩,⟨(R Z1074 u86 86),Z4807,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1923,Z5548,Z1923,Z1923⟩,⟨(R u113 Z2946 113),Z6342,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4045,(R (R Z7230 u82 82) u92 92),(R u15 Z309 15)⟩,⟨Z1296,(R Z4910 u78 78),Z1296,Z1296⟩,⟨(R u44 Z2192 44),Z5743,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R Z3202 u46 46),Z6594,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z512,Z4354,Z7488,Z512⟩,⟨Z1497,Z5044,Z1497,Z1497⟩,⟨(R u113 Z2529 113),Z5994,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3355,Z6792,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z744 79),(R Z4592 u102 102),Z7739,(R u79 Z744 79)⟩,⟨(R Z1736 u42 42),(R Z5191 u78 78),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2745 113),Z6140,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3596,Z6936,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3849,Z7118,(R Z164 u20 20)⟩,⟨Z1129,(R Z4829 u102 102),Z1129,Z1129⟩,⟨Z2003,Z5587,Z2003,Z2003⟩,⟨(R u106 Z3010 106),(R Z6450 u92 92),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z375 u40 40),Z4092,(R Z7256 u82 82),(R Z375 u40 40)⟩,⟨Z1324,Z4963,Z1324,Z1324⟩,⟨(R u60 (R u44 Z2252 44) 60),Z5780,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R u63 Z3239 63),Z6670,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z567,Z4418,Z7599,Z567⟩,⟨(R u22 Z1514 22),(R Z5099 u78 78),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2546 49),Z6031,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,Z6829,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z764 15),Z4646,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1799,Z5454,Z1799,Z1799⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6184 u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3644,(R Z6973 u92 92),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33861 ok33861)
