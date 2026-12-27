import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s38873 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 765693307761541140) (lf 57349)) (node (lf 1581217) (lf 981902379597906006) (lf 7969939304621831503942) (lf 1581217)) (node (lf 1613957) (lf 837769591081353270) (lf 1613957) (lf 1613957)) (node (lf 16040911015) (lf 1004417078461595704) (lf 16040911015) (lf 16040911015))) (node (node (lf 1188989885118226436) (lf 3359067) (lf 7674647266661679644710) (lf 1188989885118226436)) (node (lf 103365704237196) (lf 102259413696528) (lf 103365704237196) (lf 103365704237196)) (node (lf 100948774286038799349235726) (lf 1080977167783411784) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880275) (lf 122609103372362) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 102265520603152) (lf 7674674294856513683506) (lf 10403094675)) (node (lf 1499191) (lf 864776895194464284) (lf 1499191) (lf 1499191)) (node (lf 16443285653) (lf 1004413776705437704) (lf 16443285653) (lf 16443285653)) (node (lf 16846315739) (lf 7674611221371986198536) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 963877534318641198) (lf 936849883737489464) (lf 14698111123)) (node (lf 33539064438813) (lf 1116987273641525292) (lf 33539064438813) (lf 33539064438813)) (node (lf 794719) (lf 122605479362580) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 666609717912698892) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597575) (lf 3547567) (lf 7969822183543728963604) (lf 1597575)) (node (lf 11745419399) (lf 1135030264486920288) (lf 9002956978249003581520) (lf 11745419399)) (node (lf 8486466157489704943750) (lf 8855401025763917086774) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 1098983325056270396) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 3162467) (lf 7674737338654227218470) (lf 13624270987)) (node (lf 1071961176664260774) (lf 136347495497744) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781650092566125265038) (lf 1135043453861691464) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980549861) (lf 115455097012306) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286293) (lf 136350381572112) (lf 7674737345251296985138) (lf 1286293)) (node (lf 9076653869361651925142) (lf 8855364982673246896156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 1004396184787566604) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792886373586534460) (lf 7748461248061741924360) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280076) (lf 1080963977066709046) (lf 882808887232200764) (lf 85837127663781805736280076)) (node (lf 103916399599773) (lf 9150666019036560490540) (lf 103916399599773) (lf 103916399599773)) (node (lf 106390194929471083827036192) (lf 972882534013272102) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3318163) (lf 9002812825677532119052) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 882786896999645204) (lf 4630683653)) (node (lf 10994736881380184383498) (lf 1134992876326060048) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1663051) (lf 1135009369000837178) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 107758515617860) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246853) (lf 3178869) (lf 7305739408983605051434) (lf 10537246853)) (node (lf 1369155863667114000) (lf 1080987063388209168) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 12396716473473078722576) (lf 8855446079352376918102) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16577650871) (lf 14966161500) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659209) (lf 1008913529384468508) (lf 1098976173398786098) (lf 10134659209)) (node (lf 2039993) (lf 6862972516317008347180) (lf 2039993) (lf 2039993)) (node (lf 1549291054346977352) (lf 122604942491660) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1007679) (lf 7969876220142187741192) (lf 1007679) (lf 1007679))) (node (node (lf 778273) (lf 927847087293972544) (lf 972880879779774524) (lf 778273)) (node (lf 516143) (lf 9297996778346138517550) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 1004410480452206634) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 7674728317161321299980) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3293521) (lf 7969930269934786052116) (lf 11208302727)) (node (lf 1417261) (lf 95662343831568) (lf 1417261) (lf 1417261)) (node (lf 14027415749) (lf 8855401031261475225664) (lf 14027415749) (lf 14027415749)) (node (lf 7584211053) (lf 1004421477447696454) (lf 7584211053) (lf 7584211053))) (node (node (lf 9346855575561) (lf 3539325) (lf 7674737340853250474026) (lf 9346855575561)) (node (lf 7852204083) (lf 7084333436405832597532) (lf 7852204083) (lf 7852204083)) (node (lf 14430134419) (lf 630578720997998600) (lf 14430134419) (lf 14430134419)) (node (lf 16712114393) (lf 6789068426640514777096) (lf 16712114393) (lf 16712114393))) (node (node (lf 828750302433935496) (lf 1008913530458210348) (lf 9002893914660080746552) (lf 828750302433935496)) (node (lf 102816351084699) (lf 837764093523214380) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357895706) (lf 882810540257738772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023615) (lf 9002947931467330224136) (lf 2023615) (lf 2023615))) (node (node (lf 1564823) (lf 117660831105096) (lf 9002947964452679057476) (lf 1564823)) (node (lf 1597507) (lf 8265069182209072152622) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 1004413779524010034) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 9002983962463372509196) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3522871) (lf 7231925398996240449556) (lf 155655)) (node (lf 1400995) (lf 1080981571400237142) (lf 9002983994349209714758) (lf 1400995)) (node (lf 43435608825863) (lf 8043645207327418089526) (lf 43435608825863) (lf 43435608825863)) (node (lf 16712081639) (lf 122607895412792) (lf 16712081639) (lf 16712081639))) (node (node (lf 1006739467) (lf 3244381) (lf 7674674288259443916838) (lf 1006739467)) (node (lf 12617883788) (lf 927847081589604368) (lf 12617883788) (lf 12617883788)) (node (lf 114912858300615) (lf 1008923970718318664) (lf 114912858300615) (lf 114912858300615)) (node (lf 16309182643) (lf 945870277333106768) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 10939334672) (lf 9002839868166017318962) (lf 14161207443)) (node (lf 65424633258023) (lf 8265006121918684200988) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098997070428668052) (lf 972852292678778888) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16846119099) (lf 6789203534629336137736) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 1080959579020197934) (lf 945857082992246840) (lf 8043618171440365453450)) (node (lf 4362575901) (lf 8855364991469339918380) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 1098959680724262932) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 9002758782482003574796) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335443) (lf 3260741) (lf 7231970434992514236436) (lf 1335443)) (node (lf 15503515783) (lf 1135039060579942512) (lf 114356457799760) (lf 15503515783)) (node (lf 48933703852103) (lf 9150593966940080570422) (lf 48933703852103) (lf 48933703852103)) (node (lf 16846250187) (lf 1004411581708681284) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 7748569350945473429542) (lf 7453250302387237781643)) (node (lf 4362461229) (lf 1008919572671741968) (lf 4362461229) (lf 4362461229)) (node (lf 62127843434569) (lf 9298122896727891165262) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147495) (lf 1098993770618060882) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838659603) (lf 774708756574732316) (lf 7969903264829696196658) (lf 5838659603)) (node (lf 4362543159) (lf 9150548916650155622428) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164807) (lf 882782499154460684) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606975676) (lf 9002839845076273135624) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88521223348365) (lf 1135014320695902262) (lf 7969885255928744820796) (lf 88521223348365)) (node (lf 139101174472877) (lf 819750794525327406) (lf 139101174472877) (lf 139101174472877)) (node (lf 1153045214564909264) (lf 105014501408806) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227913) (lf 7453313345080875483148) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 7674737328758622568468) (lf 13221568645)) (node (lf 102815948431499) (lf 864785690750451728) (lf 102815948431499) (lf 102815948431499)) (node (lf 12175328513094792527882) (lf 981890277923422272) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449731119) (lf 122608700719172) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3375481) (lf 828755797172748330) (lf 1171471)) (node (lf 7718002739) (lf 1135039055815114768) (lf 7718002739) (lf 7718002739)) (node (lf 16175079633) (lf 9298276023513268551766) (lf 16175079633) (lf 16175079633)) (node (lf 13872528070710259515480) (lf 134155384815724) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14563860617) (lf 1135014318951071772) (lf 7674692312553558081592) (lf 14563860617)) (node (lf 67623924949035) (lf 8043564137036567134252) (lf 67623924949035) (lf 67623924949035)) (node (lf 1777879) (lf 1098955282677751820) (lf 1777879) (lf 1777879)) (node (lf 115457138689183988937637950) (lf 7674737322161552801800) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 188431) (lf 981890282822516800) (lf 1098981670956924988) (lf 188431)) (node (lf 1564847) (lf 8043645202929371578414) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 93464864456746) (lf 1876131) (lf 1876131)) (node (lf 3326229) (lf 891789699281633292) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3277139) (lf 945837291782946836) (lf 11208417415)) (node (lf 3020251149) (lf 1008901980485435408) (lf 3020251149) (lf 3020251149)) (node (lf 13960298692) (lf 8855419045659984740416) (lf 13960298692) (lf 13960298692)) (node (lf 16175194321) (lf 1098987173548294214) (lf 16175194321) (lf 16175194321))) (node (node (lf 2214731789) (lf 3441023) (lf 9002902914162754109482) (lf 2214731789)) (node (lf 417813) (lf 8043564128240474112028) (lf 417813) (lf 417813)) (node (lf 133605361377491) (lf 860278797419986952) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956054201) (lf 7674512142180183867400) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 972878685320429704) (lf 1116999921515298860) (lf 7969885253729721565240) (lf 972878685320429704)) (node (lf 9224227824150620029098) (lf 7600923344060025405484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 999919527894007962) (lf 1004411578487455764) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105473) (lf 9002983960264349253640) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627507527822) (lf 131952334995528) (lf 9002983993249698086980) (lf 8191210140627507527822)) (node (lf 680003) (lf 8855401021365870575662) (lf 680003) (lf 680003)) (node (lf 958565) (lf 97862910967858) (lf 958565) (lf 958565)) (node (lf 3162407) (lf 6789149498030877360148) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 801722104780570644) (lf 1106053)) (node (lf 160535408902148) (lf 1008926174237950042) (lf 7969930299621600002122) (lf 160535408902148)) (node (lf 98531217821732469624815622) (lf 9298023804341949300790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974501) (lf 882808887433527356) (lf 1974501) (lf 1974501))) (node (node (lf 2885804043) (lf 3318163) (lf 9002839861568947552294) (lf 2885804043)) (node (lf 3154436111) (lf 1080969471201902608) (lf 3154436111) (lf 3154436111)) (node (lf 114912858267791) (lf 1080983764853276744) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389599349) (lf 114355585384528) (lf 8389599349) (lf 8389599349))) (node (node (lf 7748434236364146507923) (lf 117658683621392) (lf 846774593728774194) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 927827290380369948) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254355) (lf 74774039224328) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727732019293) (lf 7969795155348894924808) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51129505521677) (lf 1135002774548742190) (lf 972878681830260792) (lf 51129505521677)) (node (lf 68723839311901) (lf 8855401020266358947884) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 860288695038050342) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 765688908641288204) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3211591) (lf 7969840197942238478356) (lf 872488965)) (node (lf 1515687) (lf 864776894657298448) (lf 9002984000946279481426) (lf 1515687)) (node (lf 44535120437257) (lf 7896071256936496496698) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930667) (lf 936856487451033668) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887652990688889487364) (lf 3260781) (lf 972868786225610790) (lf 9887652990688889487364)) (node (lf 7583834159) (lf 981902372551442448) (lf 7583834159) (lf 7583834159)) (node (lf 62127843434513) (lf 8855446074954330406990) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130803) (lf 122610042765400) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237127) (lf 837759151358033948) (lf 7748569357542543196210) (lf 1237127)) (node (lf 12953526455) (lf 9150566931048665137180) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061472918) (lf 909804096918732812) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754468896956) (lf 7674692286165279014920) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 720662262378037388) (lf 981891933633462330) (lf 909830484996472892) (lf 720662262378037388)) (node (lf 1135012671898730668) (lf 9150404811357684154414) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 9445746397715736690848) (lf 1098969576328912934) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3178765) (lf 828739303424589836) (lf 3178765) (lf 3178765)))) (node (node (node (lf 882786900221427845) (lf 3359055) (lf 9002902902068126203924) (lf 882786900221427845)) (node (lf 129205167055019) (lf 981879282806915088) (lf 129205167055019) (lf 129205167055019)) (node (lf 15772278987) (lf 1135012667535720512) (lf 15772278987) (lf 15772278987)) (node (lf 16175194287) (lf 1004413780866187334) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723143) (lf 3506553) (lf 846770195682263082) (lf 5301723143)) (node (lf 133603213598867) (lf 7084324429206577840156) (lf 133603213598867) (lf 133603213598867)) (node (lf 63228026183699) (lf 9298239996915272777818) (lf 63228026183699) (lf 63228026183699)) (node (lf 13872528070710259286072) (lf 6936606350433440595976) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14563942549) (lf 864785697394393132) (lf 9002857885863061717048) (lf 14563942549)) (node (lf 94905178124558541550665770) (lf 9297942734051098345516) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843417) (lf 1004393986301149204) (lf 1843417) (lf 1843417)) (node (lf 2105567) (lf 9002902895471056437256) (lf 2105567) (lf 2105567))) (node (node (lf 1319055) (lf 1080969474624847936) (lf 891820485607211076) (lf 1319055)) (node (lf 8657575993) (lf 9298023799943902789678) (lf 8657575993) (lf 8657575993)) (node (lf 1892515) (lf 1098971775352168490) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 9002920912068589207564) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3424599) (lf 972858890620960788) (lf 1122313)) (node (lf 368653) (lf 864791188308672528) (lf 368653) (lf 368653)) (node (lf 13557596300) (lf 9150593972437638709312) (lf 13557596300) (lf 13557596300)) (node (lf 7852679251) (lf 945866978798223434) (lf 7852679251) (lf 7852679251))) (node (node (lf 5436088337) (lf 89620666875920) (lf 9002947950159027896362) (lf 5436088337)) (node (lf 4094107669) (lf 9297942725255005323292) (lf 4094107669) (lf 4094107669)) (node (lf 16443449555) (lf 860288693024784392) (lf 16443449555) (lf 16443449555)) (node (lf 8389615731) (lf 666607518889443336) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959660571) (lf 837765199141748782) (lf 7674755362948341383224) (lf 3959660571)) (node (lf 1548349) (lf 8855301941074556616748) (lf 1548349) (lf 1548349)) (node (lf 68725987057755) (lf 936830092729516052) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067521) (lf 6789068428839538032652) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830173) (lf 138551552344136) (lf 7674755370644922777670) (lf 6509830173)) (node (lf 1728707) (lf 9298140893534214635566) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1098983324385181746) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 7674593213570546450452) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 7305739396888977145876) (lf 1597573)) (node (lf 1324114369164197927) (lf 1080987066810892384) (lf 972888577434910794) (lf 1324114369164197927)) (node (lf 1035945575865442498) (lf 1116992771199664182) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925227) (lf 103360469106748) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3473761) (lf 7674728331454972461094) (lf 10403029131)) (node (lf 131403384971431) (lf 117653516124176) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717199) (lf 1117015860944044104) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980549875) (lf 1098992666073096272) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312403) (lf 123156241842192) (lf 7969876243231931924530) (lf 10537312403)) (node (lf 100617327796375) (lf 1080949679992668188) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426781003799) (lf 1099000913752653832) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329235005) (lf 7231952413996934955016) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569869) (lf 927848737836482614) (lf 1098979471933669432) (lf 51131384569869)) (node (lf 68723570745373) (lf 9298140892434703007788) (lf 68723570745373) (lf 68723570745373)) (node (lf 106390194929471084095537232) (lf 1004410480183771174) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3219847) (lf 7231925394598193938444) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 7453367392674450538516) (lf 1409392645)) (node (lf 1400875) (lf 981870486713761808) (lf 1098997064119582808) (lf 1400875)) (node (lf 12101424440460528091144) (lf 9298023806540972556346) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13429788193594314407980) (lf 1004418178778546244) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 95118293049483) (lf 3441009) (lf 6789203553321033809962) (lf 95118293049483)) (node (lf 7583670289) (lf 1135024762163740688) (lf 7583670289) (lf 7583670289)) (node (lf 62128917192721) (lf 8265123247394833252438) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880279) (lf 1098997069152944216) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 107212853280796) (lf 972875382221635634) (lf 14429642899)) (node (lf 16711622839) (lf 9150666010240467468316) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769431) (lf 1004418175020449804) (lf 66526963769431) (lf 66526963769431)) (node (lf 1056863) (lf 846751503984590856) (lf 1056863) (lf 1056863))) (node (node (lf 846764701413179532) (lf 1135009371618508858) (lf 936852082760745020) (lf 846764701413179532)) (node (lf 1135012671898615964) (lf 7896044228741662457902) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 876647) (lf 860288695306485802) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 7969840193544191967244) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764852231) (lf 3490127) (lf 909808494763917332) (lf 4764852231)) (node (lf 8633913991695816810658) (lf 1135001672419213328) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15772246155) (lf 8855365002464456196160) (lf 15772246155) (lf 15772246155)) (node (lf 16040911023) (lf 1004418178912763974) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 3375485) (lf 7969876238833885413418) (lf 11745222791)) (node (lf 1089973376418857106) (lf 8855211860285916020764) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12470512453668770955282) (lf 9298276029010826690656) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130777) (lf 630578720796672008) (lf 16712130777) (lf 16712130777))) (node (node (lf 12416458889) (lf 927836092177694764) (lf 7748515317645549535288) (lf 12416458889)) (node (lf 103916399648923) (lf 8264961094718503436332) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398278219) (lf 1004400583371014164) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 7748569334452799012872) (lf 2056415) (lf 2056415))) (node (node (lf 1269903) (lf 1135012670153392192) (lf 9002920942854914785348) (lf 1269903)) (node (lf 1153027620231151800) (lf 1008901980485648430) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 882810542271004722) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 9002947933666353479692) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205138888510980100) (lf 3178841) (lf 1098959680724369428) (lf 9740205138888510980100)) (node (lf 4094009357) (lf 1080963973643681808) (lf 4094009357) (lf 4094009357)) (node (lf 61028331806795) (lf 9298276011418640646208) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577896691) (lf 1004421477716131914) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 95668450738192) (lf 1098971775352274986) (lf 5570207763)) (node (lf 7852204053) (lf 7084387479601361141788) (lf 7852204053) (lf 7852204053)) (node (lf 16443400341) (lf 882780300131205128) (lf 16443400341) (lf 16443400341)) (node (lf 16980599027) (lf 7969741112153366380552) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 95668450951214) (lf 909828287046959160) (lf 10537361547)) (node (lf 68723839311931) (lf 963864884029227052) (lf 68723839311931) (lf 68723839311931)) (node (lf 1567320846489067610) (lf 972882532805312532) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8657969249) (lf 7674512144379207122956) (lf 8657969249) (lf 8657969249))) (node (node (lf 10625756967207516209168) (lf 1080977173353726030) (lf 7969930297422576746566) (lf 10625756967207516209168)) (node (lf 11953940559313576148996) (lf 9150666020136072118318) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2023655) (lf 882806688410271800) (lf 2023655) (lf 2023655)) (node (lf 3359023) (lf 6936741465019331723284) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 9002776801278559600660) (lf 90117)) (node (lf 1843361) (lf 1008923975214694486) (lf 9002956972751445442630) (lf 1843361)) (node (lf 1630279) (lf 864791188845625398) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 972882535221231672) (lf 16577781959) (lf 16577781959))) (node (node (lf 1122439) (lf 3490139) (lf 9002812839971183280166) (lf 1122439)) (node (lf 12617883818) (lf 1080966172666970128) (lf 12617883818) (lf 12617883818)) (node (lf 100949364644900102929465358) (lf 1117005965339246664) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 1098989367538040895) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 107214866432016) (lf 7969822200036403380274) (lf 12013707411)) (node (lf 31339772796967) (lf 7600923335263932383260) (lf 31339772796967) (lf 31339772796967)) (node (lf 134154915823812) (lf 1004417075240370184) (lf 134154915823812) (lf 134154915823812)) (node (lf 16846315707) (lf 7969759126551875895304) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 981880387217866798) (lf 936849884811231288) (lf 12550627467)) (node (lf 68723570860077) (lf 1135001672419442732) (lf 68723570860077) (lf 68723570860077)) (node (lf 778331) (lf 105013293449236) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 9002677717688710758412) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1204363) (lf 3178821) (lf 828743701471100948) (lf 1204363)) (node (lf 15503581351) (lf 1117024659922944112) (lf 972891874896052304) (lf 15503581351)) (node (lf 44535120453701) (lf 9150548930943806783542) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181262891) (lf 1099000917242314812) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3228003) (lf 7969885243834116915238) (lf 11476885643)) (node (lf 1071961176664260750) (lf 138546787188752) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8781650092016033906830) (lf 8043744299713359953998) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982863588) (lf 122609640112210) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1220741) (lf 136352529055760) (lf 7969885250431186681906) (lf 1220741)) (node (lf 9076653869361651826838) (lf 9298086840443081441308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 860285394758287372) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245757) (lf 7969822176946659196936) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736230924) (lf 1080971125167358006) (lf 882808888305942588) (lf 85837127663781805736230924)) (node (lf 139100906021037) (lf 9298239971626505338924) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345441489) (lf 972868785353195558) (lf 141302345441489) (lf 141302345441489)) (node (lf 3350935) (lf 6936804511016068513804) (lf 3350935) (lf 3350935)))) (node (node (node (lf 565253) (lf 3490121) (lf 882786898073387028) (lf 565253)) (node (lf 102816082665643) (lf 783720896249823248) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081278475) (lf 8265123232001670463546) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 122608700588100) (lf 7584210991) (lf 7584210991))) (node (node (lf 11610988677) (lf 3228021) (lf 7453313361573549899818) (lf 11610988677)) (node (lf 1466419) (lf 1117015860944044048) (lf 1466419) (lf 1466419)) (node (lf 15101206735) (lf 9150593984532266614870) (lf 15101206735) (lf 15101206735)) (node (lf 9150697582724241866934) (lf 134148203995228) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416376981) (lf 1080953531236483100) (lf 7231970454783723536440) (lf 12416376981)) (node (lf 1531963) (lf 7084333445201925619756) (lf 1531963) (lf 1531963)) (node (lf 1549304248486510664) (lf 76973062479884) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 974959) (lf 882780299929878536) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 927848738507571264) (lf 972880880853516348) (lf 221207)) (node (lf 1581247) (lf 864786790799114286) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 1004411579963850794) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 7969876222341210996748) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355786375) (lf 3162451) (lf 936830092528189460) (lf 13355786375)) (node (lf 368683) (lf 927837185984806928) (lf 368683) (lf 368683)) (node (lf 14027415693) (lf 9150548936441364922432) (lf 14027415693) (lf 14027415693)) (node (lf 8657969261) (lf 122608834805830) (lf 8657969261) (lf 8657969261))) (node (node (lf 1140973577) (lf 3359103) (lf 7969885246033140170794) (lf 1140973577)) (node (lf 499763) (lf 783712101901647900) (lf 499763) (lf 499763)) (node (lf 16309248211) (lf 1004379691844468744) (lf 16309248211) (lf 16309248211)) (node (lf 16712114361) (lf 6936642379230459625480) (lf 16712114361) (lf 16712114361))) (node (node (lf 972865490509791368) (lf 1080958479508570156) (lf 7453376419664914595896) (lf 972865490509791368)) (node (lf 138001260109995) (lf 8855274919476792344620) (lf 138001260109995) (lf 138001260109995)) (node (lf 120410684874907) (lf 882786897200971796) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958111) (lf 7969939270536971042824) (lf 1958111) (lf 1958111))) (node (node (lf 1826967) (lf 119859854393416) (lf 7969939303522319876164) (lf 1826967)) (node (lf 565315) (lf 8855364992568851546158) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1004417078058942514) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 76973062455308) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 7305712375291212873748) (lf 155659)) (node (lf 1466531) (lf 1117010366271782998) (lf 108858899660870) (lf 1466531)) (node (lf 98531217821735768226848834) (lf 8265006136212335362102) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1974503) (lf 1098979471933562936) (lf 1974503) (lf 1974503))) (node (node (lf 1812045835) (lf 3277149) (lf 7969822193439333613606) (lf 1812045835)) (node (lf 1433647) (lf 963875879145439248) (lf 1433647) (lf 1433647)) (node (lf 131405666967755) (lf 1080981565829988424) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224480056519836713138) (lf 972891881539829840) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 13086818320) (lf 7231970451485188653106) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 8855301932278463594524) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134154513055892) (lf 1004421473286946824) (lf 134154513055892) (lf 134154513055892)) (node (lf 9298289549712696230074) (lf 7231925392399170682888) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 1080971124630487086) (lf 945857084065988664) (lf 1286173)) (node (lf 8389140541) (lf 9150512896649229615148) (lf 8389140541) (lf 8389140541)) (node (lf 1827035) (lf 1099000914557960212) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 6936741460621285212172) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597587) (lf 3293509) (lf 7453331363877431509012) (lf 1597587)) (node (lf 100617059360903) (lf 1135043458626453624) (lf 1098992666073071696) (lf 100617059360903)) (node (lf 44535120453641) (lf 9298167919530025418806) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846250155) (lf 909834889686761540) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3178861) (lf 7969930279830390702118) (lf 1155085)) (node (lf 3154485265) (lf 1080977167783411728) (lf 3154485265) (lf 3154485265)) (node (lf 44535523123217) (lf 8265123242996786741326) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121147479) (lf 1098993765584724050) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691175943) (lf 878296495806578716) (lf 909824987438334002) (lf 3691175943)) (node (lf 8120639543) (lf 9298122869240100470812) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571270) (lf 1004410478438940684) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606975676) (lf 7231970428395444469768) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914654638221) (lf 864793393975787578) (lf 891816086486958140) (lf 103914654638221)) (node (lf 139101174472861) (lf 7896026214343152943150) (lf 139101174472861) (lf 139101174472861)) (node (lf 1013431976446263456) (lf 91266713640998) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260681) (lf 7674674273965792755724) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3260747) (lf 7969885233938512265236) (lf 10000375941)) (node (lf 129205167038635) (lf 94562832187408) (lf 129205167038635) (lf 129205167038635)) (node (lf 12175328519691862294538) (lf 1008911876090298432) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194347) (lf 1098986074036666436) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 3424633) (lf 9002839863767970807850) (lf 3154255887)) (node (lf 102816619585683) (lf 1135043453861691408) (lf 102816619585683) (lf 102816619585683)) (node (lf 131956429430990) (lf 8855446081551400173658) (lf 131956429430990) (lf 131956429430990)) (node (lf 13872528070710259515448) (lf 5460866824533992112136) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14564139159) (lf 783720904101576748) (lf 7969840217733447778360) (lf 14564139159)) (node (lf 67623924949019) (lf 8264925065921484406828) (lf 67623924949019) (lf 67623924949019)) (node (lf 15101272279) (lf 1099000914021089292) (lf 15101272279) (lf 15101272279)) (node (lf 2105595) (lf 7969885227341442498568) (lf 2105595) (lf 2105595))) (node (node (lf 86441664369572614215221262) (lf 981891934036115520) (lf 7674737355146901635140) (lf 86441664369572614215221262)) (node (lf 1581121) (lf 8265006131814288850990) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 122606955757610) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 9002902897670079692812) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3293523) (lf 945837292856688660) (lf 13355901063)) (node (lf 7315234859) (lf 1080959575597105168) (lf 7315234859) (lf 7315234859)) (node (lf 114362766885004) (lf 9150566950839874437184) (lf 114362766885004) (lf 114362766885004)) (node (lf 17248952529) (lf 1098987168514957382) (lf 17248952529) (lf 17248952529))) (node (node (lf 5435957261) (lf 3473791) (lf 7969930282029413957674) (lf 5435957261)) (node (lf 958515) (lf 8264925057125391384604) (lf 958515) (lf 958515)) (node (lf 133605092909203) (lf 747672311309844488) (lf 133605092909203) (lf 133605092909203)) (node (lf 16711884985) (lf 7748299118475156291592) (lf 16711884985) (lf 16711884985))) (node (node (lf 972878685320413320) (lf 1135001675037114412) (lf 891813887463702584) (lf 972878685320413320)) (node (lf 9224227824150620029082) (lf 7896071249239915102252) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126021967331868826) (lf 909808493555867668) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658067577) (lf 74774039199752) (lf 8658067577) (lf 8658067577))) (node (node (lf 1318945) (lf 131954482479176) (lf 107759388033092) (lf 1318945)) (node (lf 1614019) (lf 9150548926545760272430) (lf 1614019) (lf 1614019)) (node (lf 827461) (lf 122607492628530) (lf 827461) (lf 827461)) (node (lf 3211559) (lf 6936723450620822208532) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 9002812830075578630164) (lf 1138821)) (node (lf 1368103) (lf 1008926176385433690) (lf 9002947967751213940810) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 927841584031531062) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040037) (lf 972882535489667132) (lf 2040037) (lf 2040037))) (node (node (lf 5033287691) (lf 3375457) (lf 7674692302657953431590) (lf 5033287691)) (node (lf 7449468967) (lf 1116998268757737488) (lf 7449468967) (lf 7449468967)) (node (lf 131405666967695) (lf 1117012562409111624) (lf 131405666967695) (lf 131405666967695)) (node (lf 13724936103172250681444) (lf 122609505894480) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1220629) (lf 117660831105040) (lf 9002857882564526833714) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 963856087936204828) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106587159) (lf 122604674187272) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727732019261) (lf 801715507710803976) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537050976269) (lf 864791194952532022) (lf 9002983986652628320312) (lf 33537050976269)) (node (lf 4094009373) (lf 9150548925446248644652) (lf 4094009373) (lf 4094009373)) (node (lf 53332555800657) (lf 860290894061338662) (lf 53332555800657) (lf 53332555800657)) (node (lf 9482761497348356702400) (lf 765688909715030028) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 846758099980615700) (lf 1409359877)) (node (lf 1368201) (lf 85766739034128) (lf 1098993765584699474) (lf 1368201)) (node (lf 48933166948361) (lf 8265006138411358617658) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930605) (lf 936856481008582724) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652997286160605194) (lf 3309933) (lf 9002983976757023670310) (lf 9887652997286160605194)) (node (lf 7583686673) (lf 1008923970718318608) (lf 7583686673) (lf 7583686673)) (node (lf 62128917192777) (lf 9150593980134220103758) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130791) (lf 118760074477656) (lf 16712130791) (lf 16712130791))) (node (node (lf 1499287) (lf 878304192388087836) (lf 7969930286427460468786) (lf 1499287)) (node (lf 12953526455) (lf 8855446047466539712540) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 1004413776973873164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056891) (lf 7748479262460251439112) (lf 1056891) (lf 1056891))) (node (node (lf 846764701413228692) (lf 1008908582051905594) (lf 909830486070214716) (lf 846764701413228692)) (node (lf 1135012671898730652) (lf 9297978763947629002798) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 843877) (lf 1099000915765919782) (lf 843877) (lf 843877)) (node (lf 3195149) (lf 828739304498331660) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3408207) (lf 7674755343157132083220) (lf 1105927)) (node (lf 129204361715851) (lf 1008900880973791248) (lf 129204361715851) (lf 129204361715851)) (node (lf 13893197963) (lf 7896134310629814681664) (lf 13893197963) (lf 13893197963)) (node (lf 16040943823) (lf 936857580520210502) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 3539321) (lf 9002857878166480322602) (lf 5301985295)) (node (lf 837769598262853778) (lf 774704902646890524) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12470512453668972421186) (lf 9298276025712291807322) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13872528070710125068344) (lf 7231754255613330292744) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 12416360585) (lf 878307491996762156) (lf 7305793459875714990136) (lf 12416360585)) (node (lf 94905178124558541550665754) (lf 7084369473998944649260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2040025) (lf 860280997248581652) (lf 2040025) (lf 2040025)) (node (lf 2105535) (lf 7969903241739952013320) (lf 2105535) (lf 2105535))) (node (node (lf 1564833) (lf 1080971125838446656) (lf 9002902928456405270596) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 927837185985019950) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 1099000916034355242) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 7969930265536739541004) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133315338247) (lf 3473751) (lf 9002983966861419020308) (lf 40133315338247)) (node (lf 892973) (lf 100060390408208) (lf 892973) (lf 892973)) (node (lf 13960249484) (lf 9298167925027583557696) (lf 13960249484) (lf 13960249484)) (node (lf 7852679219) (lf 1004418179181199434) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907356971112272592904) (lf 107212852920336) (lf 972870984175124522) (lf 82209907356971112272592904)) (node (lf 7852236857) (lf 7084369465202851627036) (lf 7852236857) (lf 7852236857)) (node (lf 14564352149) (lf 828737104602660872) (lf 14564352149) (lf 14564352149)) (node (lf 8389615707) (lf 9002677715489687502856) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 878304193596047406) (lf 7748542339243313807416) (lf 6107144219)) (node (lf 4362575931) (lf 9150449846254446313516) (lf 4362575931) (lf 4362575931)) (node (lf 53332555816989) (lf 1004417076045676564) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034801) (lf 6936642381429482881036) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346513) (lf 1008919577168183374) (lf 7969903275824812474438) (lf 4362346513)) (node (lf 1613893) (lf 8855446057362144362542) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1099000916571226162) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 7969741118750436147220) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 7453313349478921994260) (lf 1138823)) (node (lf 1324114368627269638) (lf 1080987068958376032) (lf 9002983996548232970314) (lf 1324114368627269638)) (node (lf 963883583311200390) (lf 1135007169977581622) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449976939) (lf 105015977803836) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 3490145) (lf 7969876236634862157862) (lf 11476770955)) (node (lf 131403384971407) (lf 119852807815184) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297862) (lf 1135030259721961544) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104933028069) (lf 1099000918584492112) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220755) (lf 123158389325840) (lf 882803389674061874) (lf 1220755)) (node (lf 135801968418983) (lf 1116978477548503068) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151174) (lf 860268902083624972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68726792364093) (lf 7305739390291907379208) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85835946946058649289785356) (lf 963877534855512118) (lf 7305793462074738245692) (lf 85835946946058649289785356)) (node (lf 106115557187757) (lf 8855446056262632734764) (lf 106115557187757) (lf 106115557187757)) (node (lf 106389051217826615441096736) (lf 1004411579695415334) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3260675) (lf 7969795157547918180364) (lf 3260675) (lf 3260675)))) (node (node (node (lf 106501) (lf 3375433) (lf 7674728321559367811092) (lf 106501)) (node (lf 32438747504683) (lf 1008892084880637968) (lf 1098997064119713880) (lf 32438747504683)) (node (lf 12101460469257547055112) (lf 1008908577555415098) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13429788191944845590572) (lf 972885278027612228) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10537246859) (lf 3457393) (lf 7231925411090868355114) (lf 10537246859)) (node (lf 7583834129) (lf 1008926169741606928) (lf 7583834129) (lf 7583834129)) (node (lf 12396716473473078771784) (lf 8855419057754612645974) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577880247) (lf 1098997064119607384) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 963877533110681628) (lf 972875383295377458) (lf 12282159239)) (node (lf 1581241) (lf 9298239962830412316700) (lf 1581241) (lf 1581241)) (node (lf 66526426882121) (lf 972882532268441612) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007735) (lf 9002857859474782650376) (lf 1007735) (lf 1007735))) (node (node (lf 270363) (lf 1135014320964337722) (lf 936852083834486844) (lf 270363)) (node (lf 532543) (lf 8264979110216524578862) (lf 532543) (lf 532543)) (node (lf 942183) (lf 1004403883382341674) (lf 942183) (lf 942183)) (node (lf 3326221) (lf 846753701934104588) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 909808495837659156) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 819750793317302288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314800843) (lf 9150512907644345892928) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 972886377069330495) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 3391869) (lf 882798991627550762) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 9150359765465805717532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438020456222074355730) (lf 9298276037806919712880) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130745) (lf 630578721870413832) (lf 16712130745) (lf 16712130745))) (node (node (lf 14563942537) (lf 963877534184423468) (lf 7969876246530466807864) (lf 14563942537)) (node (lf 138001394393267) (lf 8855256905078282829868) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626206978123) (lf 1004403881905946644) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056383) (lf 7969930263337716285448) (lf 2056383) (lf 2056383))) (node (node (lf 1564827) (lf 1135014321366990912) (lf 7969930296323065118788) (lf 1564827)) (node (lf 9445602264933595545760) (lf 1080959575597318190) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990819) (lf 882803389875388466) (lf 1990819) (lf 1990819)) (node (lf 3277089) (lf 9002956940865608237068) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205138888510980100) (lf 3211609) (lf 6936741474914936373286) (lf 9740205138888510980100)) (node (lf 7315365933) (lf 1116992771199516688) (lf 7315365933) (lf 7315365933)) (node (lf 61028197556295) (lf 963883575726948424) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 111057050501194) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570256915) (lf 107214061027344) (lf 6936804531906789441586) (lf 5570256915)) (node (lf 499733) (lf 837755297430192156) (lf 499733) (lf 499733)) (node (lf 16443449541) (lf 1004410478170505224) (lf 16443449541) (lf 16443449541)) (node (lf 16980599019) (lf 9002758780282980319240) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 107214061240366) (lf 9002920936257845018680) (lf 12550643867)) (node (lf 4094124077) (lf 981879282807144492) (lf 4094124077) (lf 4094124077)) (node (lf 1567305453124927516) (lf 972858889748545556) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8657969217) (lf 7748299120674179547148) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319069) (lf 1117005968225271886) (lf 936857580318883910) (lf 1319069)) (node (lf 11953940559313576148996) (lf 9298239972726016966702) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892551) (lf 1004410481391730744) (lf 1892551) (lf 1892551)) (node (lf 3408175) (lf 7231889370199221420052) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 6789203541226405904404) (lf 155653)) (node (lf 15101075617) (lf 1008923977362178134) (lf 972886377337913414) (lf 15101075617)) (node (lf 47834058006599) (lf 7600923349557583544374) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 1004421476508172344) (lf 16577781927) (lf 16577781927))) (node (node (lf 1122437) (lf 3539291) (lf 7231952430489609371686) (lf 1122437)) (node (lf 11611226252) (lf 1116994970222805008) (lf 11611226252) (lf 11611226252)) (node (lf 100949364644900102929432590) (lf 1135020364117164104) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 1098989367538212938) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 105564055535632) (lf 828760194145517618) (lf 14161191059)) (node (lf 31339772698647) (lf 7896071240443822080028) (lf 31339772698647) (lf 31339772698647)) (node (lf 118761350267028) (lf 945830694914506760) (lf 118761350267028) (lf 118761350267028)) (node (lf 16846250203) (lf 765686709618032648) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 1008901984982138926) (lf 9002947957855609290808) (lf 14698111115)) (node (lf 68723570860061) (lf 7896134299634698403884) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 81371108990996) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 6789149493632830849036) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335435) (lf 3195205) (lf 828743702544842772) (lf 1335435)) (node (lf 12282290311) (lf 1117024662070427760) (lf 972891875969794128) (lf 12282290311)) (node (lf 48933166964805) (lf 8265123229802647207990) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 891820491177246788) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 3260771) (lf 9002902911963730853926) (lf 13624369291)) (node (lf 1071961176664227982) (lf 963883575726948368) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712209) (lf 8265105228598277226574) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 115455969452114) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 138549404860432) (lf 891810588928819250) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 8043744272225569259548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 1004403881369075724) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719037) (lf 828737104401334280) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86322065875085) (lf 1116992774085738550) (lf 9002893916859104002108) (lf 86322065875085)) (node (lf 139100906021021) (lf 6863008546213539004462) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709622460577) (lf 1004421475300212774) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178761) (lf 7231952416195958210572) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 9002893894868871446548) (lf 9463472261)) (node (lf 96218878664843) (lf 819749693805658128) (lf 96218878664843) (lf 96218878664843)) (node (lf 12175328519692063694914) (lf 927847081589669952) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449960527) (lf 107764958199876) (lf 7449960527) (lf 7449960527))) (node (node (lf 11611119757) (lf 3277173) (lf 7674674290458467172394) (lf 11611119757)) (node (lf 3959873587) (lf 1135030259721961488) (lf 3959873587) (lf 3959873587)) (node (lf 16174948559) (lf 9298167937122211463254) (lf 16174948559) (lf 16174948559)) (node (lf 2039929) (lf 134155384815708) (lf 2039929) (lf 2039929))) (node (node (lf 14563860629) (lf 1116999920441557020) (lf 7305757431078695960632) (lf 14563860629)) (node (lf 33539064487979) (lf 783720897994670124) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272279) (lf 122604942622732) (lf 15101272279) (lf 15101272279)) (node (lf 974943) (lf 882780301003620360) (lf 974943) (lf 974943))) (node (node (lf 221199) (lf 963875884313002048) (lf 9002983988851651575868) (lf 221199)) (node (lf 1564859) (lf 7600923345159537033262) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 972882534281707562) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 882782500026875916) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3195219) (lf 936830093601931284) (lf 11208351879)) (node (lf 7315234859) (lf 963865983540641808) (lf 7315234859) (lf 7315234859)) (node (lf 13624713357) (lf 9298122889031309770816) (lf 13624713357) (lf 13624713357)) (node (lf 7584194641) (lf 108858899685446) (lf 7584194641) (lf 7584194641))) (node (node (lf 1140957193) (lf 3383707) (lf 891806190882308138) (lf 1140957193)) (node (lf 4094058517) (lf 7600842270470639566876) (lf 4094058517) (lf 4094058517)) (node (lf 14698569875) (lf 666607518017028104) (lf 14698569875) (lf 14698569875)) (node (lf 17249018073) (lf 7231790284410349322248) (lf 17249018073) (lf 17249018073))) (node (node (lf 972878685320429716) (lf 1080971124496269356) (lf 7674737348549831868472) (lf 972878685320429716)) (node (lf 138001260109979) (lf 9297996777246626889772) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407790235) (lf 1004410478975811604) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958079) (lf 972852292477452296) (lf 1958079) (lf 1958079))) (node (node (lf 1564815) (lf 123156241842248) (lf 972885277826285636) (lf 1564815)) (node (lf 581699) (lf 9150512897748741242926) (lf 581699) (lf 581699)) (node (lf 893029) (lf 972882534818578482) (lf 893029) (lf 893029)) (node (lf 3309861) (lf 1098955282677727244) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 7674647256766074994708) (lf 548875)) (node (lf 368645) (lf 1117010368419266646) (lf 1098987168514932806) (lf 368645)) (node (lf 98530627489893313900199942) (lf 8855301946572114755638) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040039) (lf 1099000916973879352) (lf 2040039) (lf 2040039))) (node (node (lf 2885787659) (lf 3293533) (lf 828753597075750950) (lf 2885787659)) (node (lf 3154468903) (lf 981890277923356688) (lf 3154468903) (lf 3154468903)) (node (lf 114912858300559) (lf 1135024762163740744) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 972891875097378896) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 113260637044752) (lf 7674692309255023198258) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 9150449837458353291292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134154915709076) (lf 74773166784520) (lf 134154915709076) (lf 134154915709076)) (node (lf 2072701) (lf 7305712368694143107080) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069845) (lf 1116988376039227438) (lf 9002956965054864048184) (lf 51129237069845)) (node (lf 35738221912093) (lf 9298086849239174463532) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827031) (lf 860285396503117862) (lf 1827031) (lf 1827031)) (node (lf 17248952545) (lf 7674611223571009454092) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7674692292762348781588) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 774704900767711248) (lf 1098992666073202768) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 9150666024534118629430) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772246187) (lf 909834883244310596) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559941) (lf 3195245) (lf 9002947947960004640806) (lf 15944059559941)) (node (lf 7583686701) (lf 1117005965339246608) (lf 7583686701) (lf 7583686701)) (node (lf 62128917192783) (lf 8855419053356566134862) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 1099000918718709842) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 783715955829489692) (lf 909824988512075826) (lf 5838921751)) (node (lf 66524816023607) (lf 8265123215508996046876) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191327264458147414166) (lf 891789698409218060) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140754468946108) (lf 7305757404690416893960) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 103914386137229) (lf 878307492936286266) (lf 891816087560699964) (lf 103914386137229)) (node (lf 139100905906333) (lf 8264961095818015064110) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564909216) (lf 1098969576328650790) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293449) (lf 7748461250260765179916) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 891794096254402580) (lf 13221601413)) (node (lf 129204227498123) (lf 927836086473162768) (lf 129204227498123) (lf 129204227498123)) (node (lf 99740291233317385788735498) (lf 1080969471201968192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 1098986069003329604) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 3449251) (lf 7674692304856976687146) (lf 5301739535)) (node (lf 133603213631667) (lf 6420241642551826022428) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728595) (lf 9150593986731289870426) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950812216) (lf 6567671468958578475016) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10805747849) (lf 878297596391964716) (lf 846777891189915704) (lf 10805747849)) (node (lf 67623924883483) (lf 8855220876281263800364) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885015) (lf 860278798225293332) (lf 16711885015) (lf 16711885015)) (node (lf 2105591) (lf 891787499184635912) (lf 2105591) (lf 2105591))) (node (node (lf 1319067) (lf 1008911880586788928) (lf 7969885260326791331908) (lf 1319067)) (node (lf 4362575929) (lf 8855301942174068244526) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 93465736896554) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 7969903243938975268876) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3342675) (lf 9002956945263654748180) (lf 13356032135)) (node (lf 59926403964941) (lf 1116988373152940048) (lf 59926403964941) (lf 59926403964941)) (node (lf 114362766885004) (lf 9298140903429819285568) (lf 114362766885004) (lf 114362766885004)) (node (lf 140753663541456) (lf 1099000917913403462) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 2214731785) (lf 3506559) (lf 936842187156095018) (lf 2214731785)) (node (lf 7852154901) (lf 8855220867485170778140) (lf 7852154901) (lf 7852154901)) (node (lf 8929206034056095482002) (lf 1004393985495842824) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445854497302812229816) (lf 7969660047360073564168) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1269787) (lf 819750800632234030) (lf 891813888537444408) (lf 1269787)) (node (lf 9224227824150619963546) (lf 8043645201829859950636) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126021967331803290) (lf 909808494965243924) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8658067569) (lf 1098953083654471688) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214830097) (lf 136350381572168) (lf 1098986069003305028) (lf 2214830097)) (node (lf 1630403) (lf 9298122879135705120814) (lf 1630403) (lf 1630403)) (node (lf 2007269) (lf 105015306715186) (lf 2007269) (lf 2007269)) (node (lf 3227943) (lf 7231871355800711905300) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 6936804515414115024916) (lf 1204357)) (node (lf 56628003266567) (lf 1080983768276009050) (lf 9002956974950468698186) (lf 56628003266567)) (node (lf 127008023109831) (lf 1008906378532159542) (lf 127008023109831) (lf 127008023109831)) (node (lf 2040049) (lf 1004421476776607804) (lf 2040049) (lf 2040049))) (node (node (lf 5033517067) (lf 3408225) (lf 846767996659007526) (lf 5033517067)) (node (lf 91277957943849737030778894) (lf 1135012667535654928) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405532717255) (lf 1135026961187029064) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028083) (lf 114356457824336) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1946329107) (lf 119857706909712) (lf 7305793456577180106802) (lf 1946329107)) (node (lf 101717107957927) (lf 981870486714122268) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 1098983321566609416) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329366109) (lf 9002812823478508863496) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237020685) (lf 878307492667850806) (lf 101162318266424) (lf 51129237020685)) (node (lf 8389107757) (lf 8265123224305089069100) (lf 8389107757) (lf 8389107757)) (node (lf 53332555800609) (lf 882810541465698342) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162371) (lf 9002776796880513089548) (lf 3162371) (lf 3162371)))) (node (node (node (lf 73733) (lf 3260743) (lf 846758101054357524) (lf 73733)) (node (lf 1515657) (lf 927827290380009488) (lf 1098993765584830546) (lf 1515657)) (node (lf 48933703852041) (lf 8855301948771138011194) (lf 48933703852041) (lf 48933703852041)) (node (lf 110016824881924623630630956) (lf 1004417079266902084) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9887652997285959254020) (lf 3342701) (lf 1098969576328888358) (lf 9887652997285959254020)) (node (lf 4362444817) (lf 1080981565829988368) (lf 4362444817) (lf 4362444817)) (node (lf 53331750363153) (lf 9298167932724164952142) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130775) (lf 118754504335448) (lf 16712130775) (lf 16712130775))) (node (node (lf 1761431) (lf 864780749122306076) (lf 936846586276347954) (lf 1761431)) (node (lf 1515703) (lf 9150593952646429409308) (lf 1515703) (lf 1515703)) (node (lf 1777753) (lf 936825694683004940) (lf 1777753) (lf 1777753)) (node (lf 1056887) (lf 7969840191345168711688) (lf 1056887) (lf 1056887))) (node (node (lf 846764701413228684) (lf 1008913531397734458) (lf 7748569363040101335100) (lf 846764701413228684)) (node (lf 9298023808194401632412) (lf 7084387489496965791790) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 876645) (lf 860285396771553322) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 9002839847275296391180) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 7748542319452104507412) (lf 2617319431)) (node (lf 129205167022219) (lf 1080958476085461008) (lf 129205167022219) (lf 129205167022219)) (node (lf 15772377291) (lf 8043708263219759530048) (lf 15772377291) (lf 15772377291)) (node (lf 16040943791) (lf 1004417079401119814) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 3187075) (lf 7453367404769078444074) (lf 11745222795)) (node (lf 1089973376620322978) (lf 8043555121041219354652) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12470404365078690807826) (lf 9150666047623862812768) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130805) (lf 7674476113383164837896) (lf 16712130805) (lf 16712130805))) (node (node (lf 14563844233) (lf 94568939323436) (lf 7453367412465659838520) (lf 14563844233)) (node (lf 94905178124558541550600218) (lf 819749695013699628) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711950553) (lf 1004396185324437524) (lf 16711950553) (lf 16711950553)) (node (lf 2056439) (lf 909801897694150664) (lf 2056439) (lf 2056439))) (node (node (lf 1826977) (lf 1116998271643877440) (lf 7969903274725300846660) (lf 1826977)) (node (lf 141300197728441) (lf 963865983540854830) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925315) (lf 1004403883919212594) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 936825694481678348) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133315338245) (lf 3490135) (lf 81371108966420) (lf 40133315338245)) (node (lf 7315365933) (lf 963870381587218448) (lf 7315365933) (lf 7315365933)) (node (lf 1695823) (lf 9150666030031676768320) (lf 1695823) (lf 1695823)) (node (lf 8255332435) (lf 972888583004946506) (lf 8255332435) (lf 8255332435))) (node (node (lf 1204243) (lf 94568939094032) (lf 972870985248866346) (lf 1204243)) (node (lf 466965) (lf 819740898920677404) (lf 466965) (lf 466965)) (node (lf 16443400389) (lf 1004403881100640264) (lf 16443400389) (lf 16443400389)) (node (lf 8389615675) (lf 7231871349203642138632) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107389979) (lf 864786796906020910) (lf 7969903268128231079992) (lf 6107389979)) (node (lf 35738222026797) (lf 9298023798844391161900) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718605853) (lf 945837291984273428) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034785) (lf 7305577262904345001996) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830161) (lf 1008919579315667022) (lf 9002920943954426413126) (lf 6509830161)) (node (lf 1459221259681833026) (lf 9150593962542034059310) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 6912794663) (lf 1004406083345154104) (lf 6912794663) (lf 6912794663)) (node (lf 3195179) (lf 747678908178284564) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 7674674278363839266836) (lf 1204359)) (node (lf 1324114369164140550) (lf 1117015863829921888) (lf 1098989367538188362) (lf 1324114369164140550)) (node (lf 1035941177349128326) (lf 8265069186607118663734) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255283307) (lf 103361341546556) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624254603) (lf 3514795) (lf 882796793678037030) (lf 13624254603)) (node (lf 131403384938639) (lf 123151745351696) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191291231262545068174) (lf 1117024657037197384) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980582645) (lf 972892974609006674) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312403) (lf 131952334995472) (lf 882803390747803698) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 1134992876326420508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 666609717040283660) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658288700) (lf 7453313342881852227592) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127537679366701088780) (lf 981891933365026870) (lf 7674728343549600366652) (lf 85837127537679366701088780)) (node (lf 106115557187741) (lf 9150593961442522431532) (lf 106115557187741) (lf 106115557187741)) (node (lf 106390194929471084095537184) (lf 909818390569893926) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3285391) (lf 801717705660317708) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3408201) (lf 7748515297854340235284) (lf 4630618117)) (node (lf 10994736881380318609451) (lf 1080949679992307728) (lf 134148204101724) (lf 10994736881380318609451)) (node (lf 12101460473106039095304) (lf 1080966172667084858) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 13429788193594314358828) (lf 1004421477313478724) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11610988683) (lf 3482023) (lf 9002812842170206535722) (lf 11610988683)) (node (lf 1369155863667130412) (lf 1117012562409111568) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 12396644407632502259728) (lf 9150566962934502342742) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781975) (lf 1099000919121363032) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 981891931620196380) (lf 9002983983354093436978) (lf 14429642887)) (node (lf 16711688377) (lf 9298275991627431346204) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769417) (lf 972854491702034444) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007727) (lf 7305793433487435923464) (lf 1007727) (lf 1007727))) (node (node (lf 270359) (lf 105564055601216) (lf 9002947960054632546364) (lf 270359)) (node (lf 516155) (lf 8855274920576303972398) (lf 516155) (lf 516155)) (node (lf 942187) (lf 882810541734133802) (lf 942187) (lf 942187)) (node (lf 3375377) (lf 846753703007846412) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3211601) (lf 9002920916466635718676) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 837765192095219728) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206509461643) (lf 9298086860234290741312) (lf 129206509461643) (lf 129206509461643)) (node (lf 8855513644349823500462) (lf 972886383981690950) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 3416479) (lf 882798992701292586) (lf 13892968591)) (node (lf 466995) (lf 9297933718055750565916) (lf 466995) (lf 466995)) (node (lf 14698602707) (lf 122604673818632) (lf 14698602707) (lf 14698602707)) (node (lf 17249018101) (lf 9002641686692668473352) (lf 17249018101) (lf 17249018101))) (node (node (lf 14564139169) (lf 981879287706239020) (lf 882806688208945208) (lf 14564139169)) (node (lf 103916399583387) (lf 9150404810258172526636) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398212635) (lf 860290892853379092) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023663) (lf 936823495458422792) (lf 2023663) (lf 2023663))) (node (node (lf 1826971) (lf 113260637044808) (lf 936856480807256132) (lf 1826971)) (node (lf 1153027620231151776) (lf 1116988373153153070) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8929278100447367282850) (lf 1004410480989077554) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 972854491500707852) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188989884648439812) (lf 3227993) (lf 6789203551122010554406) (lf 1188989884648439812)) (node (lf 7315234829) (lf 1135007169977434128) (lf 7315234829) (lf 7315234829)) (node (lf 43435743043599) (lf 981897974504865864) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662547) (lf 122609103241290) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 100066497314832) (lf 7231952437086679138354) (lf 5570453523)) (node (lf 958525) (lf 8855274910680699322396) (lf 958525) (lf 958525)) (node (lf 14564237461) (lf 1004411577682149384) (lf 14564237461) (lf 14564237461)) (node (lf 16980599003) (lf 6789167505832317108232) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 927837191689322542) (lf 7748569360841078079544) (lf 14698127515)) (node (lf 4094124061) (lf 1008900880974020652) (lf 4094124061) (lf 4094124061)) (node (lf 1567320846287716380) (lf 1004421474092253204) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8657838145) (lf 7969660049559096819724) (lf 8657838145) (lf 8657838145))) (node (node (lf 12953329821) (lf 1117005970372755534) (lf 936857581392625734) (lf 12953329821)) (node (lf 1459221259480481796) (lf 9298276001523035996206) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1892519) (lf 1004411580903374904) (lf 1892519) (lf 1892519)) (node (lf 3211569) (lf 7674611227969055965204) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90119) (lf 3506487) (lf 6936777493816350752788) (lf 90119)) (node (lf 1368227) (lf 1080981569252753494) (lf 972886378411655238) (lf 1368227)) (node (lf 56630151028807) (lf 7896071254737473241142) (lf 56630151028807) (lf 56630151028807)) (node (lf 15503777959) (lf 101162318291000) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3178845) (lf 7453313359374526644262) (lf 1138699)) (node (lf 103365704237196) (lf 105557948629008) (lf 103365704237196) (lf 103365704237196)) (node (lf 100949364644899552838074382) (lf 981902372551442504) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846315699) (lf 1099000918181838922) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 107215269134352) (lf 828760195219259442) (lf 12013723795)) (node (lf 30239992635415) (lf 8043645193033766928412) (lf 30239992635415) (lf 30239992635415)) (node (lf 134154915823764) (lf 1004418174752014344) (lf 134154915823764) (lf 134154915823764)) (node (lf 16846250171) (lf 765686710691774472) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 1008913530592428078) (lf 7969939296925250109496) (lf 14698373275)) (node (lf 4362575917) (lf 8265069181109560524844) (lf 4362575917) (lf 4362575917)) (node (lf 778319) (lf 122605479493652) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 747674511205515276) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597579) (lf 3227973) (lf 9002839851673342902292) (lf 1597579)) (node (lf 15503646887) (lf 1135039058432458864) (lf 9002983999846767853648) (lf 15503646887)) (node (lf 40136939708425) (lf 8855446061760190873654) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 891820484734795844) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3309923) (lf 9002920926362240368678) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 981897974504865808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412361) (lf 8855401038958056620110) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147507) (lf 122609640243282) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237015) (lf 138551552344080) (lf 9002902918560800620594) (lf 1237015)) (node (lf 1515577) (lf 8265105201110486532124) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 882810539720867852) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754468946164) (lf 828737105475076104) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 103914386186381) (lf 1116999922186387510) (lf 7674737350748855124028) (lf 103914386186381)) (node (lf 106115557073053) (lf 7084369475098456277038) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345441441) (lf 122606687322150) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211529) (lf 7305739392490930634764) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 7453376399873705295892) (lf 10000343173)) (node (lf 129204361732267) (lf 837764092583575568) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175256455500754599946) (lf 963875879145504832) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449927759) (lf 107759388057668) (lf 7449927759) (lf 7449927759))) (node (node (lf 774704907278172292) (lf 3252619) (lf 7969822195638356869162) (lf 774704907278172292)) (node (lf 3959840787) (lf 1117024657037197328) (lf 3959840787) (lf 3959840787)) (node (lf 132506252353743) (lf 9150666042126304673878) (lf 132506252353743) (lf 132506252353743)) (node (lf 66528305946681) (lf 134148204101727) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12416376969) (lf 1134996726765027356) (lf 7453331383668640809016) (lf 12416376969)) (node (lf 32439015923739) (lf 7895990184446622285868) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885015) (lf 1098983321835044876) (lf 16711885015) (lf 16711885015)) (node (lf 909407) (lf 9002893888271801679880) (lf 909407) (lf 909407))) (node (node (lf 778267) (lf 963877535526600768) (lf 103361341521980) (lf 778267)) (node (lf 1564855) (lf 7896071250339426730030) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 1004421475568648234) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 9002893890470824935436) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3227987) (lf 9002947938064399990804) (lf 13355835527)) (node (lf 4094009387) (lf 981880382318559248) (lf 4094009387) (lf 4094009387)) (node (lf 14027366541) (lf 8265123235300205346880) (lf 14027366541) (lf 14027366541)) (node (lf 13577380161132323242064) (lf 122608834936902) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 44531361882121) (lf 3408255) (lf 891806191956049962) (lf 44531361882121)) (node (lf 7852236851) (lf 7895990175650529263644) (lf 7852236851) (lf 7852236851)) (node (lf 16309182611) (lf 1004384089891045384) (lf 16309182611) (lf 16309182611)) (node (lf 17249018041) (lf 7453151213295266594824) (lf 17249018041) (lf 17249018041))) (node (node (lf 972878684649324680) (lf 1116987276527599660) (lf 7748524324844804292664) (lf 972878684649324680)) (node (lf 7010609527555859234970) (lf 864785691287486508) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1126021967331868874) (lf 891794096455729172) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445859000902036996286) (lf 972852293551194120) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826959) (lf 123158389325896) (lf 972885278900027460) (lf 1826959)) (node (lf 614467) (lf 8265105211006091182126) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1004421476105519154) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 1098955282677858316) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 9518817189505810874372) (lf 3440955) (lf 7969795161945964691476) (lf 9518817189505810874372)) (node (lf 827437) (lf 1135024766928781398) (lf 1098987168515063878) (lf 827437)) (node (lf 98531217785703672605851654) (lf 9150449851752004452406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081637) (lf 882810542942093372) (lf 16712081637) (lf 16712081637))) (node (node (lf 5033271307) (lf 3342685) (lf 828753598149492774) (lf 5033271307)) (node (lf 7449468971) (lf 1008911876090232848) (lf 7449468971) (lf 7449468971)) (node (lf 131405666967751) (lf 1008926169741606984) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727597867123) (lf 1004421478118785104) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161436819) (lf 113262784528400) (lf 7969840214434912895026) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 9298023790048298139676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 122604674056200) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727732084845) (lf 7674647250169005228040) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129505521685) (lf 1116999921649516590) (lf 972878680756518968) (lf 51129505521685)) (node (lf 68723839311917) (lf 8265105209906579554348) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827023) (lf 1004400584578973734) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 7969759128750899150860) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1089541) (lf 3162439) (lf 7748479269057321205780) (lf 1089541)) (node (lf 12416508041) (lf 783712100156669968) (lf 972892974407680082) (lf 12416508041)) (node (lf 48933703852101) (lf 864793387868880954) (lf 48933703852101) (lf 48933703852101)) (node (lf 1126030764498567338) (lf 1004413780731969604) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 24740957921293) (lf 3244397) (lf 972868785151868966) (lf 24740957921293)) (node (lf 4362461201) (lf 1135020364117164048) (lf 4362461201) (lf 4362461201)) (node (lf 53331750412305) (lf 9298140911126400680014) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986667575) (lf 118760074346584) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237139) (lf 878301993364799516) (lf 9002920932959310135346) (lf 1237139)) (node (lf 8120705081) (lf 8855419025868775440412) (lf 8120705081) (lf 8120705081)) (node (lf 9076798002144061571222) (lf 1004411577950584844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105000128700) (lf 7453331357280361742344) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 6936696433977169445004) (lf 963877535123947578) (lf 7969903270327254335548) (lf 6936696433977169445004)) (node (lf 864795044787617948) (lf 8855256906177794457646) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1153045214564843680) (lf 1098983323579875366) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326217) (lf 7969822179145682452492) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 891794097328144404) (lf 13221666949)) (node (lf 102816082649227) (lf 963864884028997648) (lf 102816082649227) (lf 102816082649227)) (node (lf 14698537163) (lf 1116998268757803072) (lf 14698537163) (lf 14698537163)) (node (lf 16175194319) (lf 1099000917779185732) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723147) (lf 3473785) (lf 7969840210036866383914) (lf 5301723147)) (node (lf 133602945163411) (lf 6715389547731715719196) (lf 133602945163411) (lf 133602945163411)) (node (lf 63228026216531) (lf 9298167939321234718810) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872496543863466033208) (lf 6789032397843495747592) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416458901) (lf 837764099630121004) (lf 846777892263657528) (lf 12416458901)) (node (lf 94902964506261946789871642) (lf 9150368781461153497132) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16711950553) (lf 747678908379611156) (lf 16711950553) (lf 16711950553)) (node (lf 2105583) (lf 891787500258377736) (lf 2105583) (lf 2105583))) (node (node (lf 1319063) (lf 1008913531800387648) (lf 891820484533469252) (lf 1319063)) (node (lf 4362543137) (lf 9150449847353957941294) (lf 4362543137) (lf 4362543137)) (node (lf 1892547) (lf 122606955888682) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 909804096717406220) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 972858889547218964) (lf 7305658333200028598407)) (node (lf 499757) (lf 1135002771930857488) (lf 499757) (lf 499757)) (node (lf 13960298636) (lf 8855446067257749012544) (lf 13960298636) (lf 13960298636)) (node (lf 1990771) (lf 936859779543466058) (lf 1990771) (lf 1990771))) (node (node (lf 5435957257) (lf 3539327) (lf 936842188229836842) (lf 5435957257)) (node (lf 499769) (lf 9150368772665060474908) (lf 499769) (lf 499769)) (node (lf 14564352197) (lf 1004396184519131144) (lf 14564352197) (lf 14564352197)) (node (lf 2056315) (lf 666607517815701512) (lf 2056315) (lf 2056315))) (node (node (lf 1946378259) (lf 878301994572759086) (lf 9002902921859335503928) (lf 1946378259)) (node (lf 9224227823600260169882) (lf 8265006130714777223212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 1004413777510744084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 1098953083654602760) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346525) (lf 136352529055816) (lf 1098986069003436100) (lf 4362346525)) (node (lf 1663171) (lf 8855419035764380090414) (lf 1663171) (lf 1663171)) (node (lf 1876165) (lf 122607492759602) (lf 1876165) (lf 1876165)) (node (lf 3309863) (lf 7453232284685629177876) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 7231952420594004721684) (lf 1335429)) (node (lf 1324087980348203014) (lf 1135026965952036954) (lf 972888576361168970) (lf 1324087980348203014)) (node (lf 118211393151111) (lf 1080963973643829302) (lf 118211393151111) (lf 118211393151111)) (node (lf 136355549855972) (lf 105015977672764) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 9597722763) (lf 3440993) (lf 9002857875967457067046) (lf 9597722763)) (node (lf 96218744414351) (lf 113254932742160) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 1080987063388209224) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114419) (lf 122609506025552) (lf 16712114419) (lf 16712114419))) (node (node (lf 1243008891726479364) (lf 119859854393360) (lf 7674728338052042227762) (lf 1243008891726479364)) (node (lf 135802102669491) (lf 1008892084880998428) (lf 135802102669491) (lf 135802102669491)) (node (lf 47834326425623) (lf 1098953083654496264) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329366077) (lf 6936804508817045258248) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569877) (lf 107214598111286) (lf 1098979471933538360) (lf 51131384569877)) (node (lf 8389107741) (lf 8855419034664868462636) (lf 8389107741) (lf 8389107741)) (node (lf 53332555735073) (lf 882796792805621798) (lf 53332555735073) (lf 53332555735073)) (node (lf 3187075) (lf 6789203536828359393292) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 9002857866071852417044) (lf 4630585349)) (node (lf 12349390984) (lf 963856087935844368) (lf 118754504310872) (lf 12349390984)) (node (lf 12101460473106039095364) (lf 9150449853951027707962) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 13429734148749317144620) (lf 945863680263340100) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887652997286160605188) (lf 3285391) (lf 1098969576329019430) (lf 9887652997286160605188)) (node (lf 7583834157) (lf 1117010363385823248) (lf 7583834157) (lf 7583834157)) (node (lf 62127843385361) (lf 9150666037728258162766) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712130743) (lf 122610042896472) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 878307490923020316) (lf 9002947954557074407474) (lf 12282159251)) (node (lf 16711622839) (lf 9298167905236374257692) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348809) (lf 945832893937762316) (lf 53332287348809) (lf 53332287348809)) (node (lf 1056879) (lf 846751502910849032) (lf 1056879) (lf 1056879))) (node (node (lf 846763051944411276) (lf 1080966176089964602) (lf 7969930291925018607676) (lf 846763051944411276)) (node (lf 1135011022429847708) (lf 837765193034842158) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 942181) (lf 1004400584847409194) (lf 942181) (lf 942181)) (node (lf 3260685) (lf 7674692288364302270476) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 7969903248337021779988) (lf 4764803079)) (node (lf 6862972516324592599178) (lf 1116987273641295888) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504331) (lf 8265069192104676802624) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 945864779774967878) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 3219847) (lf 7674728333653995716650) (lf 13892706443)) (node (lf 1089971177395601554) (lf 8264916049926136627228) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12470512451469747699730) (lf 9298240000213807661152) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775554777) (lf 7969624018563054534664) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14564139157) (lf 107213927022636) (lf 7674728341350577111096) (lf 14564139157)) (node (lf 103916399648939) (lf 7600878308063751618604) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 860285395295158292) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 9002920909869565952008) (lf 2056431) (lf 2056431))) (node (node (lf 1269911) (lf 1116999922857476160) (lf 909834883042984004) (lf 1269911)) (node (lf 869299194305118368) (lf 981880382318772270) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925283) (lf 860290894866645042) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 936825695555420172) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188959098322862084) (lf 3539287) (lf 1098959680724238356) (lf 1188959098322862084)) (node (lf 7315234829) (lf 1008906378532012048) (lf 7315234829) (lf 7315234829)) (node (lf 44535523139655) (lf 9298239982621621616704) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 972888576562495562) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 107213926793232) (lf 9002983978956046925866) (lf 3422724115)) (node (lf 958521) (lf 8264961085922410414108) (lf 958521) (lf 958521)) (node (lf 14161584277) (lf 882810539452432392) (lf 14161584277) (lf 14161584277)) (node (lf 8255135803) (lf 7674593206973476683784) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 878307492130979886) (lf 909828285973217336) (lf 10537361555)) (node (lf 35738222026781) (lf 927836086473392172) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 1004418175557320724) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034753) (lf 7453151215494289850380) (lf 8658034753) (lf 8658034753))) (node (node (lf 6510092321) (lf 1080977171206242382) (lf 7748569368537659473990) (lf 6510092321)) (node (lf 1459205866317692932) (lf 9298167915131978907694) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1958119) (lf 882810542673657912) (lf 1958119) (lf 1958119)) (node (lf 3309867) (lf 9002758786880050085908) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 7748461254658811691028) (lf 1335431)) (node (lf 12282355879) (lf 1117015865977405536) (lf 1098989367538319434) (lf 12282355879)) (node (lf 1035945575395639430) (lf 8265105215404137693238) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 122608163848252) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3539297) (lf 9002893904764476096550) (lf 11476787339)) (node (lf 855780147877691534) (lf 131948912115728) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092566125297806) (lf 1135039055815114824) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712114405) (lf 1004421478253002834) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312389) (lf 131954482479120) (lf 9002893911361545863218) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 8265069172313467502620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215052822) (lf 860278797688422412) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672121417788) (lf 7674674271766769500168) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 1008913531129298998) (lf 7969876248729490063420) (lf 85837127663781805736280084)) (node (lf 139101174472891) (lf 9298167914032467279916) (lf 139101174472891) (lf 139101174472891)) (node (lf 106390194929471084095471648) (lf 945847187588923430) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293443) (lf 801717706734059532) (lf 3293443) (lf 3293443)))) (node (node (node (lf 172037) (lf 3424585) (lf 7969876226739257507860) (lf 172037)) (node (lf 10994736874783114616842) (lf 1116978477548142608) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12101460473106039078920) (lf 1116994970222919738) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1957999) (lf 107764958068804) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 3506545) (lf 7231952432688632627242) (lf 95118293049477)) (node (lf 1369155862459154448) (lf 1135026961187029008) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 12396716473473078771728) (lf 9298140915524447191126) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577781943) (lf 7248535644) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 1008895937198424092) (lf 1098976173398655026) (lf 14429905047)) (node (lf 16711688377) (lf 6715398563727063498796) (lf 16711688377) (lf 16711688377)) (node (lf 12691900407449987498056) (lf 76972190040076) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1007711) (lf 7674728314962298044424) (lf 1007711) (lf 1007711))) (node (node (lf 270351) (lf 107215269199936) (lf 7969939299124273365052) (lf 270351)) (node (lf 516151) (lf 9150422825756193669166) (lf 516151) (lf 516151)) (node (lf 13060808272824844976194) (lf 882798991828877354) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3440913) (lf 9002857861673805905932) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134560903) (lf 3244369) (lf 7748569341049868779540) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 864786790262095888) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478159274122) (lf 8265105220901695832128) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 972886377539240006) (lf 1974385) (lf 1974385))) (node (node (lf 927837190347636870) (lf 3506557) (lf 9002893906963499352106) (lf 927837190347636870)) (node (lf 3825623061) (lf 6715398554930970476572) (lf 3825623061) (lf 3825623061)) (node (lf 16309215443) (lf 12818677855) (lf 16309215443) (lf 16309215443)) (node (lf 141303956283609) (lf 6567707497755597504520) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14564139145) (lf 1008900885470511148) (lf 882806689282687032) (lf 14564139145)) (node (lf 138001394393259) (lf 7084387488397454164012) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357961242) (lf 1004406080929234964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023647) (lf 936823496532164616) (lf 2023647) (lf 2023647))) (node (node (lf 1237135) (lf 113262784528456) (lf 936856481880997956) (lf 1237135)) (node (lf 1153027620231119008) (lf 1135002771931070510) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876069) (lf 1004411580500721714) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 972854492574449676) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188989885118226438) (lf 3277145) (lf 6936777503711955402790) (lf 1188989885118226438)) (node (lf 103915460059277) (lf 864793387331960848) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465414) (lf 1008919572671742024) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662515) (lf 111057922941002) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 107214597963792) (lf 7305739413381651562546) (lf 10134659219)) (node (lf 958485) (lf 9297996768450533867548) (lf 958485) (lf 958485)) (node (lf 16443449493) (lf 909801897895477256) (lf 16443449493) (lf 16443449493)) (node (lf 16980598971) (lf 7231889363602151653384) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 963865988708352046) (lf 7969930289725995352120) (lf 12550627475)) (node (lf 8389107771) (lf 1080958476085690412) (lf 8389107771) (lf 8389107771)) (node (lf 1826911) (lf 81370236551188) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 666609716838957068) (lf 17249050873) (lf 17249050873))) (node (node (lf 15100813469) (lf 1135020368882270286) (lf 9002947965552190685254) (lf 15100813469)) (node (lf 1876165) (lf 7084387493895012302902) (lf 1876165) (lf 1876165)) (node (lf 16040911047) (lf 909828286174543928) (lf 16040911047) (lf 16040911047)) (node (lf 3244337) (lf 7969759133148945661972) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p38873 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a02150c3c905410a9e1e482a68947163c25142578412095a12dc20904b5096610482588acf162c2b3445f87de117a930c20b24c112762c7849c8937163c24d44a18b1e128218fc3c7063d0c8e1e38322864b0f1c192436f878a0dba1b4c3c506d10d9e1e28366845b081c116425d84120972169c20b05a50b5e10582d689db0fc4276441f87da107a299c58d0a6514c62c685308a5f1634297431d878e0c72190c3c70641497e06a925ea4c70f1493142db84160b6a16ac20b05a90b6610582d884bf082412f442187da108220ec3ed083910661f6841888370fb420d452b8b1a14aa296c58d0a590f661e183d887b70f0c1ed43d787860f5a932c64f24c915be2c5856e8ad7162c2b545698b1615a22b6c58b0ad916ae2c485aa8b5316242d445af8b1216ba9abc3ed26ad4d4e19c9352a647082499152fb83fa4bea947c58d251d06e610581b8a53f0f1c94f53618bda1a8a9afc5cd0d4521d644e8874900b2334402535d82f606ba9adc20107b94d663b3829d03d14d5e036860708414d5606c80d500590fee1f183faa6a70f1c35b813306414d462c0877d0b39495e0c19256a69f05c40cf534d83e2227c0cf87d190421f429a5c6ff06d116862c085a0a693193432585dca68f0f1c099831ca68b05dc01653438d924d0644b88cb919a232a99fc74d0eaa1c9a99ec179017206ba99dc781259218042ee533987de18b42ee436b878a0daa99bc1cd03ae058299ac1d503c60582999d32d266307ec0eb81b28c0b1d3c39646018c0a18043b3532f84860da2996c1fb02c14cae1598bcea5931e0496447ad91221eb2994c13306454c9e1f685fb08390db61e2836ca64b0f1437f836c836b05ec0da53238c5a029c12e53218ed61a4438e42a587920a9298fc3c303fa0f5a98ed313262d4c6e15093198cb219542ee45438a1e150a98bc08d04810f7e3c883de8917117c2458472a62b2f7462782af15414c4e3f987b0a62303ac0778ecea61f1db438e530d826a14ba985c3c50cf619fc1b7484d87ce188c4269304a61300f49805307839a075c0b15305812a0902981c67d0a094c062f183fc9057224441552ff839a075c0b447c791221f1a3e4c8150f911c2e2e585cd0e154bf63c8820507b94bee1d5878507b94be63b883d2a5ef16043bc84b90b3d0fe61f185e307f14bd63f987dc8dcf4b743bf87668db71b6c3738766a5e7025411f52f18bd217948f7416b82d6477c2f3922c82d717842f191e082cf059c0e7816aa5df043c276430f877e0c3a03cc03707f201e4976c7a710494bae01b83f8a5d30fb403380dd08410b3e016926b059e0c82973c58d24da4b96016817703d11fe647287f8a5c72254970c8dd0f994b7e09a8168a5bb1bec37c85dca5b70f0c1ef52d98dfa1cb296bc1730ac1127e2c780dd093d4b5638084e30ad54b4e40e889b913a226a968c04b01fe00b2967c13304020ccc0b452cd8dee05d41a952cb878a1c1c964c64b0ecd16b62c485ac83731a2408782d6836f06dc0e681b8a56b16fc95a863aa58f17d402d841080f7084403d92a18fbe1e9e46b87a6a537194433647a1a5361f943d0882b0bde456c1f180430bbe0ff294dc5ef22b6010c2f691932322177c2e485c304220984135929b25414b1602b807ca5871bfc3b352c18f021c9a95fc8af0fc14af638a863aa57700c407380b0a5731e5c41152b78b7e4ad645588d511414ace30f8636a5631c5c31c52af84020592956c1fb02c94aae06381a5035207a2954c35d03d14a9e3f488aaa54b209c457c8c7115d4a8e0d580c6a54309ec17590c704ba452c1ab9102a53f1b0409f8320a52f026494b4845908a2354411529d81ca3c8a94dc26b04fa431c04d8faea533211446a87dca52f025c94ac14d028207a2949c5e700820ff2948c6870e120b62947c6c1027e14ba946c1f1039616743e988e511251f1645b87c4a517211446a87b0a5131b5436e8766a50f1314942c64f0cd94a0e0e881cf054a1d7419152818ca20a9293fc6d124fb200447288c89db71bf42b546e584e609c476d46d98136031a2d8c5890b6118f636c86e50ecd18e631e85b50c7149ee30f863a81ff040407f81e8893f196c24f42a387920a8a398c58f0cb6128a397c72f0e961cc292dc20b24b549e62c7849e8fe349a40f447a38f461fc241bc891106d49de460882f91aa21123cbc797105d1fce46a87f2a4eb000c86ac621047d21a609a81e89063188430f90d48f3b1e7443447998f3220c2939c849118e219a426c4490fef21343fb5271908a235445547eb91ae1faa14fc3c9053d21363d0884c8feb1fac46b87f48fd323543f4526f91321f0645e87c0a4db04e409e802ca4d704ec09b802ca4d304c4097802c87bb0f0c1ee52678dfa05f42b552658b161314227849ea4c70e740fe83dca4c3040c16b525f8ea61d3c12282a2a4bb09cc13882631f25496e081867f05ad49660e781d70369494e10385cd059a08b2927d253249e0bdc16e9112a4af1d4c3a5824906d9494e1779252a4ab1d4c3a5817b06d549364c589d3120e0acc4bb498ba49a262c157891ea49f493c929c2fd05c64422928c2b105762972927d0fb05d64542926c2b1057623ea925c7530ea24926032806903d1491e15882bb14d949163a8874b030e15aa921c3350266059a1fbc3e307ed490601a803f00763b2a91fc1f707a5) (ReplayFast.packedGroup 6 0x512426e87550ad551561f883ef0ad1514e0629451824206daa27c0dd054951361598b4ea593075c098812f270e0494964544b8d5e0c3aa24c4dd0ad214bc22b926ca88f115c0c2856ca6034c040b48167024649a2980c083010a49a4980802ca87b113ca1e5445a79e2152a21c7d510b5510609686af25ad50fe2a48530a87b1d2c3a7943b8ada50e60ec9278a86f0cc496d94358e9a1d3ca125433a7460682a18c7cf102150be3c885aea85b012c06347cd8aee1f32a15c245054550a60ec856ca84f0cd49eec21f05420a7c3ae93dca84b087c15293dd83be0c8a922c18727ba4912a11c4dd251d4f96303806d083d4db61cd93e48f7703749b6416f8f7620b208ac11502dd4ff61e293fca843011c02f802ca83f4c6c2ce4513908605cc37981cb0a26157aa0ec13302c94e9e12d82570c5a4e9aa06c2492819506e4388896a8330684a0bc7cf103950563c7935aa8271d5c9d4541190de503e44985a0a81b0b2c01653df82e24f7aa05c17702f200b2a04c22f05494f7e1c293dea80f05ec99254058e9a1d5439654038c761eec45a54018f061bfc39653ff8d721d9a9fec70306d64fee3418766a7f307f49fbc78f07b94fd640e889b0b414fce315825ea7e31c1c1b653ef89ba15ac3aa852ea7db090c9d481d926494fae2bb93e98ede167a9f3c78526b54f969ad93e384861d2c3a7836d03b24ea29f0c75706d94f7e37a8354a7bb06e41b548698b1a21a29cbc78d272d4f6e45b8818a7b310fc9ebc84111314f5608f811900594f4e3c09286a4cb499422780db01ae15a4272802ca7a3216445353cf90e2147a9e6c54b25bd4f2e0be9386a793137498653c7a6aa0a8a092c0c1024a06c29e2c29f054a195412e53918dfa4e429e1c7e710594f060ef8160a537132494d53bf840616b29dec2470c5d4eee9358322a773034c24253b78f1e4e929dac7090add4e9610093a482df05bc0cf53b38a6e4ec620286af025a147a9d7c13306414dd63209374a75b1e4410293a4a7571c0c0bf82d106dd4ea612182a2a74f061c2b653a586764b6a9d1c7d111c14e860ba86f706a94e7e165831ca73b097c142539b83a2077c0b15399840616ba9cbc1ff0b5d4e562fd849aa72705f42b6539189ba159a9c7c64109054e360b985750ac31bcc2b0538ba57e18ea9bdc1f126f54e26062938783f604840d85385889e127a9c1c44f2703061c384856ca6ff1f0c40e537d8d421c9a9bdd2f726f34b8c0d05377a5a6167a9bac0cd09054dce320840509094dc6202843ca6df1944151536d8cb60a8a9b5c20326d315442d6536784724d660558284a6771e74414532f87360b62994c1df02d11c7e2ce871f263722dc44a43df87860f7a980c11b02c94be6451889280bf017402f81e8a5e7003c3eb52eb84024b6a96bc1cb114d4b2605d802c917b1bcc45e52bd8ede15dc2ce52ab8ca20a82951c813113d4a36087868905b14a0e103933aa47f0f249ac48ef80964aaa245c3ef09150b3e1e382ce91db160494648eb878e4ca2474c3c9263501e61f1807880f700d403d48e78bc24af2472c6fb2591213604a884c91bb0f2499748db87764be246bc3e3260123561f192ea919b188c97948c78f1e19b245ec58325ad22760e9928291230114951444d87ce11322cfc5810b3d102e1f2840a88230f942084311877e0c42224c3e708910c4e1df8312861b0efc186430b877e0c2a1a8c3bd06a10a561e0829491070eec91f43d387760f4a410c04107ed0fd61f183f487fb0f8c1fe44d787d2135a206c3e50819103e1f2840e88270f9420944d387d2134a26dc3e909b513561f484d48ac3160c2b044838b0e120a3eac8210fa9207e410881e902720844094809904220220e5c89d03951f3e44e87ce90b3227442c4843913a220a3e1c89d0f85205644e88428fcf20543f347bb902a1eea3d7c8150f5d003e448800e911b22444464861912221823dcc8910f7121ae448886a917722f445d4857917a215a420c8bd108121c64668870907f233441f48b791ba236a406c8dd1019228e47288a28f3f23943cf488191ca2202437c8e510dd2146472885090172394405480191ca20020fcc8b703f1231645b88c4911722dc445487f916e21fa444c8c71111217e463885e9093231c42447ff918e1ffa3dac8c70f6921ee46b887a90bb235c42e47fd91ae1ff23edc8d50fb51e5646a879490c72354431474991d61d22471c8ef0e9122a64738748914f23b43a448a591d21d22451c8e30e9116fe45285be9143228c2df47db914216fa3ecc8a90b7d1f5e45385be83f31f6c0fc41cb8fae072a3eac7d903951f4e3ea81ca8f3f1f4c0e5400f8f3e003a3cdc79b001d1e563ca800e8f9b07c42c0859f112a23743e68171033e236c37a871d1126239440582ed06a54d9622f848908e50d3e1de834e86a70ef41a94355877a0d522afc5830abd146e2c2851a8a3b161428e451f8b0a147a240c5870901121e2c3848688ff161c23f44858b0e1212223c3e7088d112e1f3844a888b0f9c22244d987d213622cec5810b3916662c085988b3716042cd535183ee4d429a5c3c526953b6e2c58eda87bf08141ef46058eae1812986c58d26194ce61049338a5ef07d497b53058c464c12977c68925dd4a4e1f19292a6c707fc2d6529184164a42966c3bd25994b1e1f292c6a5ab162c96a52818792)) (q (ReplayFast.packedGroup 6 0x1f9caaf80f49c43188431b40f581ea0f141e1821105f6098471083af0316045aaa9c3fd254a18da754c3c5078e0b542e995531aa6010c1318e3081eb03d47544d47aabe351a718ce310421557e1e283c71b295566aaa95591ac1557602a8076aab30bfc1619548aaab0f141e39466aaa70f141e49546aa6b09f410855258c42239aa84c08f0ab2112a9e1d2bf0c6d39a62b88aae9cbb15542654e3f81ca54241084da985560ad45e64d158f6220bc2244cf185660aec5e14ce999d208cc0f081d3046205846748231046634546d482f719e138c6a9287e49b73187caa94da99a2a17a46748231006a36a410882f71b7136a672e80351b5234542f487e510560ff43f088af0fca1ee401a85e919d254d47129559085638c471f8d2701ca55540584e5d9a2a0bdc72e4e3f88c639147158e3f0e2a49ea72ec0351b5234542f48ce9046237dc6dc93c311a9392e11981689b5333a427e81d3046608c40f081689a2b33a411881e103a608cc6d48d1519d208c4119955d1c953456674823104663974aae8d149cbb33a4a9a955f084e10cc72e84ff1cd1557e2f583c719d20f2402185fd045a014ca9f555d83c2074c27f8168aab7174c12f555984c2098ca998dbcaa431b8430b4ea981f20f141e3952105b619fc7545557884e4b12aaac08d011e36f4aa18e2a9b73098413195331b711f5e41b87d6aaa7197c31b5533878a0f1c1e482592a66095aaa8c5d30d4554fea9f83faaa9f0f141e383c92a9b0b5416985cd2a9700741165549878a0f1c7258d951bb1551e04d825eaa8b02340585543878a0f24aa0c62d014e097aa9fc82d0f5e01f2a9ec4d72a771e7441a5539a5420842435c86b0fc954de3ad81db09de15aaa9ac3c70792181e303806d045954ce2e59531803608b2a97c7dd0fca1f8441787b9115e112405884b10c6d54b60479522aa57018c20f5529812a188c2255527811e02d2a92c82b07f9548e3f287b9016954861e283c72a3f043c34482daaa3b22bc31d551b915e18d2a84cd1f016136be1e283c92a2936a627e81689b4307840e981609b2b19fc16a4d938e4e0ec26c8c08d0169363607280b09a9b1d6c3a9872c9a3f1ed43f04ce99a3e36a46c682dd1b220ba46a6815319d200d46ca87e52a12084268fcda91b1a0b8c6c982e91a9a0f141e18261075e06b468f4d959b5236341748d4d05ba36440a98ce9006a055c6d0882b1b5e36542f595169b5f36a46c682e91a9a0bac6d755198162001c03b551788660feaa8ac09b04ad104602b84109b5f14046d755138aa60594a88c5010dd9543e0aa8236aa1b17ec20f550b8cee03f426b4da9878a0f1c16a94670cfe353417f8dae9a3f36a413e8d1eaa1317946d455078aa61bb2a70c4c729c154161c588daaa070ef437a88a2aa030dfc1c58c2ea9ff0de409686af058a0ca418788db1002205aa7ed4fd29fe31fc2588a9ca9ff12e42568a96a9fb2a7c64084af192d53ee02183f527874f0c10854f38b9a1074a7954f98412081c15054f7a9ea12d42538aa4a9eb2acc2558ca4a9e713ac29954f183ee07d454453fb8d0e4feaa77cc0b180612d453854ed8d5a0b14195830ca9d7407417f9184a9d31a448c2542b805a4d54a1554e7840604d42d694e58e9a14c2a71c6ab0a761b22a70c78d0b61537e0eb856ea9bb04d40b1545f8ae21bcc3b781f127d60e5ca2f54718142025c236487383ea0334a3885a08e6f0334439886f10ae224c2428737297d536e10083d6a5db015401b807d25da0fdaa6cc1870e1215aaa6bc77f0d3a1bb2a30c76f28c153563c486eca9a71e249b154d184061e0c2d754cf82e2533637a8352a9970e8c992542f840a50baa64c3a30e59531e3b785710b3d53163c485aca9871df4a5f54c18e9e492c15254bf83ea12d42d054bd8d5e04b418854bb867a52c2a5cc577034152de402880ea96b203445454b3a6361c82a58c78b25b54b4604d820925a152be64a84b319a14de60f881730ae64de42ce543183e250c2a56c2711f6552360b883850dea52325ccc19703323df256acad5173215cc56e4ad58ae215dc56a54aba95652b429c8c930ae23282a56cb130aee3232a55c53d0a6e32f42b88cc8a95309cc1388fdea94f04fc29954a58d561b32084c10d021207a2a51c575089552861e2817b03d1527e0bd836c996f527c65b8c9d0962320a65bc4ab096e32daa4fcac7155a12a4550549d8e9619b2a4dc12102c50496092811d00595266a4c8cd5158e12bc65b5499a93212e42588cb2a9332b0c2568aaca92f196c06e84a0a89704b4a25549589723262a49d467249d52464068818a80f0e94a03548f98e2313c2538c5aa91b202c1aa548ba9162ab42538aa0a91712d42578c82a9130ca453d543182e21bdc2b9835528620682a43c45f08e1201e09686af0396201c187548581b208ac15254838236048c01652458e964912a40c045018d51fe26e852ea8e751cc0c082d2a89f196ca27547d853e51ee0ef8324a8e706e4a3982d4a8f318ac12e547785f20bb41875475a862067aa39c6870ad551c6241946f90ae2262a36c0c5036b0e840da411d82ee04740d8546b858a4b32a34c2c506a5516e096945aa8cf040c1695465827e14c2a31c1350a6151862ce945fa6361c72a2ec55126c5516e2c283bd0d5e0b14187880911c5516606680cb17c9515e9aa82a4a893) (q (ReplayFast.packedGroup 6 0x598ead585a0acc3087cabe565f8f7203eaacdc6ad0da102de44b86ad2b3502ce05b8003016559760319326acb712bc5c45659a6821682b2bcb752cab0aec52c56538e522d92b28c2af1699593e348832f22a159361ca8bd096cb59341c5837316c959365af837f16e91576047855cac97041c16b564980c61072b23c0eb14a9591619d8b70ac870cd49305641801602d2b1fc177022157ee01a95faa98b153ca62542ba9f250aa403c585100d52763ab949c8917189424542cf8bb20b3aadec5e12b7937b601e8decaadf00c4ab7473789561cdab1ec5eb29f521ce2578872a97307c4a5c52c9839e4b223e6c37f0f9957de0f895f6abcb15ccaf25535807654d2961c3c5258558ee01e83fcac73178c93d54c181b253029b9c4a926e558c62f583f4ac1709b4b1855ed8f1e4b6a09dc13b2c15529e36094a6aafb04ccabe4db5808636d2a73c54b29cd533e1c294cea7d707c49f553cd84064f32984c3e32611220e3be8882a9a7130caf652678a9e534a4dcc58b24cd251eb1c963b13720ddc4a3563b86f20e444985639935627641c2893492b325644af84a712a958de10582092c6b0ec4b19c3b902f60dbab18c08d21a958be22980d7093951963609464ac5b17dc2fc8766ac571ab418756298136025c15156278b3e5896a378484ac471374b10561dac3a323c54d84af18f953f655594fcac4305f42b55201a40a48042ac91f2ac3f07fc2d5561dac3a12d42558caaac3b2aec2538aa6a93707eca4d561b9eca10ac90256198eba1d5c3459348ac2f173c2e386169e973d2c218842b23993d2e7a584231e8158560eb81cf036153ce00e813929e52aae5559615095612dc658561595562aa42548ac0ac27189422f4aab896a12cc2538aaaac2317fc20e560f8eca1d742c6813d0a62583603381e8ac170894191560998ae12ac6255607983a12ac60a4481819a12bc2405605ac0a03bc0758ed6ac0b3d6c0728fd2ac070ae415d8b66ac03580417482ff226d580683382eb2019402e80582eb05d24142805d00b05fe449aaffd1d305d64452afed1d123a61c548e755fbaa7201daafcd3fb05b1529ea53813f09e214c2afbc5730b39577629c95dcabeb222443355f38b02161466155f1a0c60bfc91555ef8ca61772af6c44f287a16bc0e681d10ada1d5c93c55eb819a12c432084848f2308143c885aca5434a8403b55e981360972af3c74f0eae1c9aac0c78b2b0157960b995e0abc707c40cf55e183e20682aefc2b70576294aaeec7752949374e74395a11ba5576e2c4858b191e2c542bb8c94abb306b404d827f2859575e1998164abab19f427655698cfe55a2ae9c67f0d4557463ba9378ab9f1c3436286a2aaeb1564aba9508ab9b002408b4b278aea2c9aae5c00107f5532e12194caa60b20dc3f252f5a5ea4c12ae4c3a50e55571e0d6942cab8b1a741dc55c38136096aae0c7af107134ce2c984c09a433484ad08d32ab7f187c3ed4e239d923b1438d8e229d033a042ac8ea699a3334459d55bd8e2a1a4a3f6c28d0fd956ee02a807a99a333442b98cd69b9f09f41348dceab7330d41598bb489a31e5426887daab6f2c6c2b98c98a88732f429b8c928f37510c241455d87ce555407e879a8ab715742ad92d6ab1716342c5958aab6b369c9ab8e62aaab1564aaa55b38cfe56c608182d8aad719fcab5416f9b2205bc46b55af91962292ad6c05b0bea103aa57d4af199d1e6e3ce879aaa3b1884a8e88c2ab574d04368405980b21e52422c84511ad56a630f88670f3a2124414844b0006235aad3c61f0ab21112ac4c58d0b1e5622ad2c0f9022d54961369524ab47174c27655a18b16163cacfc0a70c5a117a28ac67f05b111f628b851508fa11ec96b559d8036031a068c0cf01a21e52acdc8cb0da156661ab83b0ab2f16342c592eeab2b16342c5858f0832106c2e5801b08bd564e1ab83ae964b16342c585710aee2c92a7bc54110f620923dac5890b1e1634a7b8a99191212bc63d47a98f6a1ea2a5ac6f7296a51aaac8c1bd0b414f6e0fb877d0de615c41c5950527b61c72ac7d53901015636146821aab17041427652ef87e24bbaac4c06308351c863b78720a6c71e0c9b155878c3e56162f19552ab0713249cb558184020cfc96d557fa6821b32961c781258555f619a8322aaf7016c10d5579901a0d4aabbc2eb05fe3b7aabac5bd09b154be047861f2a5d55ce3e287b6aae31bf42b3556f81ce02da07dc08f0161022e1f480fb01161e52ab6c15d029607a2ab5c35705b11126047861f08914c5e310826d262d1fae3f58210aad30c5416b4ded884a0fea6ebc6c1294d36d601d80351da51fb610d82bf0ffe1fb26b0d33b07f91fae3f587de9abb20ac6abc0431aa717ac1fe4d1b81ea346c6a982e305d235726a9cd5705f6375a691c163046a059268dc0f51aa6348c1748d1a9aa7358407a8d529b071ddc1e98ea90d99354eab28d531b060ba46f64d538bd6010c1fe882d0fce36d46a9826b2ac536d61748db504d655826b0c0f51bb20ba46b055679b7a0a34674556584fe36baaaac0fd2aa9558e2f58043042155862f580431c6155663f38210aaab19dc26c55498c4218ea754c81f11a5231646288b08f471e8c4164d478fd2086a07ac2c301ea17ac2f4954881eb5554aac80f51a8e5564aaa80f505fe346a07acea905fe010c1fe882d0f92) (ReplayFast.packedGroup 6 0x17b4af396570c2659cc2f796690cb6024411b8efb279e3b4e76993091e8e1c547a14ed391ae3b4ab35c8d71dfd4f3e19382bb2ce61dccb34865b2d7a0a2c039821704361ab42fa95eb2cd64d1642a91fd91961b2a77dc2bb2cd63e240728efa81230aecb5e9669043e08c4b7386ad279a47f45b588550a7604b420293ce801b1fcc2c388cd047e08f40068091077a1bd424188570e921a9c35487da917f17bc239447facd2196c93a863f0c2659cc3b98667117e21642ef85ef1b6a08443f2882b0f5a1f743f996032d7a170423f84cb268a5b24b43909d2aba0ff47a2509d87fa4272b64c63f019a120c2208470a68b1dcc33388bf10b25af4b34828b047223349a2848301920a7ab5ecb69057629329a2d669043e08c4b7393cd23fa2924b71832d1f6547f615d8b69268a2daa23fd1fd2cde11b42018a4d088211fa389d6a50e2556be25a87752d09546e3f8863aa68b1014af5527f8cb60a64110961121c149d6b748b770962292a8fecf5f23be47f487cc42729f5439e01a80431dfd4376a8d87e09e0f188431b87f1915622d43f987e724ea0842389c74f0e2636a432d95af0b8e1c4c7838da904de09cc131808324fe196c3a787f1273253f2783cda90cb64ba4131827321f208dc2f7829904423c1c86e961121cd43e66d4865b25d2098c13985c30e9e4d14265820321f25af29a2c65b04c609cc13785c30e9e4d14a7e82030b6243e62f6815721f25b223f8c0450eca1d8c8dd90ef01360a6c44887f0ad0f0a64b6d53458b823d7c8dd90ef053217bcb4387eba3be109c8fe4713815618fc3ae871300e21fac5b88a5516fe0abc0f98b4d0cb62e2406684ab01e61ef43e08851113212142018405172204d429885350a96530c5cd47eb8e261d3c3ae96692c06196c11a80832c225984ad787eaa4ff011404c934529011faeb34865b2dd20a2c02280710156177c3a796e7046617bc30996730ee649fcb66832d22ae55ec02187eaad9b1ab45248b69019a5a145b785b10a6a152c5b5812d2d355a160fa853d0b4249be93780f2aaf742248b294bd8bea55ea93fc1d103f65a12389c71316e229545bf82af03e62d3432d8b8909565b3411b86130426087c5d08b5b0eee1ab4196966517364f345c8853b24fe52f2b66d64b14a959fe42c8484ac970c9c5b887570e9e0cd41a08b5b17421ab42f6967f06e20e2c3948ba28e271d3cb34865b0e2656be26582030aa25af2389d6032cd2196cb7485c52b5e08dc2f68613043e59ccb7383bf0d5a2d74b258712ab5f580cb34865b2dd2170c19383412ce608c42f685ef2dd60cd4b7383bf0d5a1c4cb6696010372142a389c7730eae1d3c31f87292cae1a448de8e99245a1b2c38995aeadd71dcc19396690cb65ba43b2876303d6073c0e8829f2bd2026c47796eb2dce1ab4b3282032bbf577c5b756eb8eae1d3c3ae832506ae1ca4b2b869120ce0bec8de56e9896e12a452650e1a1ae43842138f00adcf2d4c15d8a44ac1f042cb0756e583de0e4446d543f826a50fab71c03b1a3e5512b70c03b0166347e68f8210adbf5b747b38f4f084a3d12b6ed6dd23a210b48f356dd884e10cc90356dbad423c1c86e90e7884e439aabbd5771de60ba478a56d9ab022b6ab6bd29908955b5639d86caada700fc10856d1880614c29a0c69127d64d0436556cf84de09cc1388fbcad9b1d943b181ad285a050c06a809903d143e6b6682ff05d243e4b569140ad9b41e480082eb2bd20d5c80841a38aee4fac97181a2ad97232436556c984de09cc8e4d1c905fe40d23e6c76f0f995b1e20e80d9053d5b161958a70ad870adc15c8a92ad832fe41558ac69b5336a415b82b9055a297ab5fc24f07614ba697482b705722a1ab54c0992d515af62d684ca8933126423456bbabd20e7436c56b982f2060c1db56b3ad660adc1568bc2ad6f1dd4b3256b589c200b2b59cbdb05523132b58c18706dd5a1e32d968725515a2606a968898b331642578c6ead5f0f4c75486d0ad4b1d3c9d25687a64e0044b43557f8d2255fc2d0569783b25a5c14f452780d6149c20f560f86b20b62974ca9f056a31326d4cda915220aa453552a9ac1e4aa432d87650ec61084974801b2d49583e32d960ea553196c3b287630a4e584400d80d925515a463b586910d995676008959cacff1ddc0f983d31036232cb3f86ca96bb5a445ae832916e55ab61ab95e8ad57216446856a9834e031ab53c7650ec6196c993801b01b25a9603592a9a78a4aa414f560fac22106400d80d92c1e4f141ae829e8feb1fd410d48378fde20dc96356a383ee4fd2b50c48f00da1072b01d60314955a7e355853b2d355a762a59462ad3710149b8851f10de20eab4cc06d264d4f5e9eb85a0ad2f0d7405193c4ad2b0d7412e567f8eae1d3cb3f5693aafa5a46195832f16a55a3e08381e8ad1b07dcb32568b83e25992b44c09b053d5a1e0e881ab2d0b1b6414f5683880a147ab40c39f05b159fe3488727174559f60fb853d27e959ee1979679a74a2dc2969d35125a6220a9fac77d27ea220ab3bcb6705622d12b3acf2701ca3ecab39cb732ce30aec52b564b8eae1d3cb34821f0e4e0a643ab87630e9e1d741d883b902f606acb25923eacdf3f5c0728f5eacdb008c063566b8eae1d3c5b986910e4e595ab25d64b06dd59a6b3482b305622922b34cb432ccf0aec52156658a7a)))) (q (q (ReplayFast.packedGroup 6 0xc7c9ee8419149e0b0c33f82cd047210149b991ff148e45940e282f3069d5b9e14596a511725bdc0fb883b112e232c3bc875d2ce65c34b3096e6adef5a9432d96bd0ef2580c3ae8a49297e224c42895eb2dee5c62b8ec7b101695c6e10f83370c695c6600686590ca2185ab01d6a52c055c5e2ee813507e20fb42995715ae060aec4a889530bb904f6297852b027a1072b89c3f107da14aab88c3732d455c3e10583f10d121772a1bca4d148a4ecc527489d866250dc10f889c92cf259c4b485dc92c3257c4b085dcae1b0cb4acd451d8d5e04b43ab875d10e2201428e4b93971e2e7429b8b92971f14f429d8b8eae171794108570989565c1e0668f86ae0b49b4298451d8a3a512c26682c30d151b4e26f930c8d9f1b4c39a86ceae0723dc47a85dc801b18440065701ae020aa4b76570197860aac54356ff94ae0abc5a756fd968a0abc525558fab1e294ab7dd64b05562f2ab7cc53b1f0d5bde201840516d604d42a68530adeb2f142538bc2ade705f40d856d1826a5b42b78c0df03d15a8634887752d415bbe0f88a30addb2f0c15a8a60add717b4af356db8d5a566c1629665119206f4400962aad9b1524a3f56c98d5a5a9e3ba968aad435a3c2cc5693949a129c525568f912e225446588b70d9a5a1e39d9320a5c74b8c2cd567b813e096ab3cd0ab051a43aa877c27321dd59de0698f87825a3e1ab3ac6f302e61c749d1819ea1df098c877566f8dea0d427c3c4050d5e3e1a87ac26304e643d2b35c38b0de159a63569664acaf096492e56518aee15c451896231519592e54795fd855229a2ac7cb6f055e2d2aabdc583288955763ba85a08617200418554b58046007406f430b90160c2ca0fc28d06a10c9609f832483470e5c0d14721a83e1c82a59c7750d2215dc9f58397296551161df94b4a69b4d342cf537789724dda9e7d65b14a94dde2568a4ca5c74b8caf052f380c61272954c2ad057229b2953c2ad0572296a93ad275057249fe1598b4aa4eb29a41568a52a18320dca5e444388864bca84ec1cd0ad53e1ea2284849df705fcb47836a9da715dc1c892d29b5b1a448de4d479b5259a245cc8b916962df432d84a9170d22e625984ad2cee196c5bb485b870e5a8a42bc77d26ee220a41dc7790b411fae1c496a28fb3072424247bd9b5259a43a4ca552ca22dc2006c5c900191c5eb4b81e88e2714f4378c4a72d451a3e02183fc8c631fac7af461d821607a2204c71b0e2e465a203c0352b1d08662fa841281230154afd400d8e261d3c006865b01224e946d440918cb602443a78a55169a0abcb3c400d8e2602442e185c10cba0034139925d04e25b3c14c85ed1fce086411a8406843317042f78fc504323f5c26585c30cba1b942048433084e52a47e485a5255110263a793a525d10866a7e82190dca08d4b2483df1f92108c9744219886203bc54f400d8b86170432e828b0e2602442ef863f0eba29545bf8b890b0e033425585ed0bde184c5d0800d0996579c5d1876b043201c411a82332c920f7c5b883bb03e6102431895350fc222bc31b861f0c3a120c42b87490d5a1aac5ad8b910c6b04fc191463180e2033477d80f30f7a214424184850c3e52f4953863688131d3c31f8409007608443ee87e50fd220ac84e94bd1da61214428883a881359ec7d942198c262e843b585ef0bda2dfc25580cd0b0e0a2c2ef863f1b6a08443ee87e50fc21fa441587ff115e0af41dd81f3081208dc19386310c6e16e430f861d0906216c42b881f0e92236c35688d70e2e086484f463183e636d410887e510561f743f484ab019a4274a5e848510b611fe40f950488130a2c2ef85ef1b6a08443f087ff057a184c5d08b7f0b8208c414c96a1043e2d6c1969675279a3c1c5c884052181003638980910c262e842f785ed14aa2dfc5c484ab0b86170432e828b0bbe1d3c3ae800d046a08ccb24840908fe54d43ee87e10fd21ffcabd82bd065a59845ad447facf63eaa204d22d05ee460a006c713012229545bf84ab0516177c31f966f1b6a08443ee87e10ffe22bc15e8777001a49fc2048236801b1884006863488135a94b2540918e9e4e94048421b8966294a048c091043609c413985ed046a3f9c203c2f71f65086eb34865b2d7a161c14580910bbe170431f96032c9222e433185ed0bde08d430982332ce6086ca9a87dd0fca1f9c3f4882b0812101c23f86312bce595a318c3e50c621f6434786f10d4e427c6d688a5084a232c3644409abce595c98495fc843759a432d96032d7a0a2c3ae8d470812101c77d821b0fd21f74108969300863e9277dcf8905ee3e126a3c75d2d263e9a45cc5c1012259a432d964924ea580c03885df0c7e1d742f685ef046a184c11996730ee6199c45c883f1da6351c3f487dd04225a4c01d8fb29a8f59a432d96032d7a0a2c6a3803b04221f94415847f21393b4e8b6920f0d8e10f26a3cf8708fe3f2245fcd470fb911fe204840704350246048827324ba09c46d496cf0dca0a6432d85ef1f8a4ba42188433084e3f5ca548fc909961694b53409188fe177c2f78db504221f9441587ad0fba1fa430996730ee617b4b34865b24ea580cb5e828b0b8218fc45f84cb2bce595c318800d01223bec9e7955d1da54f3e52496570d220e2c7c490972dc2062c1dc4efb949259a410f823105325a84b73966b065a01dc02b90c08123) (q (ReplayFast.packedGroup 6 0x36b97874f274a1d24006875d0c9e1944326864b0de25d9cb80974b083221bcabe833502665c6c19087fb056a0aa447d8a6314ca177420282cd0cfe0e1c197916f228a5cdc1d847fb801a192c326875d02660c84b8782c32e3619443a497010c9e1d5c3a7863f0ff623ec52f8bc5178e177425580cd0d5614ec20282cd0cfe12145da885510a60dec438880d2d064b340e18bc906a61bd45e889b9075e1caa3fdc75d02660c84b8d8749001a1fecbac486fae9619443a793a52e02192c326864f0c7e4a0c1dd82b505525dc43bb8a5b11f6298c47c8a650d5a17742c3853b025a577c28e887710de229440488c9061e5294161868d2c325cdc53786f309c6299a941c6512e02193c31f928314be2e9c5e28bc709560334b7c52838ca25c04101864f0e9e18fc1558a8914e22a2c069853b1f0e12942d74dad894a5342378c6510c9e1d3c9d28749001a1d746d697672c9655f419a87fb2ee65bb4941853d056a298c1c3832f0de14a0e3288a5f0c9e2f1425780cd0eea192c3268749001a18fc09f96ed178e14f4a5f84052c491fee325864d0eba4ebcb8782c30426193c3b287570ec618fc15582a91512241c0699283059a29fc1bd823b052a1fec40692cd069e2a340b889b91461592e3a793a50e920034b2586512e0d592e328874f274a1d2400682ab0552592c538964f8c9e2a2431f8a870a7a5d5cbad8a8aac9b5d6c5f54dad8ca21d3c9d287492ece19a4bbd864b0c9a1944327874f274a1d24006875d2ef24ebcb8d975911f6177433f82cd076236b415a8a6f071e593a6d6cbd12c9a5bd46d657598c9619343288749001a0aac1548a95120e17741ca86910cfe0b34bac83b114fe08ec86957798ca21d3c9d28749001a5de4b83d7072ee25df61958ba6aef31944327874f274a1d2415582a92c962a545448a71072a0cacbbc577b866a0c9c3a793a50e920034bbd97078ca25dcc327863f2dda5d6c29e9707056a216c2538a62aef70cd419386510c9e1d3c9d2874905560aa4b258a95151229c41ca9779950e1d5c31f853d094e5d5cb50965115155c1e52f8bc5174e5bd4b83577797c22eb45ec8f8717cd5bd6b7a8bcaaeeb09cc8685707ae0e2f1a47dc977056a23eabb9ca69056a5beabb8c2b5065a296abb7c539025a23b2bb6c53d2e41282e282850d0cfa1a8a4fdc3f107d6140a4f6ca0b13f627b4bab89a4a6174c2c1b7970f0a0d00a6015802927564d22985d30b0d455dae0ec836e92e725cc4b89348aed31a343675767aece29b415a8bceaecf0aac1548a92a96f52dc1a7573b8de615d40b9973aaecb4be42d0568f8d221dd4b475763830e4b52476c57302e623b2bacc62704b15d4e00d80d927895d1663782b51581594e13982711f0152b60f8817110764a8c1a7547d84e652b2a37c27304c640026a3cea9110525364a689d3056a247a4a6c2b70572241a45cc209040e082ca3e4749929a18543a4413f8eba04ec94f813f2c225c3c2994749929a351c45c95810e914f3e42c881c971f129c202946f0b41253645c894d2dfe5d4c4a6c74f26d65cbc326864f001a5d6c3ae864b171e5d1445c87570e9e18fcac796fd2eb21dd4bb093cf066a55f409d93af2ec6253419792530cfe5a8c1b89652aec72d0c5b48a49080a5d04a37d46f27715d1e1979664a79f22e4bac864f0c7e4f3cba35761896a5a4abafc4050cfe5d7617b91feaeb71934327875d0da604d42a497130a624d24ba1c01f08394f3e4a693cf2e855d665b58a4f055e2d1ababc0d3094e3e1a5c7d7570a7a2e3c3698960aeaf2df44ab89550a7217743698b78aeab14f45bf57539a8e4edc5d05751ac0255dc215900aae9f13242d8574d880a12ac8b2574b84061d3c2a585acae8f2da452484ab2e8d5d260f7838907a55d1e5a18b6916d659dc5a956fdadfa2d9aba2d3b72e5d5d0e59f82af14895cf6b9e881aae8307d425785a0ae7f1a34394573d91961b3ab81c5cd0ba619724a6c64d0c9622e40069703129a0abc4a5494d8c9a192c45c800d2e064d24157894cae77067c9d1d3a326415ce634c95e6ae6f1a34af356ffadfe2dcab9ac38916cd5cce26f852eae431dacb905731845a08dab97c00d2ce55cb6b95859cae535ca444b572b912e5184b94c8cb2e4f1cec364572583ae3b6ab91c2c5112e224c402880b29da0a341a7572183e25c52b8fc4e3089e159ab8dc20704160c7ab8cc6272b855c561cb85770d225a3eb47859ca8eb533c1c2817128e959ce2fb86169a8f197c45c874f274a351aaf7c6572bdd4f3e0fb96729173196c32888b9001a258c4b293190e9e1d749d2966116e22d6c3698b912dee2e849e7936b17354f3e52a81f3279e59cab7bc74f0eba1a5c1a09506ace71df41968539281f168428e88968da715243694735819a101439b84850a3e214439a940ea9ab12ac7c348b9ae3222e42a796730caa1964006875d2e2a1a5c1a094d4adcf1a5439356bd872e2b42b39c2052975580e2719620a5cb49a497255df825a5a0a28ec8cb0a3a1a34a5248b9ad4a22e4aef5437844201ba3f5c3290fd522e6b0196a50caa1964006874f0eba5c5445c85350a7a59cc1a086970dd922e600686590caa5a94b8a865b0ca2580c265828b11721d3c3ae96f7057607dc41d8897112621c440588512dce5af4a1b83410a9a4c3433e86ecad7b5af410f83372e36) (ReplayFast.packedGroup 6 0x54e2630d64d05660abc630402980520cec9004c21a48e0aec61056798ae62f225f1c2bb11062f8c40e80cd095e59fab26cbc705762fa2a9cd7cd15812ad654582b11569480687c86112402505ca9c964d18960abc5ec564daa7214ecafd82af2eb6317aafdd75b17cd54e6a9c82af2eb65e22a9cd75b2f1d505ea0b8a9d0a765d6c55954178a7214f4bad8a98a40343e4900932b26174c2c62782af17b94cae5fa82af18e14c2e29b964d055e5d6c63152018eba2a844908ac3124614dc9a486d3156d43e677d90f92402491c29e8bdaa48f31bc1578bf2a4030aec1598bcb0a7a2f0a87cd0f9158214f454f50f9af9a14f45438f4b8562298277dcefb1e9631d41578bf89e97491c9954efbaf962b1a734d53900f930861598bca96731dd453a81f50b42225c46586d12b361aac61082bb180d29d63ba89ed11a2226c2d08a1d83ee5bba4f6c6d12b3624fe3558a7480530cec01448fb894e2aba014cb390c225d6c00682610bee08d459c86110cd2193c11883270eae1d3c31f84191df60fac19a80292e721c9c39693490d1a0dc447d86cf11a6207c4f689cd2f3224fa4f6c63f2ef25e1a47dca1d13da2632014c00d08ca193c2fb841901561d5c31f80290412082c14183b306de05b49838187022613dc7a588fb139a24fc3bb941691f743e4bc34029801a030c23283eb0c9e17dc20c80bd0c9619a43ab863f269249a4734837104fe0ecc0149763005a01bc06481d9261613dc7a588fb2bf65874900967901e25824be49606acf32aa454e8405156557eeb3c97769e975894b7c961d291648046598c99080a330a734c00d04c218fc141825f2ec63d2c47d8e692bf6586cb97d609151d57ee8e18f352b7603bc2f295faac37586c1578af0ac370e2451d4e69a44a46dc911871b2ee523ee31f90f911f65874734977aa1f31dd42c083bb2ee207dcb0e8e692f8e1ab4b8688c911461bcc59196ae9cd3586c25a84a71cd13d2eb1296f92eb2522c8d791a908ee32ca77dc3272f4e43e419a8aa1150e29cc54e8a330d5a07dc59dc3892d5d2ce62fb800d0eba1974b0b86170b9202f40618b3924da5c1429784172d692ce619a82350cba5e84bd185f70c2e1724b0b82310eae1d3c9be8327001a2ce459d848f092a11a266dc4b3096e5e94bc18a8e96770c9c66d8c210ff62cecb57978103ee3d2cb974cdb818602f493482610eca1d8c66d84931df601bc1d9802d02fe5f3c0f45781864e5a8cbc1978099b75e9c66d4efb818602f4934849300de00b477d97cf829e143259ccb39248e4cac54957cd94d20ac454757cba48e2a4abe4c6ad2d5d5ee694695b30a09336eb9b866519b55c4e3ae971306425ee49a457af97b20abc54e50f9af5e03bc87c5737a3b65cdc9124cdb9ece03bc66d4bdb97b60abc62657c795ea300c7698c1aaf8b1dac63957c386fa30ba30ec7650ec6041c30e57c18eae1d3c1d6872caf7f092405457bd8ef60f4a9ebc0a32f5110f69eb843caf771ddc1e94efb8eca1d5c3b182831df65ea2bdcc02b05b15ede27d8726af3b5034bce97a8af5719fc16b4b3b96765eaabdad74b186a0df45854b39967231d2bd9c7750eee31bab57c7772d5d336e8f385eb19b55ec602b807aaf5f3d9c7a097378bca53ea429c06910a556ee02b8055214542c6270852e99b73d9cadd90b098431aac3568c2096735cdc59c8ed319b55b76b6e8f66a1e743cc14690aeaf5b47a41759118af5731dc1cb8b0aaf53189c12f57a79e963d6c8ed842723f15e96bc08b08af4717b4b3957a18bde59cabcfc01327395e7601182d8af3717fc20c4b3996722c32bccc7772e915e5e587857318d943e691291f91eb6476c2f290f8ae2704ec1675705ae265c12bcac9d70d22276a57fc37307120e2c57f578d84120a12bc5d78d2f165e5429c89e0af1b5e3450f57958a7a5e2abc9c23100dd1fee3fd8c6e98330cbc60c572fae5e325abc8c7770ef63272bc7c53d0a722f52594c53716515e36506853713dd5e2e502853b13cd5e2629e8539188d5e1e4e289bd13262704bab8974af0b271c4ca89bf138625dc29d9756af071ddc19397491036232cb8686d10d56307a59ccaef05622ce2bc0d781166519763b287570ec61d3cb1696730b861972bc0c2b115d55dfe3568c1eaef72c04628972118955de6441881b2bce232cbb45773998a326c6158bf72cee32d2bb8c1f72d46168444f881f2a0a2c8e0fb838915e22c8c58e8b8f16555be6bac96a31852330c5fa8cb32cee3262a0bc1ef07125d24a0b819a91f718fcb7c88fb15c22c0c5799757160123ee47d972118215d661c4838b167950660f7838928325d22b12d62518e15c1e5e58c5f18ae034cb83574b87120dcc57e4b3b96760ac45784f87989e318c62d8f87181d2bc61c4838b15e12cee1c4838b1675214e3b287570ec61d3c429573799aa31c41588bf4ae5f0ac45ec57079896315c7c38c0aadf33194b908b04adeb122c23856ed8d565642b25c1f7171d5646202848510aa214443888932b225a0ab12cbcf189e318c62d9757181d577e601851f1809534604c809703d11c5e3b2876305320a6c38b540f8022004c06f528382160d6416947d980ce107228fc6ab080a1f6428f4a638c4e096a4dcc2c5289523ee3ba81f1281d21be05181e890a7180411641a383e2068a3fdcc772e422c2a378c2eb2275))) (q (ReplayFast.packedGroup 6 0x1a9c3548be10e6a5be46258bc3188a311c9a485810eea07d41e080cb0d56494cba09547185e225c44988950506540c46587f911464b841b88c510d920a541a683ad05f2066c58047358c9e19a4a478c572c12317c4e78734a91f193c334863f0eea12d4a5f88971126232c42882f729c6314c4e38bc7019a4ee49a49685084e19fc8f0922709fa0bd48334be18c9e5ddc6318c4f18b6523c39ad75f26911aa60f982af07a20cbca2c932b17d62f945ee948b080a1cd4ac8851923ed1a9e327800d04c218fc5f094c30d4e312c6228c470eea1aacad597408d4f1a9c62b960929d2317a353c775096a491c8c18f1f22ca1a9c35486ab00ea0f942f28c53042221ccadf87dca987318c6278c5b291e53a25f0c64f03e60abcb258be12df22f645e99349095e494c9fa8373176d2f8632794c317c25d34afd54c383e6530c25a889727ea232c17e86ceac974cac5f58be517ba522ca74c40522c90b3e014875d0cba04ec53a864f027e1844006863f2afa4ebc9008ab929d20cbc1674ab995262a1c52f8a89151e2a2c06984a70eea5bb2167c64f0eba5c6c31f94e9157207dc167890b15324d2435592532d5e0dcc5404ab995661aac59d80c514750b3e327875d2e362ae425380bd0186243c1679348957307dc9fa87fb06e20e2c3558605157153a65508a6d155a2b0c55b877d2c9529d600685f70c2e1714bd1924d00521d7432e813b2e3629d49d7548985ee2ce68f091ff084e3d8253ac7570e9e031405e80c3005a5e7439382cb0e270ecc141465d8e9e1c4c29a9201040616c4334865d2cfd1c4e3a78713040653a43898a75005217dc77d86172d8a2ce2389ca75005217dc31f94890c22193c38996c9065e0cac6018c0518162e9c3ba81f5171e5d6c6035757855e2b961948bb08e27193cb64871329de193c31f975b13d91c4e00681f3055e1c4c5728389018a5e92389c1f3055e1c4cbcc838b2d465dec5d656c98c9e18fcbad9762a9133beca4496c5865e0cacb34d6c9181952265ed8efb18425dc492386ab0a92318253ac74f14ea080ca4494e98cd216baa44ca7519b600a42fb8617167315443d04a7599b600a459c861114e9336e66d96c51525336e197948894eb193c0068a7519b629c452f964f151d336e00680c52a712ce677d8b39065e5b1259cc5f71df65a746108f4b2f4600343ab874f2ee22ce466d872906e20eb4bbc8a31152229c40f884b32cd1336e6108f4b1df6336c5488a95096653a266dcefb1592336c356978e9673308425280c50a922ce2a77d60929de03c4bab55398c9e54e41b88b228e2703c438994ef2eae5822389c2af018a1c4a53ac0c514e953566088bd118ba535463257c7ad561b22557c2af2df225bc5578986af4b2b7c5758aaf15c55e665d98bf717be2abe356832d248d29f65518ac514fa2abc25386ad065a1fea387c8a30e1e1b22bc7cefb2d3a3d2c87c8c2103ee3b4cb3284b3018a28f2bc3cb0b2f070acc570578198ee0acc5e8577b8d5a0cb4b5757738d1a1b2210cc05b043104fe2fb86110c96193c09f5771a1f21e8430b570794e2336e66d8a78ad930acc5d34029867600a2b46c4af19095a2e2558cb2ac4b1dbcb134029801a0314014524783ea5a2a4f6d70703ea1dd4bab8c03180a2e9c5c78c068ff71ddcb4640298ff600a4193833513da491c2a89624a4fb49f4b4856258c9e14d431f96252d9207b4bb88c0b180630145d38775171e1524603577183da193c29a863f2eae58242a49706aeaf1ab43ba968b2b363114468889b2e815b265808b0915e607d4356968b8eea12d4b3256258c9e14d431f85492c49491e2a881f3055e193c29a8327248e1c4c57283710c092b96b5797790d5a2eb2389d68b15c62bac5728af10e255a2e59d86ad175a3b4c5d95247855e4caca458aef0fd62ec24f6c64f0cd20c9c4f6924715262a1c5388a8914621ab4b458551151d5a2e3ba84a72d15491e1b8815d0c9e14d4193874f0b5e2c8e53a8b232ef229dc9238a3a93db0c9c4f6561b87160e2452055398c9e29d4a9c8a8714e22a245478a31094e5b22a9cc64f0eae1d3c3968b23aa722c8cb0d8a3314761c4c51a561b83de3b4cb5786ad14ed2c8e5578b23158954e6b0d977307162c8e5518a7d1482129c3f54a75952628fc53d8ac329161faa4f6c64f0a6a18fc2a885490c0a5dc4a9c89ed150e29c45458a892eae2a3a4f6c77713da234c40f8a752eb2220c0f78a3a94eb1ddcb0d977314ea2c8c2538ed314655dc65498ac329161df4bb8577793ae0abc4c75773946a0e4455754d581a65352bb1d4592ec60abc7c38c5b0956313abb1d45917622f745f294d517d55d663bb97bb1d5227b2b7cc97b055e26fab4ec7770ee62a42b26c91d056224129bec2af175d336e1588a5a8ff7003406280290aa217dc30b80290ff60cec77d8c2117b612d42a4969c8ff70cec2a48f4b18423bec29a83270eae1d3c532969d066a1aac66d937d2c9a1feab4ec535064e0cd459c4029801a0314014465d8cba43e2564ca6f05622b22678c4272411197677d865d2d3a2f6e6788bdaad3b1d3c3ae853b18c2080cb4e848f0b6159fe77d874f0eba19747a5853b040616c4247946314c900a6014874f277d593651e8b3b83de2ceaa9cca5f145e296c923c1ef0d5a2cea7a5ca871e962a7a55acc6114cb2ad45324c219842) (q (ReplayFast.packedGroup 6 0x5e64b25977b1755214e995834d2d0a57ccb43876f186e2f3c6318c0f077a1bd416286af114a22a4402880d283e0c4a401c74f274a04cc3548cdb025e0b4c4298029001a0a241d98803046e05040a4920120422abe1749102900700a40a196148d5304cc429811d0c9e0034014874f274a18fc5918803026604d4bc68285046e092404292690d5259fc557978490070034014828907420dc40998135023a193c3a793a50c7e336c90088029647051c0a58327026604d408e864f0e9e4e94014800d0c7e0a241b883a10cd24804b02880396462ae2302d7a100a1123e0eb81df015249a214ac8032c55047608e874f26d50a1e8fe881a823b1d3c9d28efb0052003408e8605050e5f0400680290e9e4e9477d811d0c0a0a1c926875d052a0cd49d7813b050a5e34313979f2e725e7214ac6050e9e4e9477d811d001a00a41438c21052a31e4adc978706fa1dd40b8973905aa0b1419581f5050a08e4247834f1f2e2044075889b21f21682247c2c51df60cac3568c210eea1d943ae82390c4e097c9eb834f013e203c402944b2c563184093886902b20574298840317c6123c87c9604852b1d3c9d2875d055e0aec197974b177a2bb444181711036205c402880b2e5a0b14a25962b28d6318409396cd17dd0a1e3a793a518421dd42c0863f0eba287414381fb052a56e41bf86f5102631e4099926f0509527e090932ca4df1d943b1862704be4f5c04f81e890270ef4356832b058a238c404881317c358ac532c1c306a50a5634887570eba0abc15d832f27b62fbc14a96c8850f287461083b314ca0a1cadc96c504725dda302c00d00525e343a793a5249a49bc5f083a30c0949be3ab87630eba07ec0bd83a1293e06bc1b58249023e04649ea92692f4a52825f0c11d001a00a43ae926f17c253569d7945b850a0d5c1444be18eba1d3c9d28efb1842287453281f518f20cac5f0526f8eba1d3c9d28efb1842047450e8a6503ea0c9c5f0d0f917c1299634882af05760cbc9ed8aed2e420a545f74a1da9d20aecbc0411d8e9e4e94610800d2f1e047456497c10e9e4e94a6a8efb001a00a43ab957928b628742b98a8d288e5ea41424a1d801a00a4bc6874f274a3beca6a957928b629941be8171143a1d7493793af02760a1494682c30e9e4e94a6a837d02e21dd4926978d0eae1d7411c86272a824f5c1a7979f0ade2044bce8a8d11361b4cafb8539156949be5488a5f1df61dd466d8c792e46167c332919494cb1d3c9d28a9114be5354abc837d02e228741de87750b024934193833518f21ab416297232e725bacaf78a89095a034c2d088070a6a299409a926ea8b71d3c9d2837d02e21dd43ae832f2e92206c40b88051016516cb96cc79066a4ebc161834f04720a12b28c68d0e4d516e35682c528d653b4187944b069e049c532828d0a9251fc533411d8e9e4e94a6a8c211df600a4b96837f0dea0474a2d88d9264215c49e58a8ca8b71d3c9d294d528b61bd41bf87750b021d5c31f875d1016540c35586ad14ca31e409a93af02760b0c94692cd06a614cc546816d2c2212542b7545b8dea0dfc3ba85810e9e4e943ab863f064e0cd463c86ad28b6540c53288d92ca24c8208ec1fb0e9e4e94a6a86910eea160431f875d065e07dca82881b102e232ca8195dd0d5a299463c86d3066a4ebc08e82d8af1f1d3c9d2924d001a00a4bc687650eae1d8c3ae978f15925cb40fd817b0742527c0d7836b0492047c08c926927aa07a4bd2c06501b655f4b8182d6ae5b3bec3488c210eea2874abc8577072e43e4b96578f8e9e5326006875729915de63568c78aaf355e451e577798425e1c2bb95b927be05c4408889b0f9e4fac07595e0a9ab53545415771895e12d4622531ba6364c82bb1c4af18895aae202853b2d565292754cea92d215d7e9888fab01ca3c7a140c20905012f961cb8a94955b2ab45f282af18b50d361a68acaae9b0b144549715901a533a366c63f0eba14bc299853508061b34b55d6ab27714d062bb839727d6225445b93210e761dbc9a040b78eea02dcba0568d896a5a32b88c05b04395c1e25a84af17a55be651f8acb29164faab76cc73055e2fda608cc11055e2ecab64c2af2c962fbcb118c60aaf304fc51854d5a4a229fa401d579100531e663c970698cb3144632853b29a95b161be837f161d5a1e15781f3069a2ec45df94ff17d55a161c5837f186d59fe48d8987055e273ab3cc7772f8959a660582af17594cae9958ac2acc70e5cb9d564b8d221dac0f9832f2a0a3aa4a5255fb8a960592adfd6872d2156ae17d9066a9d35e041578bfaa9870cac608548f8ae22c1a9e4d01505d243ea9bec1f70b412f8e5f184b926f92f8e2c0863f0eba5ed45f18c3528fe51146344be3855e2f8a9bec1f50c7e1d7415d82b32f0e2f14066962728fe59e2564cac9152949be31f875d146229fca3f837d288a2a3263cd66905764df25f0c7752f0e5c54bc04a758c3a00b23fcc2af2d460dcc5df473595265c4454246a9aeee248a353cb0d055e2bba32ed26f0b3d0d365fe82af18f100a63a793a500510b3e3ba86ab0a72598a14ac5350a724f24630413f856228ba014c13f0cba00a43ae957d0266080c119855102d1066e794842722c104fe014875d0cba04ecb8d85f70156003431f8a750c2219a4325864f027e1074167957d275e480410982332e1e) (ReplayFast.packedGroup 6 0x31da7c5cb0918e615d46334f879996335c2ba8b32806700cca8b4ded8bc637b2632c6b92e6531863b997b298bb19249dc4c378d7253ca618c5e52a69304638096028da71ae436946358d8218d22adc5830ab513461f484d088fb161c23e45138b06144a3cdc5870f35303ea2a9448980f515493247f98ff2301613d827d04d63e2a5ffc0a306c2042c0c44be380c658425e9c1d70ad52ee62bc8bb19112209a5d5c85d115a18e25d2c61f0c42430a583c2791f252bf61c68b7084d33ee413490ce95e308241414ab983e24b8a556c1350a65298e14c8a6294fb49a40b44a75841629d24f6c27d271525ce01f8ee490ef1884136808d280602c242ac5e325e1214e1358efc902b09cc1388fd6902349743a44803993a0cb460b47f99f7a09a4868438d871a2b641ba8afc8f3f1d742ff813d2f351cd60b985732bc51b36355977e861b1ab4186438d871a0ddc5b146a984d25b8a28dc6ab0a351a9e08785088c9b090c0bd83a106d9147612183a305050d3637981730aea157a1a5c815102106d6082868a82eb215408ec8cb29c500a63a7936b005102de1a688d280530474325800d00525e343a787570eba06d405b833502664ebc09d86a92f3e05d4b8980230a2a1c9a0bac5c72f1a1714bce8284816f1d3c9d280b7023a06d400680290c225e34b3f86cc816f05d435386a9036a0474327874f274a00a400687352ee20034014978d023a1aa435381750c2206d439a864d0c961d3c9d2875d016e0cac1a58287180d0d2e0068029023a1cd43a793a5174e193c602877503ea18fc29c8b8f180502de00680292f1a047435486a702ea18440da87350c9a192c3a793a50eba0a1cbc4877503ea193c31f85a1112e224c43888510ff20f0406580b72bbe301a05bc77503ea168444b88930b02193c05b812d06961e7a05bc0b718a50d2e402863f0d5a58ac451834b135a147461847f992ee2f1c5d3851d8a3a4d2239ac1f50c22193c157832f2e0e1934325978d0eba0a1c39a853913021b3239ac77527ea16841b9889717722e9428e897282eb1a9c35481b5023a193c3a793a5001a4caca458aad28b216040fa8735186e303c1de81751572318c09687d510ee4ecc627417582e205d45868c6b075a4b6239ac63f0eba0abcbab8bbf17621fe416283730a6a220c40d881d100a2164a2584852da22faa353c1b5023a0034014978d0e9e4e94353967f0c221b36b9c93488d4f1b3408e86a70e9e4e945388a5f0c22593a353c6cd0e9e4e9466d81b5023a003430886a68d9b1d3c9d28cdb0d520474327863f0eba4cac5568a6d15262a1453d948b01a61df40fb82c506e61cd41e9853510362074402885928961214b688ab68d531d3ca6481b48d4f5f0453e434d903e5d220dac00d00521d3c9d286a9036a2ffa143c6d32e2d06d6014800d0eba2f8c40186a9023a193c00680292f1a1d3c9d2834d036a59fcb3c96ed2cd20efc356832b0d4e0a1c5e596090c9e1d3c9d28c570d2259e431f875d0d9a214c29a853108064d149dc48538c9e315c2c396790c7e5a4446488a30de6319c2748852850f1a440f982872a091a9e0da8803023a193c3a793a50d4e58243a793a5036a1a9c5e5811d0c9e315c62f8803069a59a419596ed0d2259e431f96ab18951a9e3a793a5100606d41a696ed055e2f9cb25853b17b106d61a688030d520474327874f274a00a400686a713da5dc44f681f50eea193c3a793a50c7e1d745788691160e0cac5d38c05019606d457983970aee4facb138897112a100c46588b728c64c8429a9726960f1d3c9d281f50c7e1d745d580cd036a4d0457986ad17da14d4a3f8531160e100c2b896249757193c3a793a5180a1ab45f6853d18892bc64f6864f0e9e4e9460894c318ba02dc29e8c5093db193c157832f2e0e07d4327863f0eba27b41c595052cfa5a8c40e853510b214c42018bd3019a12124f6c1b515e259f45ef46a7869a200c08e864f001a00a43a793a50d4e27b4bb881f50e9e4e945d58c070d5a0cacbc48bed8eea55fa5d5c69103ea1dd4327874f274a18fc29c8b230b420cac44b889310e22144aef49ed90060d34197800d00520474353838b13d91a9e327874f274a18fc632864f2d1a0abc1978bed0a720a241b896a2869b200c08e864f0e9e4e94006863f0eba4caca45834d155a51640fa876f18c22eac1d086a70aee589c201943e98c3200c08e864f28b21d3c9d2834d2656522c31f8c610c224c2c7c34c61855e5d5c1c58beb2d4614dc5ee4803801a00a43a793a50d52200c5ffc289050a0ecc0fd926e8617205c4058a650615200e00680290eba200c5f1c33529a9200e4018ab9823a1844bad4a7da82e54e2429c6112691200e3a793a510060474327863f10a62a3c54585391571214e401800d14fa2eac1d08a3b03de214a5d5c0290512003253ec80303ee214e3a793a5023a193c66d920114fa0e2cbac4803823a193c00680290e9e4e943ae8803064e535466d480395260d341c5932b1106207444d96f9036b07ec0da46a9823a193c3a793a50c7e049c09a81330d52200c4298bab065e0caca61966917fe3014603876b0b0207d41de86f5095e14e4355976497571d3c9d2800d0052047409a81330d52200c31f812710a60a241b889ec96471dd429c96592bb927b6327874f274a18fc9008b2329de27b2591c2af03e6))))) (q (q (q (ReplayFast.packedGroup 6 0x3a741fe80630b92171c411882f104a39dc17f8d7b008e0414229802ca527160c2c0957f0086354c68284f319ca4a4c414888b2cfe34326a9c5830b0a354aabfd57f2c4d354e3388d5311ad589e17f9626acff1c542bc562782aa359aabfc5c10a9254aa6c4c5df0b82160c2c28e651a223ad4a9580430a423a9433883fd1aa74cec269487d8b0a16042a0960910bf218c43c4821904239346a9957f1b12161c2c285812c4e3aec763854110fa217cb3cc665097558de43f88349b63025c04e9278904b161c2c1861f08892086abf8d890082354c2c3858110423aec6d885df07f6209442e84bb0cca3b1a410cd532afe36242c2858129ee2082755c87f0a8136c6abf8d891aa658dc75580410b0e16041fb8823104a1e5c42e84bb0cbe16142c08db11cd617ec29086170a9e32226d8c5870b0a103496380571b6208cc68b5669811e111ab1bc04107ee4cecb044d53aafe3624b1b8e4d008210c421784231a2e3aec73585fb2a56148475596090f3a20a46a95637aafe3624b1b8d17086a3aecb13c5830b0259a427796271a9159a676385870b0611942778e851d56187c222964fa4e65822b1bd57f1b1208d417a8e0aac4f3b0c75581952c1257d42bd5625832a15eab04c5830b0a03e426a5603888e57ce4178886aaff3b1cabf8e850c3e57cc45586650bca09cc31b55f38b0e160c41784450c3e3b1aaeec105005955fe76386652afe393476384652bba3522aefc78d0b5157762c38581186203ac3f28861097d56e602b840caaff56e468b957f01de161c2c09631286e12f2adcd5b90bd6161c2c0963128b2209442e84bd057253eaaeac85f0fc151662c3858128b156e621781551d7555fe21884351c9a13f475d55798f0a0f62a9cc61f089554d62f582108103153404055178ef2167a42bc1f710ad54061e386b70ecd53ce10185aaa9df183c30485dca493492411654e985fe0bac80454d597061a445c054c98d7a14c2a61c42d201551e61af9478a8bb51741505491a7f60b52788cf111e1a10947855487899250ba342cc95080a32ba340c6850d021d9aa2ec0d504b95166b1894370975512699385fb0fb201b4940543790be209aa0fc67b0cf21d9aa0bc7012e3d502637f836e86a352441a84e058aa6535a701ce051c0607a2359c6b30d6217729fac33911d54a2e07d928b08914dce35b9660a68b1de49a253638efe1c9a9a2c1f5097216827a5d10305d6464a040c6b50a6101fe040800100fd293600e841c823f07fc9b9811f026a152ca7393f50b56076c0bc84c3149a3d2ca4d52e78b9a171430b4f4b87da018c04292e6929b180c3b34717ac5a185a08fc11f0aa24d8a08fd3ad2b0625347a5930b26e607fca628717281205ec1d881b7023e020c5c2940a8e2f25349b9871703fe5314ac18589268a05eca5081b1026604c40a18e5b0b825cc29a2d3ad1e9625341d894509e9725349a2855103fe04847a55345929a4dcca04817702fa154409093450802020c1f5978d281550260ff858903624a540aa87530b59500e1958c78a68354049a04f4ba60e06c2678d1e919e23da25edcbdb1e95066e0cd916ea7eb25349c353d78b96170c30b5373929a07649c347178aa21c5a92cd3e5054a196cbcd471783fe53149b982090e2e047c08c93d7129a560c2c487910b5a4d8c3a793f5280605a492c930b02d204c41048a7d28565afaa01c2a50286585c11093c6a7eb08249859354a6e725341429372a78f047c08c83c926aa4fd29b9d3730aaa4f1a9fac1e902f24f529e3c717023e0464ac1800d29f20a8cb0b9354a6e71c5c08f8119129a07fc2d6874f261653e49e34717a7ea07fc4a681b127ae4c1c2aa8717050a003238bd3f50cb607fc4a681b102f205f49eb93072c2a15540db95830e2e5e849b953f583fe25340d893d703b20a94b0a823102c14f5e4a681ff28ba154409093870e9e58540ec940902c94f46a7c802d26aa018415253b9840e0a9a9bfc083286d4dce1239486a68b1434aea8504a68331441b98c40a6170fbc1f58470a5d304cc0b050c387de0fac2344e5b846e17f430b4da98bf6185a4a6c5511299255e56382b517412536ac181ff0b121e442d685ab26c61d2c3a98789094a130c2319393129a17ec4ab4b8d96e65b0c63a495787da02ec0608a4d24d259243ec8956949b1744ba1494d929a585c5268b858ba2172430b4a4d81760304934949a92af02ec8618162929b1d34a3187530e961da406292d925d203140558a4d018a02ec0608b8503ae255cb1b894d24d12e1606280bb218652840b2822f278a36a25b6c6ab0a765a0a526c0711cb62db40e48a4d019a2e145b48b8d171614ecb254a4d949a295cb4f8a4e96db2db41dd930b149a295452b8a51149e29642c3864126e61bcc35593d09cb70dc45b2817b12ad2db65b58b7116d22db45ba8b730b0a1aac202853b0c824dcc3798e5b27a14c2e98582bb065e2e82974c1df046a4ba2985c1f301e64dfc1e952e98242059296cd2d925d22d9a96cd2d925d2292a96cc2bb25d22dfa4abd295036525564aa8957005949be2e687d8a4cb1904b845201883e019c93c4295875a1cba0ddc1bd03760a52532c81b102e20144058a65061d47f61d493e6a1f303140db50cf8c16184496e45b1840615543c485b0a18703144774f93abda074494045f78bee548263bc7790ede) (ReplayFast.packedGroup 6 0x4aba0ddc32b058a06ea5f0c80110162f82a1ec57703e25182607c6b50a551a7e34f86970bb9280e1e486590ecd15be76682eb1db907062b78551038120862fd84188adf070410184a50b5607020c2c1850add12ee0229684838316142c085870382329463f84bb0a92280a25dc5810382161c41089f513e616146528583195612ec27d84dd08025b3460786bd03ae51faa1cc3a727ed280e0e08a032cba5a7aa19c135273307ec0b14cbd8f2e102a65dd4330e3907062529399287a32ec0e04a118aa25afa0e0c5810b0612949cc81c12d1a20845088a130b0a32e4193874f0e9a12ec09a9463261a105420b84f909c20a1c0b2816703a2021493c845d005907062c1858119760704647447f8cca332a0e0ccbd2d5632ec9cc85830382160423f9439199511fe3c0878f199e11fc63356ab89761a343a287390d9511fe23f88d2a873160c2c096aa99774e642c185850f1a50e465d8c87096e2ac2a1cc54b2d7d32f69cc8cbd094a50e42a594f2997b160c2c2858119721e2465e5439a7321d4c3a7874b0976160c2bf8581251233329e9c74d2619125e24d849724f14e662c094392732160c9e98c8ea8735bac252844f09ba50e2a1dc44f28755bae9cc85810b0a160c65c84bb094a113ca1c84f508d1116e38085dd08b615b29ccc4a527315b8e22784688cf719ec33e9620ada30cfc1ec56ad8bf654aa9e9cabb096e4a1c665528ba4e6337a410c5ed0977129441084bb0b52129441096ad09764a2c3a6947f039e16aa945c4a5104212ec2c38585251616a43c68ca7154a12dc63d528b8976534cb5646338c664a2a2b7c181005912eeb5688210976161c2c285810ade32944f989f527a6137435e96cd8e0213a4b6485dca7a720842c085870ade4f4c2c29463194913a627496d0a7a716042c3856f0b0a329441085fb27a65b34b68c6b902795b362c085870ade27d44f98585194a5ab425d87010bba4f4cb64c4550acd4f4e26e96ac8adf5ab42b784dd27a55a7eb4f8e3b0846397ab4fc429085e389aa6fc74f0c9e59cc11a86eca7a716142c08c892d5a113c9e985850b021294b4f53d3897612942fd841f00ce4f4a2b7d6ad089e15ba501ca031c7610c46844a03886a10bc67c456fa9be5ab425d84a5140615bc0ec93d3a7a649e2501c4a52d5a16142c094df1406281425d8757272a1c02a6fd6ad10421294b6696c90eba1d5c24a94df0a5d5b2625296ad2d92077cb5a56c9894a2084b6696ad0a5e1d5424b96b5889e49e224bc1d9092e15bab56c8210b0616142c084a52d6a5b2465c8c8f2d5a5b44297874d157612dc3368ccaad5b5b24b5656d18b0616042c2813519715b36296852b03be1d7425056b5ad6a5b2641096bf894a53cab5ac8210b0e160c2c28581094a32e465596bf082e5b240e880d7092e5b34b5a846d00960114a6e56b58b02160c508858519720fc4b5a56cd8b02160c508858519720fc4b5a85830b02161465c804f00925372b64c5870b06160465584a52d5a49e42c28cb92d7e105450883f1097611442ee85830b02161426f8cb8ad5b160c2c08c8f0b0e32ac32796acad7f16042c185871956161465c83f110421294b5f84a10eba518ab5fc5810b0628442c38cab0b0a32e441084bb094a077ca6485310eba1ae424d84510bb95a7e24d864f156612dc6605429893612743ab9428a873159c2b4875728714ed60c393b490431524410568d8b0616142c08549197120862c285810aa212944108587194a12ec9e992790936036ca8653d38b0a16045018587194a160c65c8a050eae57bc27185668e031c0438285dc9967193c93c48218b0e161441093d3089e16042a88ca49043151441093d3089e161c2c085471965208625d83ef27a611542c08587089e152c4f996270d8a20842bf8691196a1bf426e8edb03ae076c29985fb0c2e579c3c08766a7a75a342a585830b025a7c4108c8f2d5a16042c18ccd27a61a4466753d38b02160c2c393d319555ab666596ab896e2aeab4fc54d2d1b16142c185810aa232e299dc5e726755a1e3f38c30acd359cc30b85fb0941589e2fc86b90bb957d63c0866c9a1b161c2c18d0cabe7212cabfc88b0af5188e3c485a8812b161c2c180950c46113225dc5ef097551660aa8d849b132094af98e109757556441c44bd892e1f6225dc4bd104236247238e410e2a161c2c0866504e62eac25d54378c424e2a686c8330f2e2124411844700060fea66fc5870b0659a225ec8211b12337c25e85df11aa34441fcc04307f112f6414888b097a34447088d0c897b177c07784bc99bf20846c48cdf0cca516266fc5df00864cecb188823105e1e5c752957f19be0bfc6c24cdf99be17242e385870b0615fc0238105005a021c22394371cfd55fe2c3858500a6018c2068e64a86f02940509294a6770fec99d92938b06161433884d2897b161c2c084bd286e0fd274ec5830b0a19c470895f509a538462c185812cfd36266c48e9d1b124a4c71b8e470b86177cabf8cf9006a5a1c69496270fba0bf41088e1104c209ac1758dbf2d5a376ab13c6710b061614b135687806a19c42c1858501ce09f461887dd0fca218c3dc84db001602c2b42c09d0059589e43184d2a52736249498e3b086a33e417f8d632aff0bdc0a98df8a52713cc74ec2ff1ac536262ef8431085e108c6c492931a12397cb2e80431aa6)) (q (ReplayFast.packedGroup 6 0xce4a0e56ab83f65282b4fc2010f1e0ccc96d568d83f65bcab3bd18505de46f21a8c6f506a159c68b082f52089597e441881b11965da4285565b865e4b4ab05c4b52bbb14f419796a2a6bb0e849ae55c186664d1aadac1832f7d4d360f88573269956262a4930caaf3029422f55678c560d7c12f444b905e218c22595658b7a134a5f1c64f17c5557ea6896f0aabb41cc175900eaab30bdc17791c4aaa31d3496d551ba0c203ac7be54fb8d6e535aa74ca552cb62e6a9e7d3cf090d50e62e19550a86f28f41578aeca1631ad4858500781ae401aa08c6950d36177298fc3a7263d4ffe1cd95b2a7eb09cc8c153c3ac5252029dcc4b90f992e360fd93c702c9255e5c689572d8659c29cec39718714d663ab82a0a56300f41fd427584ea4ac29abc6b50a5d3abe2e98eaea607194401451138512026c141500788ba49e2783d28d253d3b1609a86b50a9a14ba23ec3c108fa3172760c1f52ab93ae62a894f2864b1b041924eb384024ba2758c24b0e0e0dba757c24711d13aae3c185ac9d47015403e4e9389125a6241aceab10693a2eae092c49ceb122420e4e6385d60bf417f90069c87390c17482fb2225390e81b82e32025384e10f82a49bcb1adc9fa4dc5a4e254e26bcc33b29b506860b88385034135363278417094134ee3c596d095f3004c022939c859308d48bf426da6061a8a10aceb304da384c1648d3b2aca371410a80f519d2119c74582e784d6179414686651e0d0b26759827d00760b2467483c5079230c43ee87e50fe61ee473e8dc52a82549c73a42c99d660f0c1368e13078a062c1d7826107661c3467482c90bca0b9c69d95651b8a0a34a8d42e78bca0f0c1e2826d1c26062c1d982c9075e0984386863b2d0e22d2164c3c50792188430f8dc52a8239d2136c26d06e23532136c26d1af20dc41e281d303b60f0c75781b3032e0b1e57f96c515f109b61e283c728ce379413682e71d7109b610a850101e9085675983c5078e390c75c82151b2a379210ac21501560fcc68d8e631b8a09ac02185e3078a0f0c1718e13035a0ecc3869437042108567318dc50c42178c1f18ce91a7600f4136808d058e062c6c882150f610b1e7318dc51a760b8c709808d04da00f431085e307c633a474982158fe64c5cb0582c9058e1f6c10a87949d270f141e188ab2a921c341d94e7d851a582a731ce6305c6384a731c3c9078a5504ab28e4587e611c2721c3c5078e0bfc1758d7928ce379271fc3a907b938c616290fa9c5750449d94e258b1a4ffa707c3a927ed37de26e94d89bd71e34264866c869f05c41a74dd983fa50e26e5c18109ca15a26dec0472bb936e629e877909665b6a1a9c73b06a5369e3ba976e9b271e3c1ec4d81875255e26a0c37f17c121be12b809f10dd349e30686130bb933dea74911f05d241121a2c2092771099635b832081eb33a46a08cf700aa349c07a8dd91c8a0d146de86212ace099413085e5006a08443ee87f30fd208f416282169a8308d469380f51bb20b746fb4d27868a4d641324b41891259721a2c3451a4e2d040728cf71a820f241e295411c5639146748c310fba1fa441794bd0892389423a965c9a832d041598e45068a349c132826107920f14aa08e2b18f7187c5afc5e5278630c25a0c3451a4e0f241e295411c5609941308e45186200ec1bcd65f0fc90d16ab28e0f015603d41718dd884cb0f1472282651b5e349c1a28379055e0f2412c85d3078e095c01182db1bb209dc52382c514890de61e18e4504ca36bc6938277078e2d4c1e28b5f079209642e9825700460b6c63d4345879239141328daf1a4e09dc1e38b3f078a09642e9825700460b6c6ec82c5168109967228dbd2ace09941a28e0f078e0f2459f83c516820de463dc2c51bb10de63ad83c50ea60f0caaf8d92868b0f241e28b4107862d0c3ad875306e20de41a28b511bb2557c39445b98c9259da007cc7b001e16e472185890b1e119ca7e8e929a1f16342c7882098f716e4721800f08ce1d8c3a8866c8b7317ac021800f1bd616242c785b908c6132c73e865f1d82187c3dac6372ab222d22dcd68d0bd637aca7d400f9a8238c4721800f1cfa3b0461887e1115e56846e586210bca37ac23086370cca3a4a007d357001d03de23b84290a1e31ea007cd41011e16e46878e311c8600ec6f582110fc222bc07b800f05fe3b1207bd5891cc616242c78d8109fa13dc7588ea30a1e1ed474984cb1b723b02007c7e52b12398c1f296cb01ee003c02d82331b4d38c66a0803b1bd617ac71845b99a8200ec6f585b91d8a17a471f8e7d04221f9441595b51c865a7c1fd55b5ab42372c23086a901ce3a4a71fc5b91d8a17a46a0808f007637ac71f45b99a8200ec6f580e50b72398c1f296ab1cfa023cb5f8e43016256d43d8879501ee5b2e2808d80ad7f37acb5f56abab42372c35493578bca3b022dcd5b5007637ac2c6858f26ae369cb558e7d2b42372c14685b8ad7f17acb4f94faad57023c072803b1bd602c43dc87e518623b02adac58d0b1e015402b95b4ad3f16342c784271042398ab46c58f1d26108c2188e632cba343a6f5c2731d8103de07c80f71bd6565c75147218ede1c82b42c67109b11fd62f5843329f516e604685b90b6a16cc3fa823e8b73084445f87dd0b721fcc11f48bf917e08425f0c32b058a1ab437a876b0d222f84b6552af8676) (q (ReplayFast.packedGroup 6 0x45a228fc3ed0a3e109c89191690606428a28fc3eb07da3c4479183031df1146e3c493be899f4ae41fd44818eaa1d2c37644438bea5c421f0d4bd0f4658c2094c7550e5101ce0fa877d101a168444c87c1112e232cb79861500e601d4b8689fd2616033405580f280eb01cc0fa877d0b4222643e0807501e602ac98540758ca25bcc06480cd1c262662039c61503ea1df42d08897119601cc4f7970d11da265a039c6152de607d43be85a1112e232c03a8073120e5c2449b88ed0efa0f841f683f1134e26644ce897702522ab44cd412983ea16844498851112e232c438883f080a147c5b694e30a3604a424084370c8a191c2f384cf088525de352832f0ff524de30a96f30efa0fb41f8970d13fa1cdc5068917826a152429649078c2a1df451588ed2e1a26a2476c5d900560cd4452c21f27ba4d1c12182d8901b129425a84af0fab0af44ef45198aee15c48f845118b8e173c30b93b70197047492680cb13b61e0448383eb07de5c2498590c308d2272c05589cf094a07d44df97310a2224dc0b9857325c60dc439686ff06fa26b2288c11d0a21144e26282bc8197032c49b811d2616144606296da88fb14442af42bd87da0fbcb7640cb819607b448340cb88fa14644eb876b224a398c08e897707820af447689cf114a22a440694cf0586238c0b880cb07de0fc43ea8e43138e04b44ca85131396159c3aa8335275d144e08e8977078214644eb82bd0ed6449473188ed139e2294471847d02e2032c3ea8e43138e229c42183ed0aea157c28985170aa24812452c5830b0e272ca6989c288fb23b44e7847d138e04d448b447d88fa06f44e9851913ae1dac731811d12ee0f0489282bd07e20fbc4d693b51396160c452887116da26fa23ec9d3224a0fc41f789ad276a272c2ba81730a32275c3b582bd023a25dc1e08e630b06229c421855f0ac2216447188ed139e032c3ea8e43138e284423e4e43824e245a4e9c11d12ee23b44e789c31c86274c1598906a24b0fbc1f886f52e0d23b6731851913ae1dac15e811d12ee0f041f783f10b0207c42bb88ed0b3a224c44d88a72a065c1a731c11d12ee0fb41f7863f0c8619244e996d1138514660659717139e1dbc2bb8e6313961bcc28c88edae6226fa28cc1732de2271c0f88581023a25dc1e0859d11da224c440855f0a32228c30a864313a5032e08e89770196241a731d717139e0fb41f783f1276a159ca2a875703b2128c4e189ad070a15dc0c5870d07da0fbc1d987cd235611dc8d84e4387da0fbc32784c7093525269db961687af0ccc497835707ad251649e894512912f867318e42942f031c92e492f84020ccc09995510641249e3ae82a0922f0fb41f8854b0a59240e3c292ea91e7267c6eb8a04823b04744978a172d3e23fc493958112461ab450b948712361dd4b79890f0b0e176401583ed07de4becb8488f3122e15cca0a83712d020e7c48182c5288a449423d912a924f285c3c7935b124e56044918a17290e246c3c785d90056171c1f783f106e22f849da9263122e24f447982d70d4607c4348973b05d244fa5f0c37111fe2f844814a17942e585a8f8c8f32dd6245a50bc91f2de6243c48584a907da0fbc1f896f1122610144d888f3142e50bc8fd91f123ee246c2ac8577122e55c44934a17899639743c849b183fa52ea497c11d125e4bec19d81fd07ae17642e383eb07de0fc450b86a31362142a50bc1fd296126c60d68470928b5c8c510492f823a4c2c0138019018e24bc9d6936d015624cc4a28a17136247f44dd49b1a7d6225497094c7297257944d84a17926622740f681710f9a0df450b85732bca4dec3e592e110162254a35859f13461dd430a89a6942f0fbc1f891fd142e4e943a58566a98f0dc46bc4945913a07b49b680ab136a267c8fe8a21298e06843e5880b058a533a499c3eb07de5b0a497c02700324c2c063936d113a24bc49997332b022512b99d1fd1a822522b93c3ef07e251542b381d90eae0a8a1eec74b07b95c8e2b98a16ae3f4bf426549b1936205b4a2a56f98f0a4e92a63d36d298d24f649e85750aee284a49ec9410ae224f2a63c89d298e2504499892f0ae2350449e894528aa0734a5d54c78aea15dc50989b5133e51546a081cd2976287a4a9c5510a05166e09a852c857b0fb41f886ad0d5626546eb89c6823b5c8c32f89072de6270c14583eb07de0fc494d89cf03ea12bc23880ab137e04744a980c5126e0af44ed94c70aee225497081a10c2a5c9a15ed73107de0fc438682bd0ae65c7a15ec4af03ea03342cd88990f8203ccb7c82bd0c721ff4456411dae464a6c4e783ef07d6241c4df8471004e006413080c72e625bcc4e184af07d60fc430a812113ae141428587751d8215243468897023a271ab7cc3eb07da482c21391eaa98f4faca6396f8ae630fc429e853713ae3b144e35727935a4ed44e5979528bd4a6e3c6929aa18713248615723ae465c9c4ed972d8f064daab93d7230e1a17642e383eb07e2154428197170d455c8e86196f309955c7eab889caae2f080ca6257138d3a27eab84c3ef07e255c2b79c65b2de55c1e4d686f3276a272ab7cc9cb2dd624da39bc405276614dc39b56f387da0fbc06e84a2ade30fc476256ed8c9e126ab75c17d28a95b6e4838953055625dab68c4c509355b2e06e8730ad87129423456bf8a2a4a340858edaa83b) (ReplayFast.packedGroup 6 0x269c46980cb055e248a2ccc7cb0d561ab44cd89e10faa166444f881f127a032c469c33311a524f61c5832f11051f5625a89128a3324ac3e5847d04c204542a888a50ede250449e88d11136166425285192e824d1425a87d513d5146623e851926a214422ccc76f08fa16647608518928324ac1f687cb08fa098408a8551114a1dbc50689ef128225bc32480d32b2125be1f689fd12460acc2898a24928312d4491493d88fa1a4436448d38bb200ac49e48a5940a287c23e891b2c9614421f6c47d1256098408a87cb0aa222944a085110d221dac23e838b07da5bcc4c089871a8e52921f6c47d12de0fb450289e713ea5a4446888d310ea207c5b681bd2a0925be1c5847d07d60fbcb6196a2928311f44c78a1f13de5bcc08e966b13f922962ec802b064e25044c7811d065222944d34941864e1764015832f06560474065896f127b24bc99794da9257171c2ec86a307d60fc449e8397072a2504495495387d60fc40af81530a112506090850a927b14442ec85c70d46250401583eb07de0fc41e58977133a142c4a98121127a0ee49da82d9249d267623e899f0552261cb2d898e92ef17642e386a3128226744cf82b512ed267e23e85d90b8e17542e789612cb6259a4cec0270baa0fac1f783f10a16048449e93b504ba5c9a4bbc47d12364b4c197892292a70fac1f889458a06055c285494187d60fc44a942bd894a129c15e89fe927719245c748f383ee1fec16786ad1335236625393708f9715244ce43ed87da0fc435586ad11e5146e1c2934e88fb14d44ce87cb0a6a358428d847d0c2a286a23ec7cb0a6a358428d89a91442273c4bb8941127616142ec802b07de0fc44e5876d08fa4ed42b389b505b21bbc9a9899f0d5e5d3223ec7cb0a6a358428d89a914421db44e5897712820e5c1f883eb0a061a344e7893b0b0a251450981730de64c3c46f88d9108611f445147cb8b225e2c49d853712ee24e43e583711a760e2406547cb927614dc29a83eb07e21f2c4d485030a0a1a3408989f10ae607c43b79674935314d4b8947cb93521f2c3be8720935314d44fd47cb8d3a24ec29b853507d60fc428289a90f9615dc4f849a9927614dc4f147cb82261a341f783f1276a51542b395b302da1bbc9a995e30f961f3c40588df0e3a26eca3489a8927725dc29a83eb07de0fc449d85030a0a1a340898aad140a07c46b0869d141e15dc3b783972cea28049da89af2b6651d49a982c513353586bc58aad87e214d41f585030bb2171c10194c51d561a8a4bbc53512ed2846194950493b70ce4a7d49d783f606bc4e9c1d702c9217e2a1850f01fa19dc42f84d6939f0eec1e0811d130d272e320864313ea5bcc4c349c785760acc08e80cb2b02263a4e1c859271d26fe37987710e3926b61198de4933b0fb41f8859a879b07743b3420f808617ac4ce420d822a083c10682dd135a0f341f583ef07e2456c8c39175133a463a4d6c3eb07e214124cecd612aa9266635b831e932b1fa4221409382f60d9a02cc09300b1136e2c2858309b50f360a9851e822b045428f85d907d60fb41f783f1079a55848e691d523c6156428185050282054c296915b05de0b748cf91192c1e56cca2a834306ae280486c8405109924de0a98504879b0fac8f280430bd60fb4902851f004e175411a82330422463c85787dd00b617d445f87e9051643cc10e825f060644e41ab83cd2381203617e82fb20e51c86ac080ca822b25dc406851f0bb200ac01383eb07de0fc408a850502a611c4a4083a305b20facb1e8675a2b60b7488c41158bb2171c1f583f10a0a140c089868d0d465c5c4f889e706e224e40f883eb07de0fc42bb876f287a1c848f2922f242e59d42ce86752b52136444a92e1022920362ec85c707d620348cf96311046209c43188af126e25dc4ca86a32e2e0fc48df83ef235e00ac8e09555128a443c4cbd2910acd26561f791af07d6467c3869639238525de1f883eb0242141249bd1c50a3e0bdc17f914b02a640c2483c6e32ba5203617782fb2c7a147c1f5915b02a640fa1e6c3cd29b6032a28fc51f07d6479c13983eb07de147c8ea880d0b9e479c30f85c70c2e197c7a087b5806a1ed2476c61f04e61ed62f287b4901b0fac28f86152b0223b4406827323cd23b61f5851f1e8203bc92691db2de621c6b8b84ca901b147c1f58f41006a0fb48e6805700ee1e9c3ef82110bca479a3d1c7b30f4e01da323c0350bea22fa28fc51f0c8e04744bd80cb12160acc9db89ea8c8f147c485851f056a58f2322c78b07b1147e28f83ed07d6010c3228647084e3be422187e90fba54d413996dc8c8f19143d18647046d1e8e1f683ef23e60fac2f580430b8e173c30b865f2dba09cc30f95528c8f0fb42ec802b0dc648241759123066e0b5a322c23107da17ac02183ef0c8e109c8f9916905ea0bdc16e82ef2096482489191a92b660d5c1a1864521c5191e1f583ed0bd6010c1f78f531e460bd417b82dd05de3bb47b48f111e6a56cc1ab83431e06191613192f50421147e01085cf0602191428f822d046204741948f228a3f0fb41f585d9060200ac16b86451e220fbc7a980430b8e173c28f82eb0c8e3da2322c3ed084e1764180802b05ae448c1f791f3006e0fac2e385cf0c8a147c17592090c8f1b8c30b865f2dba09ccac3464587da109c18080210b9e08b4118811d0652)))) (q (q (ReplayFast.packedGroup 6 0x4334183909286eb0dc41408720869301cc1a494f90eba22e43a78375274a264a1bac07329f2081c10492ab06920c2424189d104161d5c14f81d906de26ac1ba8485064e0d044ea8db9137912161048207053e077ca7c87570ec61d3c95583450792172411b965d137a1c5c39b80811389120eb5294f886eb53e43a78345274a27021a4c30900e60d2415d8343079608241a387cb09060dc41418374890703340fa8345040e0824a7c829f0eba18fc3ab81d903be22e44d08483064e0cb411b8a232cba02044f48737140d120e3be83bb1106215cb51881d0a6a2164242848308061104298856d140e2854357812d0ab50d2603982bb0416081c10494f925560a7c3ab976b136d0d1e1a2820704124aac4fb430987ba01cc3e58a1929f224643a782bb274a2732183c34706920c1c18492d68f97081c10492aa8f8750241d746df87ba01cc1a287c30dbe24623e1c3dd00e60d1425c84b113e51c86482890106ee23c236fc4ad12190e0e4a889d9070626aa1bac96313a20dd44db434581ba196c1a243dd80e653e41048207053e07443a7936886a7098cbba42ed84121fe2039c2ed129601cc4ba82b511f10bb6104828306a65e3447c82ed13221e04943897d019a02ac1ee892d06e201cc4ba81ef040e25e425586df103a1f0c0798071046e0d049b5898d2bba261236fc6df06a60dc4039897507ba24b40f797bb0c2a2632176c3dd0e1a0bb223cc61526050bb64c8892d00e60ecc176820d13050f761a983dd2b0626121eec28107ba0eb423c899087bb0dfc4b8828106e20eb44c888f90dbe1bd4039897503e60f7440c88b726422634933898510ae12d44bc455f841608241d1934a85db01cc4ba81ef07ba206445b881d10861f3c40d88050dbe0e4410381730aea1bcc2ec9321033e157c4c682ed099a3794762896d289625fa36fc07312ea081c1978329131a37944b646d7818a5e32140c0c505010d4e1a989888bb315d44df44798ae2260c1f6c17d27110f7603989750716082c10388db064e0ca49a3896c86ff082c10483a101250d4e0398975057623e219fc3a915e101ce105820700e657044b64073ab020cfc0398971041608244c6833b058a350419590fb217226441d4910704d6252a19fc07312e20df41bf899125f624b2187c353061d01ce105820900e60d9c1b481cd07b901ce03993ad130901ce1cf899106e2082c10483ed125a08344c185d90d1a1a444c68553067e11e403945d9873e26443b7820b04120fb449681f1041a260c37985750736252c1b88173197602bc47c447990121f44105820704121e2c24089990dda0da44b686a50d6a0dc44bf8735025a51da039c20d13061bcc3b7857303e2227c47088850b3e01cc38e88bd0a6a1a3423c9321131911e622084a5041a260c2c1820b040e08243c5848113321bb41b7896d0d4a1d740ec83bf11c649e423c897c841b061c10645d58eea566a2e7c50109ee48d22e3c52127c916761b583670c56570a2ccc6d70dbe1d9a28fc0570bea1fb223ecc9b162e15d464743f1af4e11f41f8842f084a3d22289c0190e061c1ca7745118a2210b421a91fa8a233d742148f4c88fb0fc479e84291e7d0fc621684350866472a1f7cfb72372065481643eb83e207bc0f68a8e841b082c104870906dd06be0f781ed1209045647e8905124a2404a7f8910819700640ef80d701b605a46de81648057179c1fd4019822a06bc2ec802b05ae006423e820d01960d0488143d184fe51e215ec8531e4d06be0d789ad003106be00c847d0aa6147a08ec2c52959032e00c80cb0e4104562a98018819700640658615003211f41f582610aaa0452065c2bd2de60f441e780cb00321b141f8811d29fa0fbc4e389f91d8a4dcc0d743efade6032ca7e801908fa0fc4487891b123e3b149b9883b1226067447f43eb87d623dc15b891e87d7006436289c7056a259215ec0190c2a262a0d7c47d1346286c7158a08833b506c9d9411d8c2a0062065c0190d8a242c4e3861513d501d635b832280e71dbc2ce4027806e54fa010c1fb035d006600c8923057a00840658785040200649db8e3f144a0ae44b440218baa171c2ec80190b9e00844b382bd2e5a287c386847d1246271c1578a2500e6263a010c019056a248a00cc19d0f960064013802113c21f5423e8913057a0474180870d065e216c15782bb12b6260403a8a08823b0474065898106663604155895a833b006401380210f9627843ea899b1292032c19688f2804f5cb415e402180321f2c5024019857a585c3c080192e5a246c35585d90b8e17542e7802112c2067406581f3004e0dc41b9872d0dfe26d20cec2011c1d009e23e80cb065e5aba010c2bd2e5a006448d82b50a21006649980190b32144200cc2bd2e1211f40158021004e0fac00c83ef0a26242c4f181f5114a255423880ab018a24e4ae883710e5e1a340ce8b22914b2294155897a914b0ad408e4513921612bc25c89df0a2627aa2ccc77503ee1aacba3451983ee0cbc59142f18eea57da0cec7752bee225497081f10ae605ccae882f103390fb61ce8092857b0fb42ec85c70d4628ac4a4847d07d60fc4065832f057a147c08a850912a609841c381210772452a15ec32f0eee1f2c50786ab0aa228844f881f72cca0af42598a2887db11f44958261022a0fb43e58551114a14642cc8a0d0d5e) (q (ReplayFast.packedGroup 6 0xcf44a1830b07062684494855f13660e6c15789cc8abf24c41a393b7002e0dc44d5820d0abe27244ec8173122124c600b807312620e6c1578934925326844948073136e0abc4a8492993420cf403989290556257a494c30b00e626841c1894f055624a24a7c07312d60aac4a7820d12b925ae00b837102e626dc4a7839f122225aa4dbc2ab00e526861c1830b067a005c1b888f112322404106891502e60f7447a82a9073e2494488c76f28be0bfc9a643dd841a24542b98173002e0dc41cd855f120a24943be885728be0be49a643838616250c19e807312220abc1ee8383276e27321eed3b712690e0e4a193b700e6244415783dd128627041c187cd13b10e0e0fa8073055e005c1b8828b0f025e3405589bd0c2a00a44ea866d0eea14f4231838326f227149c889c892230f74185833d002e0dc4039801f0ba223c4486891903e22684482877d083a2424aee83831242020448849a1867e1f3449243dd92860f7447a93b705510f7603982ab055e4edc4a8430b92860cf400b807313420aa418582af138225444e685870c920e841d689ab13b21bd43b783dd1326350430a89d487bb01cc1e0820b040e0c941ee89c513aa14e435592f91d810c2e15480170416081c48c890511ea0e841d68901124a1bd418588fd064a0f7448889210d221462185c01706e201cc19482c50616220a4d0d3b71287005c039891d1342250c1ba82ab074e258a4d0c33d1432247400b807306ea0aac4b183a90736289c3e689b6867b274448e89e1144e0dd41ef89e3067a0cc44db8a231a8226824f1c01700e60e6c4f149e193a2247403989e113c70aac4b149e193a2277e00b83a906e927463c6936a939f24cc0b149cb80d658324e3c97d036126fe053862d04b526ee06d802c936b1374b92947e935f09ccb1e437984e2039401a837918611f5e29594650d720b5a207c7d7081d26b67b391e7086248924d4d0ab1df210c484d49a78ba217f42fd806f0059268e2f280908b732b845798b030b722c124cfc7510e9e084c67481e9249604cc4999629045926762ee88e50c2d266e2a285ad039e51fa41bc837088526662fe8207123d25362ff894c9323139c33f811088d705f4603844f018211aa4c7c32f1d52541200cc0191719263600c941093170064a2b498980323aba4c3c0191b79261600c8d268d3f006434f44bb803212ea4c1c0192d99116e00c845a8e03006438049818032589a0c2c019030925fe00c93d092fb0064a05497b8032433a359c0190d6525e600c93c692ef00649dd4975803229f24b8c01914e9123e00c848e92df0064a06496d803257ba4b4c0192c31259e00c942a92cb00649ea495b8032520a092c0190249255600c92d092a7006498c494b80324b224a4c0192841251e00c9300928300649a448e9803223a2373c0190dcd24ee00c92dc927300649354933803249a2496c01924d900b600c802c8bbb00642ee430f9036205c402880b061d24ae95496c0924700641e4962925ca520248fc019251218ac34f491b8e2a18e2408c299050a2042489c27104e63f12487d2b30c72476438a91d6921709c41398fe691ff19c4462d525118a56f247cc20b040e4d1c4c948f79db60eca1e6c1db079917661c885d891e70e8c9f643d784020f5a274c5cd09d1238e37e872691c303649bf45f78bda17da1a4c26b0691234e2a390b0917b1df49be48b981b63532452c6511c25221637e856c90b7179cb1d485386663aca404c77d18ed0f4604d83d0900f194c80347f9838235c23f8c1c11c651fb60e08e908fab070469a47d183823a523e7c1c11cdd1f2e0e08e888e43070474c46df8382394a32ec1c11d1918fe00c828b00e64d522adc4a72b2112160fa865c873315d4b3a438f865e2cea1c1c53712750d262f287f085db09fcb5d4281877e201a11dc3732d89024e3bb970c802f08241a480730126005c11d9774802f005c14082ec86eb01cc1ba82af056627421bad64d00e5024e105820901264d2c039890115e20aac4a74349802e024c97d834906e60d24105820901264d2c03982af12010d2600b820b0412024c9a589ab06f60a044a84347855e01ca00bcaf1002e098c176c8f500e60abc6bc8950802f024c9f3801700e62bc41ba8950802f09841048025002e031c60282ed04122c1a154c07305520aac48240938412024c1a48207068e024c1a482092eea0a340394093890a0d241308d79041608241c783990706024c49a4485869201cc6bc82a913b1120e1b983291c610d26578834900e60dd615788f486930d246bc807306ea18544e882b312090f761058207066e26621bacd7913b201cc2ed85c9040e08244ea86a30d22425c14690d2869335e44a8837506910dfe149831086eb35e44a889d906fe0e5c49a43498502251a1a3d07b04d642521a2c2ad00e50c2610582072b81020609a8080860f0a7c3a781d125b5045613080250412005c50b407380e60d141ee81150f96132a08ac0730612045436f8347095e1f2c48e4115861201cc1a4820b040e0824a7c92ab053e1d7431f874f0eae247406481d903be22e41b793a50ef2241408a82b711e9045648281f7120223f42c08375060e121449281150652215cb5185710a6a120a242c1f7077e0eb44788329058a05c43f58857100e14d42b98911090751fc48a4307877e082c1038209221a) (ReplayFast.packedGroup 6 0x56cca94870d0422371c2be8357072638521f4d59709f2379c1748d7c82df245433983e90a3e56540b78e3d1cc2109c11a8d0a82df565433984f102de396228fce7909e239ca1f4c915099a1a4c687815f07d238bc72884271a010fa60af8d0f0ce613fc1f489152b4205bc6cd8d691c5233f46e18055007e03e42f5868f0862208c72a879508c60234697416fab42057c33984ff122a16242c7877108c636d492e84cb0cbe147c67d8ce719de338c689819502dd147e2138d991b8234ac072851e8ee31dc471a84271a051a4e2828e3d1cf2565473084270d252456339850109f6078c0ea823502c5242661892992a112416adb8c9291e356cc0d848c39a1633b468388c18a1e4b1a42ac5890b1611f4aed85730ae22c723b8c423085633ea349c1531a1519ce2c6858f0ce61a4c4108e6c8d2719cc3b887510eb21c9c2f4885511e2343c6b48e6709ee13f438a8e591cc219c448486931182230c4178863115e24147288559120f54e40059684920b56842328dc32a4a34ba478c58d0b1e2084714485587e619cc17589450b1a163cacb88211bbd19ce3b883e50d0a21542f4890502ae35946a8850b0d1e17d4266959711e219cc6ac490587ca140c2ed84cd2b2e19bc48285f505d6363a482c5e911e21a3c1758ddc91e317a441187db05d6241430f8621120e56846db48558ee21a141f28db31b163b2472785f510aa1a3c41181570bb619bc47849119c9e1c5472448f18fb6187c3108dd28d0b1d443ac87270b1216343428d8709ee13f47538eb70a1e244448c85711d02322423084291d2d1a161f287510eb21c9c2c6858b0b1e179448a84fd09de362c6a88d770e2a17d433888f10d0a32fa478cd770ab235bcad0846511e2355248ac7510eb21c9c2c4858d122a362c75e84f712223ab428789190ae215646448e870852118474d49198b1216342c58cb902422c9248ac3e50b16163c38a89111b4a35f42fa84f71d3e19c448a86850fae56842328dc711e323c431092b4922b16242c6858b0b1e32fc6628ca9191a1f5c25384611d1d24462c4858d03ba162c4888cbf198a15cc2c98915165524462c481dd0b16244464d8c950b2615cc58e8915a70e04842338d72922316242c78537080a32d2486c9090b1216346508cc90a6e3362484c58d121214f429c8c8c921316242c68cc50a76326a3b8c7710bca17a4764477182260bfc76489092b2e1dc2484c03f0226141c2858ead1a1e03e40af8e6d1a3209cc10887e50f8e1eb408b92c5032a10ac6a584671d35241e2c6858b1bc24bbc73949058b1a162c6f792ef1d4d24065208a390ae228ea47ec7590ea21c9a47cc1f70a721aac4c748f58e2a1c6470f48f191e223d4ad08dce91eb09f474048f19a8a34e413585591a411f5e73c85591d3d09de13b8666841f38f46f38e9f041e39e23b8c6d71b160bac6ac46d785fe0ba46f945db8a1a562c28145d78d3a4cfa2e4c74b0eaa541a2afc611128219b2254c953131511ae0be8c07080211aa1eec2c91eb50e0e1e1878f0d010d1e632979a867f09fc0d586d8855b035c06d895a835f1f5c09c852c822b17b44834025835e185408a833f004a01cc1058207055a0a3484882eb20f900960d793b700e600944ea82af124100960d793b707560e0c00b8371068e24144848025123207dc29e977a804b00940d781150416007c2e884c7040653842a5815702be107cba8434787560e0c0d7833f004a4edc0398347055e26f21a3c6ad248e0d1c10289cc8757082c1038335268d0e0e0d788fd276e01cc1578992867f06bc1058207064e18549db934707060cfc197899287070c04195833e86eb3ed41758f96868b0bfc802433f934a0ca44ea430b89722c8a156c20b041242e417590ca835f2e14ac08374822b005c03985db0b9204541ba82ad05660aac0d78962855b0dd400b80730bb6172448e82ad11ea06be1d495810d450456012801706e2176c2e4864f067e0c2c30a86a3035e248425289092bba0452185c61500e60abc19f81f5004a193c00b85db0b92081c35181af0e4a12941858237064e4edc1a2433f804a081403985db0b92175c2e8891905560abc4b089cd0c2a0cfc3514205898e081208ac905067e0eac08a88f4868b2754167820b040e26f44e296b7064a1ab44c9430b846a4e9447c890513aa26f419586ad03ea5ada154c32b1b7108360fd93870242274a102c78d250906be2ed85c92bea1a8a012c205004a08340d784a5055212aca1789c085531294a1789bc835f06bc25784ab13c908361a38024835f27cc25a89dc804b009418593b71239009601286d7055223d2012c8f1035e24141a28925040a129401285d71222083422f89150de615d40b98383015611ba1c1c771002e0dc4a0c82f719750d16102890d068a24642538908868b36b4102430b840a0c2c48684a912110c2e25b84b113b90816039830b05660812184d54924e254a2102c2050616005c0398925061224141d48382867b1374296430980e60ac4185420586160814039855f056201cc482830911e20ab447a83dd0f9a2402184c01700e60e9c1c142058616197c19e855f123224041a28929124a0dd4102830911fa3504a5d8920925323d432f89de92230ecc00b455f80e60acc185433d861601cc19e82b300e60e0e15688f4867b0c2c32f801707360dd2185c01700e6))) (q (ReplayFast.packedGroup 6 0x2436007899c920b003c48f4599801e166247ec00f292123d6007892291df003caaf48e5801e5aaa00cc00f003118f6007863c91ab003cab6486f801e21ba461c00f1405215600795f88e2f003c38b482d801e25e23ebc00f29a11a0600786808f8b003ca0f47af801e49223d5c00f2a011e9600792948f2b003cb164771801e4b0a3b3c00f27f51d8e00794a08ebf003c4aa4109801e04223acc00f12911d4600793fc80bf003c02f46e7801e48fa36dc00f11dd1b5e00788e48c03003c3004693801e1b6a347c00f0dcd1a1600792888ce7003c96545db801e4a5a07fc00f01fd163e007876683d3003c0f4458d82e21bd465d458b8d661bb22c4c00f139610722bfc665041d15f600580050161147e1c888568a2f4afc95943f782e64d3218ac33b0f79079e13e963c83c74c1446041d58f2e23020c6c0351d450166216818e801f003c02c81e303aa06340f384fd02c206340f384fd09f6343c02c831507ee06340f3823309f61a121fbc18d03ce13ec02c82ff05ea383218acdfd062a39b21f1c82f10c655d20f3c1e7031a0f8c27f8e4f00b20bdc6fd41e787ee06341f184ff03ce17ac021868f105a1ebc17b81552aae34621fbc18d07c601641fb815519e90fde0f38427031a0f8c27f80591c1a179c46a882d0f5e00dc96281e687c7079c1f1850b2b2e0fdc28b86d700b2565c1198d5b1b1635646a885e706061a3c4ca88228a2f078c02c81d502c10f8e1f183f79aca016417a8dfa87c70f8c0c686e10bda01640f1875f0bd61a3c41388af0a2e0bd41748dd52ba619fc3868e0907ea0fdc6dd4517831a1b842f6805903c61d7c6ad82dd1ab2574c33f870d1b0e0fd46aa83f786ae0b54191823326690fd6135954887c701641f18d5b05de357a1f1c2f505f637d218ac2f91ad1079e0c68d0f00b237f417a8d6905ee13fc73641dd849e0a8a0c7c50f118254eca85418d80b21d7c0f18315064607540b281dd031a0fd417b8ebc831b077402c81d503c6059418a8d0f0ea21d7c0c68e6704e6063c37688fd1cda1c54486418f89f2140428f963d1c5106361f180250ea21d8c33681dd00b207540f1816525b60c540c78759031a1c9c34c85010c16251c2ee845908e2026c317418d80b207540f1816502421d7c19181e70ea2215421283f70dda24340c6891107720ecc23384612b6a251a1fbc50124b615fa0eec05903aa078c0b2812107c6197c68781e70ea207743af8e031bfa382413983f710aa15f421285170dd90fde02c8e090eb21d4438687270c7214044598dfb1056010c21283f68afb016442a890d084a1c546fd85011c190fa6144828504960eca1f1c31500b21d7c0f183231a1e063c1f186170b9a0fa402c81e30b1207542c7816502360b5c26594fd05ba378a1f4c5890b1e132ca7e8e0087c7079c3b182a50ea2075402c92db03c607743af86ed07d22f6c1f18e031bfa10942148dfb08ce38021f1c75103aa016496d81e70ec60a945ed875f03c60c8c1f183f505ea35f21fad25b0af90f8e1fa83e30a02147e02c875f03c60c8c282925b0b150fd602c81e303aa13e40b243e98ebe01643a886ed03c60c8c1fa851f07d20f8c92d857d0b1715fc16e8dde8aff109416e8ddc8afb0b746f343e98ebe01643a886ed03aa078c1f4451f87ea1d7c02c87510dda535c0f38763054a075496d81e30646077442a96b30362140492d82dd2c7a37721fac75f00b2535c3a886ed03aa07746fe8d2504e20fd442a963d0362145e2808dfa87eb01640ee81e703c60754701875f0ea21bb42128dfb07d314040b243e380b2078c0ea8164862b01640f181d51c95083e13987b4831f17b42e285ef0bb5063647a8e2282df164c54e40d1ab46117a067c31528cd01661188673064e343c02c80d1046a05bc27f84fb09e235946cc8e2919f638e401f80f900b60f9496287a50f561e5c3f487950f8a4b1cad68443019e045c0c6818f05d20a020b7c23502de034433981e303aa38f4280816282df034402c8d0f0ce608d429a81e30b1216340ea858b02c6526c27c85011c7238a42878c87191215cc58940d180b219cc0f181d50bd60fd40218823105a1e5c3d7816f01a214d411a816309f24b1446140d187e619cc068815f07d224da068c16f0bd601641fa88230f2e19cc371832701a236941f492ed118503462f583f5105a1ebc021868d09fe13c406892c519d903462f583f5105a1f24411879700860f8c2c4857f0b164b1cad692ed19ba339c683851f01f2145c0c5818d031e03443e988cb0d9e24120b7c0591a1e366c0b78e6102be083a0b7c3f30a6a05bc0a9820fa5da33f20b7c5052b2e15f202ccd0f122a01640b78433084a08d467e416f9a1e38a4216823519f5016648a867302de083c27f8d0f02be01646cc8d651c5233ec01f85f500b639242f2861f04e622fc04882b30f69016648a816f041e057c68780591b36109c67640598ce624540b7820f09fe13c4687815f008617ac347882d0f92016428f84271ad2569472c451f99ce569468340598bd61a3c4118043064e147c2be842700b20ba4673457d9ad20ba46ef451f8bd6010c347882d0fce08444118327058601641398e6680b3218c3f483e7084e110c6738d0701f206340c7855909aa0164140420f888219cc71e85eb0d1e010c411882d105220bc3f3888b07d2141410787d7022a) (q (ReplayFast.packedGroup 6 0x22e0fc84f70a0213f4119965d0322022c90e9239216a48cc23284611fca48ac91e8c3103c710a40f14191a40642948fa846508c2242c7e591ff241e03ac61882e70cca1f743f2819121d1022e0fc84f70a0213f40459215246211942308fdb13c6173c148c4290b261302045c1f90a0213f4119808b243642cc232846112163f84913923b01d630c417386650fba1f9487b819189b22d7a045c1f909ee1404119850f0afa165413985e50f36429c741921300b617d42338fd1007630c445f87dd0fc60a4c14887970fd2022c2098443060a06423cdc46508c23f64856803b00b617d445f828b051a27848784595a43e1184916457d83f213dc28082330852164c2be850f142e42da2bec4290a1e13042be8a17214d15f62328f8921820b9c14589e11f29130633280eb18625754260421d89ae087448d43e58bea16fa1e7c47712c507e6119965d07ca1294233846103f10876159857c83f3594c4f890471fde416482d8f7700b617d42f28c3100761f743f188bf0fd20a4c148821d060a07e417b905c83f31e5c6b584fb09ea415c82a850f0116104c0c8c79b01d206442ca83cf03f127c6b2982f7118e3e0c7ba8f7f1f0213ec27a85e51efa3dec2878a20918f231c2f28a2320ea413c27d84f520e241ac2878a24918f023c01d82110fba1f943f087e9105e1ee445789fd016a27c430f92b32a7218ec1598575118d27c6431882f20f241d482784fb09ea41c4835850f0ab2289a463d04d297a3fd21f2c8c709f613bc1f282f720d91f6e1388a1487cb597411988c709f613bc4f883e500921f6a483ca150b6a284a3edc46f14061f6c83b90751fea41643328273120d1f6e3ed826104e609bca3786d920b640d40d385590ad23ae4b0e47db94461f6c17b90788fb7199417b905d08ee4acc93895a687cb11941f28a0289b3218c3dc80a70afa13621f2c3e50fb617d417b8ff68fb7288cb298a0f20d23dfc01d87da941f594c507906d20d63dec515c665145330c450dd2bf1235283e5118a0f0076286a511c5e50bd241e250dd6530fb6283e17b8f828fb708443f287b90fba218c07580b10afa021c26c87db0ce241e43328b5e89b316f430c84d90aae117a4f8c8c709de08ccb2e90491fe2016c2fa89f120a6119450d49f189de417c27d906720c616fc83248c7846627c450788c71fe2418482f805b0bea143c5114a27aaca5422512c5590b6a16dca84927309a5288e831905f20ca09cc2f28a1b08ca414c510c559143e1f741088003000a54e493984d4943f20bc43195390016135250dd0650bca09cc2378f79007622fc145828d13c23ff2504c2f720cd231e5038a0f13e208ccb2e8eb929fa231c981866d20de41a47fa874d0f1e10a4287852b2182273654c82af188d231e11a8233141e281c4f885ef118e28247f9907105ce3ffc2f28273004a5974a7e860b260619b43a6878f0f0214ac4e0871b2062286c4e6972f29ea27a419684051839286e25a97610aee5b8413f8f7c941328242d494fd260619b450d878f065e271250dca9d18fe546c23b846520ad231e11982350852164c4634a198852164c2878a17906a230250ac0eb0076347c4fe496381ee10a42c9896318fd284e075808f1a2a27f2507c9f10bde5974824904b209a164c5038233046a273450788c7918e16a61ef85ab0b5207443a7878d054a2f6a463c9cd004a08cca7e860b2606231c4f48c4b065a3052507c53b1d72166ca7a49cd996e2824981866d0f1a27324f8d65d09ea27c4501c2f720a127c627a89f105ee41ca4f8c4f5099a27c42328a030852281c50486c720ee417483c859308ee28363328c8113a231fa504ccb7291628224f8c4f5099a280c2148a0713e203ac7c18f7f0d8e164c65b8a0993a232624f8c4f5046a2a8436390770b262a744e883df13e22f6a503c615140b16c4a7e4a0385ee278a500c92d0a5927fe332891a93fb00ec07d49fb88b200b24fcc7610ea61bb209ec6b5027927de13e8c7a93eb1a7c2c549f38c3e5b5a4f8c025046608d4024855126d6080c3a789470046262a4f7c0a501421e924f5d72f19b60ca4b0349e9aafa1d3435d85dd13cf192c33649e3a44213dc83349e1aa82277ea6c959e93bb0bfc81649d985fe47124eac76705ad241e2fa89068acb1594314845e939b5a2c56149cb8bae1a3a4e4ca73095e304a4e2d763150d27064e088fb196a12ac56248fb896a23ea4e0caa3190a12bc64d49bd8e0215b2483c61f07ce178433892b72565144e1e285130b1d2286946938125dd16fe2f0861f07ce156433888a10b7e21243ce8906936f163c39383c5076526ceaae82ff05d244f24d7c9af05ea0b7480649afa03a0ba488049ab85d20bd488149a597262e045bc853916f926862bb8571162926760c1899982fe00b24cac6ed0d620b5a4c9c4e70a0d25e621889ae92d700c46c649638b5616a40e794e492c312cc45e495f83a24f024aec3c7026607a24aad63306d10cde19b93dc92a3035c265494f8682155410181331c9637924a6c9812e0913a620c84e92b3d252699c846c928b1374b644943849e060c9f082a2926f0d5c9464935840604d4afd49318a92508a494c63f054d2496034806503d1248e0d281e89243028c0f4491f8dea0e14a1e491d8682059a1c1c66b0b1d003e00783829233003c4e54915801e2662488c00f1299) (ReplayFast.packedGroup 6 0x468a4e4c26101365204139801700c625944b1c2f52069241eae1809b0b96241c12b435384de0d4a4acc601045924260ad814903d1241e00b802d045a05fc165859c91db004402592e9045921b6137886c91cf25f40f448c7820600b22adc7750a7a1aac2ad486d84e6453a435c02d12ca03040d8479b82e61bcc65d467980ba4bca28ad31d2a890c16810901f20464064182901a80eb145416a813700e9198e2f7863b8efe174649d87268b9f129450345a9804a031c2cac933255915f62e982d48aaf0b2c12a802c89b30cac60541e3949229141968a5681f703ec0f144d7830a15aa268d4631349130615087bc889702f423780a70509110e4f58cdb096a522c4e4832d1389103e125862e87cf1c042b343e5804a24e41918399079f1d343ae866c816b04bc088408b816a0bd40454399826601d2164c1d1128d0a4677d8ab50a762f6a03ac075064617e430b40b5846a02d20fcc28506ba0a2207dc1f901f62dda0fcd76109562e1a0f1d69314a503ee2578b7c816b02d417f808a816b08cc045965d0bde02d4232846101f613ec27a819103c607e410e82850522281c30b95df12b217744f387810d450a4634b86790cfe185c29595df134a2aba10ec2092b3e18b499c94d90d3e4b54aa0861703b24a020fcc46108ca044c8448fab22ca460c02d85f50072179445f89af051a19fc99c90c483c7119427a819109f61184119965d0c1a17e429581e32b3e0a1475c89a52116464486382e70591078e02484f50c1a17442e685ef0106061476d86a281f746148cb8fb51216466407580e9832a1794b7040b58116597407480fb09f613d405a916522e246048bf917d007e156428780f909aa21b43f3918303ab09ccb8540b588ce02d48b1908703c645d48b98fa922f251f401f805b0bea065428780f90bca30c445f96e10fba0acc4318b5f0b7a135a05ac03f016a3ecc7d78fa71f5a3ec4a3e85e50a1e156410e8210816b09c4047803f016a462c8ca80f9032a0f8cb8e40b5811e00fc2f2861f18621f743f2882f0f7254e405a819522d642348c4805b0bea134207dd18522f6465c01f846728fa3ed48cc808f18620654a9140e9acba03a48bd9163210e45dc27d84f522ea28648b940e981165974148847703f203a427d84ef233203ec8c640e988ee03a40ea84f5232507e60fc9194852345b40fcc03f0cca23b20eac47701d2461c8c880fbab4e199441782730bca22ac95940e9894a07e2045d65d046a08cc04580e9073203ec0ea82912036408c81384fb079d0a4627e850109ee464c8b7918d22f60c148cb41d5873203ec23281d509fa14048c9916f23323ed4148919683ab3fa480c8f71204a409c61884fb09ea1f7481081d5203d0e66233846128fa0e6480d88c71ee10e6627e850109ee464c8b791991f6a46348bd91970a1e30c42ac821d943e1f7207dd01d0a024612074c08b046608d4b2e807101d20e6410e80fb203a42248b284f70bea46048be85bf230503ee233947d07ca3dc407d902487cb17a427e84f707ca462c8c88fb3232a45b433885590a1e00ec269886b04210f9607d8f851f4e3eb41f28fb081f7187c01d8c3116be1f743f287e10fd21ee445780fb11ce0acc8b594bd211908760f1917122c6421c80d84670bd2016c2fa84fd09ee3ea4a3e917922ea45cc01d8c310a1e19c445f87dd0fca1f8443187b9115e08721ccc46508c23eac80e908922ca20548c1803b186213f427b805b0bea17a445f87dd07ba45f414688630a1e19c486284d30aae567a0f1d18108c245da074c08b046608d4b2e80e907ce45dc2328399204645ac8468fb1232a13f461881e3231d075621481d487cf0f9c80d84652ca63dc4515902487cf13f427b840f0b26110c1f3842922e611947d684c12315110e8b1846503223e9c515916c881f45d423281911f5e28ac8c843e78852103c2329179210e199413983e71181103e21485e928fa103c7d9908f00762eac460440f8b2610a433284c112363e140ea88aa87cf20cc457891a81d30f9c0458233046a59742f480e9073219c481184fd22d6463c84684770852016c2fa91950c3e103a1ccd02309ee4622074c4a5011608cc11a965d01d203dc1e784f722ce0e648c341f98852164c0fc43cf894a408480c83998852164c23b81f98b5231fa07bc4fd09de407a074c08b046608d4b2e80e909fa3fa480c85f50b7e4092074c08b046608d4b2e855901d20c1484583e5232103a62f4916922da164c33282730e2a4acc2bc888d1165022e0fc84fd0a0213dc04580e905ee03da182c477094a258a07bd65d060a483491c92330b3603da182c305240648c491a84770852164c50643058ab20c1433282730bca4acc45588b5105e1f9ca9c800304210c16252920f079e48ea074c08b03f2140427e965d05ee03a4907922d2476173c91e84670a1e15644858fe7144a00ec047821108961f72074c4f70a02187c0749203241a47fc23389091f9503a627b850109fa0bbc0748003000a00ec18283990ab254e4425879d09aa143c91384671fc10e6627b85011fb6119c4f140e98c3e179413982110fba1f943f0882f08861ee4457808f16be03ec31d9539016a198c074839888870c1426c846713c6110c91344d99fc23f6c221c50f0ab2287a182d22b08ce3f92149c271120d022e17b808a8323098492e89df2645)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9c19a96a310d61d544bd8cec90d71dd429e858f0d4a491cb5b86d114e206f446488012c560b0c162836f14fd129e33586110c16009423183b50c5e17743e287672582255425343b58c22182c3aa897b197e0ed2276c0670992019c33582610c2a00346d7807907a2163c352951506ae0d7404d95c7137e1294bb3970106e22e3c29e84ed03560e949c98cfd136634644af8327248e5a8c50344ed8c2a5d9c5c787752e0214f4033866b04c200346d7807907a2163c352951506ba570c2e9809b2b8e119c25286d9250e004400a940f274e4c9c13988d51a3208dc0f589590b421b0444b84ed11965dcc28544a7a5820ed2033c6152ece5c04130800d0c1601e41b8949d0cda1d4c3c68781171e14f403390ef21ea129c68983b9035a069c68c895f064e0cd41d88955022a06e4b10886b0a16119424d88fb2c3a53c42b8968e90d715245b640678c2a182c3088261001a19b43c687812ece5c045c7853d0ea601e404d95c32a2a28acae385d306ae344c1dc86a313663464ba881df00f20984ae3802516da019c290811110d534664ae88d51a2b2c3411b4d1383f60ee2687c94b2659342e270852c9a0f012c0b34d0384c24f5cb2b4cd78eea1dac66b46f18de248ea680c5ed0e461c5a67ec5ed0f8a1a8a67dc09d094533d664986e499df402c67b84272aed2c362fe87ae95e72c341958af299db32fc1d8434b98ce315c62f8c3326e20d2c9d04a6387a2026c531863c99cf0f243dd865b07a218f2671c299046d33469b183b8965f33442bb8571165d09ce13996de8e0f1d743a786ec8e071c0c383898499bb579c3474cc98bf6532265fc3c50b1e2ab63398aac997709cc3184cb78c5e26025bcc00d00f22de43364cb588563d9a4d6c9ad196a3d142178f5e996b10cc21a91de98771d5461d4c9384e2244c21382731f9132368af8f27084e45b22d4d5c70b513056022814902b6131460a4c7bae025d9c29e8b8e98ef15dca474c058c56301261dc62f0d7d307638496b084c709cc13190c884af1b6404d839d04ad3056b5488ee980f4a7c9f24c0586be09620aec15d02ae06c25d5c45324f12e3eb7d82b52bf92e366288b858d22313a188cc3b062230525bcc781077129e69538a7896ef3c1c9474a7994f20aac5d74b6d9232107a59dd54b05ad2caea9981d12cf6172c3d74b258d7e163a583c75506b60c823f7c01b0fdd2c164ad8162960709841d74af18efe1eaa557c4ef0222262a0d7c1b9035d2ab638185dc8fdf00443f746bd9c4a1af42ee44d989b231c2549c1f5150b1ab41958bec94fb2b0c55e8a93150a4e8495188bc94eb447417490429483174c12e4a07952a2a3c5498a8d0ae25a82188cd4119310ae6340850a84df281c15c826f0d5a0cac93e831080ff039403f4a398efe238a507c32b065e283a515c35d034e0ed235fc6bf0d761772513c28b00e60f24127835d126607a2512c4cb29fa20522b6c1850ad9288606e8297099653f487746298c52163a506c86927c90adeba282b71419286612783ae942f10040164a159c4a4ce2509c7730eea325a15ccc17057229ca507ca7105723032506c2b9151d281e55082b91939280e1ae83ae90db21b45018f2d08463caa501c42b0862466a4f8ccdb056a27ae601832b189d279e4bd872c93c73c5c8a18427228927867678fa5084e3e9a1c0cb0b070230d24efc14502a207a24eec2a51316077c04f939f04b925fe7db80eb01ca3cc247ac77f0e511fbe00e897e8ec75cbc2538a888ebf07640e881b287c3026c316932329b2117a1ecc08b06a708cca27426f95460ae464f407984e609bc13190d104e23ef41a9826100f20f84a27875f2346119c04591bb07b23ce23afd095289e1d7c79c8427086210cc8d691bb238617ec20e94490a4e1f64008975309961b642d287628ebf0a2cb2e91ad297a35743f743e181360f2400b8297053223d479c83e12346119c1ec91ba87c317f404d8427086646b48e185270db6278203cc27304de098c86882711f7a0d4c14582610ebe513c84a807908ce468c1f08f3913c651248d694bd0fde1eb40c64079a89e46ec03c91a30116119479c91b301de277454b944913cd01e684a944f051617ac1f08f3900aa03bc03c43e1acba0f848d6475f87920a5c04d89df0ebe27864f0903493cf11dc8d649e3ae3e4b624f0c23105ea453a47ac04500c252040fd88f48ebf026c36d81a900d21d7a4efc0c7285a005481a91c905ea0ba48a795692221277696c92fd29f927260fd886892c7454417f90148d270f2414c85fd0d250b4616885dc920f27748de486da34e3cc4213919c8d27185c2cec6b30d1d05660ac814703d10d4e138827304c609bc1a9826121a2386c7de97192b86026c2e585c30c56095c3498617046a3ce4436970106624fdc3c793f9039a1b642ce801513a921b62e583d92376119c33591a30ce610cc21391c3235a1494262841887b310d421891c3234613f427d91c886a70d4c137886d046e09842fe827304e23ef479c95c30b86241c6c983d90f16185a483c2610136095cae187bd2e02241c8dd84670cd6468c3398433084e470c8d6852527c9241e218842b234646b4026806d120d21b61308353137e09bc436827329b61ef4b8096cf2e32570c2e589c908ce13148d19649235a10948e1815512c5272613991bb1392126c8d6808b0846) (ReplayFast.packedGroup 6 0x17f415280d5128d098e093820304c20034092802500f258a4ae385511a46077c49982a5010a095e1188166824f049403381270462513c512812504c200340938231054a03540ef81d1054201e4b4b80252b8e0cd4691826304ae0134557425784c20494006812704620a9406c944f264e019c19d823504ad098e1ab82d50ba657a212bc261099653f465d92d8824f0494033812704c6095c100812724ba049411b82970bfa019c03c826127ae289430b85ef04de289c091805084df0a5c1e4932304ba1cc40518a0c824f095c130800d024a019c03c81270466011415093d705d9049e11b85fd04c201e400681252c52571c99b8257274a08044af8025133e01340b081270546059c29a82130f0a2274033861704e2149c2f6835719de09ba138c261001a049403393d7144257a41514257824a019c12b827104c708cc131427184ae51f4033826112ae049411b821f141d098ea278a2484af019c15b826112ae003409280250156095c0388233008a0a94a2782a125b24f5c06484cb29fa56bc4ee8cdb27e9095e03c8261001a0494b1495c712be0a8c03382370bfa059c96c93d70c2e57a42f685ef06ae33bc2e3850a824b019c13087bd275a098403387bd2b02049413080670f7a0f0c03c800d04ae49744df820127ae340c512967b06ba128c43496ac84af019c4958261024a08d411987bd00f2011412b8263274a1d34475832b14f1049613080670f7a0cec092826100ce1ef41e18079040208dc92e81bd04a2051443783d706ba2c32128d33725d22c320dec20107864b3c97f8b0c824b019c13087bd0676019c13087bd004a01e410093a5046e17f447696a9133e025cae3895e80cf019c94d806704e2098430a860b0c2208cc11a8f93037a4a0406a81d100f25a5c00687ef004a0ed4092806704e209843058611046608d47c9928103be4aac03c9697004a02140aa863f07c209441ab85dd09ce04421f0cb0300f10ed6033827104664a0406a81d1046a0d2e0128946837b01e413092ab25020354a3c944f03be032400687ef07b20f2401283712786571c02280190c7e14d41da846927261294335858f037a0d2c9a386c1273e0b0c087850b0d1a0f8415a8c4b189e31246178ec125464b321f0caa115322a7428c8a868697098400682b8837b1a941ec826100f20034a2787ef004a4f0c00c83b508d2129429a80ab047201c41b883e1268e1b049cf810f0a161a341a58a7d087a1b3c1f288d12cbe5abc43a8aa9156606f4b41434b80f20dc415a834b03ea56bc0798c5b18c61efc41f88d8887b29f419783e5951e2a2454587752d3610140de843c87c30f64130800d07920ae21dac3e109ce4ce2138d3b704e10e0e3ba9343297d09c603383c904c21854006860b00f20f94138838304624974940969703a2035406c9479066a055c1da84ed004a01e4130866d0f0204941dc43b589f64e1c292438384e20f9403383b512be22941c143b580ce0f24012807904c205140a8925d046e088414b882d1406277a1c1c3e50c2a51f44f883e504c2185400686e5266e09c4012807907061dc433584fb270e0ed42924771a8fa20540778cda8707019c1308615001a257c15286e50792182c0128079122633d4218852727ca205499683830cd60ed2138c067004a09c43b882312502035406c895a8ee30f94130807900ce09c492e8025046e08840908a1912b50f9603383c904c2185400686110c1601e4b1495c704e20f94118833525560f443b8846709d91dc603c92ab07a2513c130800d004a19b43a6878107720ec412883570bba3044acf846909f613bc34543e580ce098403c8615001a58a4ae382710c16009411b895f266e087c9b783e508ce0134336833f133d0f9603c8261001a58a4ae380251a1e01e41e88261001a58a4ae383c907ca13b6335858f0573152436182ab8f8a0ae2138c16704624a040e881df1a45019e1308615001a4edc6f5826100ce13b492e89bf046a08cc30a827101161314237427184c231eca54925d28fa056c0aa814900f209c44378357268e0aaa276c771023e1dc40fd807904c2019c92e8c050dca4edcb808615001a182c63d94a909da052c0ab87fb09f64e1c960817b07611fee03c826124ba3014649827110de0e0c0bd8b6c84e309c468d44ed80ce1dc409084ec8ee3098430a800d1bd618549db97672e0209840068079171e23ec19383b9075e1e043b8866d0d4a129492387fb2d4e28c247dc0670c2a4edc63d94a900f2098492e8c052e0208dc2a493e519ea13ec292d2c107710e0e4898c93086214941c1881489db4cdc9c342abaece336c15a82ab2ef907f60fe95ec87cb09845bc406784c2185400686110c1601e40558067046608d402293b72d525d9c47d81ab010625541f2808b08ce11942768549093607945b643e584c201e40a4976711f606b40d59701008a5aa403880ab1a36305448487d707ca4e5c0648b8f2b5e11a44df8cdb04c5255603c81ad008a08d401280bb0b2923eeb80826100f20114b5480ab29021b6404b84ed21ea14f45c788d58f1a080cba744ed82aa24243a98d1b250e022a033d3b700cd129e31785dc80cf019c26484ed00ce119c30a97672e0202ac130800d00f22e3c29e90f5094e33a468d821310d7055c11b44a78a7a19ac25286110c1600941b884a7035606b40d38d1912be)) (q (ReplayFast.packedGroup 6 0x7406f838c8b331c8c2cc44098812466438c91949b37187c1074d9988463d4267dc09719f5363e77a828d1dfd36367a080e51f85362e17e91609b0f4a14b094be5ac362f945184d7d807a56124e2c9c5189509a60ef82689aef465c17f90229ae71bfc1d746b9804a550435c9338942b550c50a4d718aea3332664c6990d421772340ccc90bba26043404d6f9e520bfc7704d6b85ee0b7478a4d27a1fa0bac8b04a199a4e286478c4d69813a09343174d65818601426b0c6511315286e2f28a1b0421357e30f87b49abb48044104d5ba1ba08426acd63d22b5346e00e8d1a9a5f34bc8804d21aab23482545ca27076d1bf637e8a8a9aab14042384d518bf6128a482c20912091b6e104804b013636bc49986da9a9b07449944d4b8bf62db26a3c253054d351622c84a69223163c48886c29a37006c0c48924863f1afc18f443d8c4e18ac342427b84f610f468d4d3985fa452269ad19905fe0bac8129261220d34be17591849a5715d455d4d278866109478d4d259e4a1c547934d21a2960bf48c94d1f871a0b6268dcfa304fa453a4ccc75d28f50dae4b6849a86d30da41b5824f13312c7658e8c51072e2c0265dd4d919752c761c58389163934666288c4b0ae23122689d07105d244ea687c2fd2b55342e7cc82eb1f8d341e8f782eb2239340e8f082eb222d33d68f682eb223533be17e82e3223d33b6380856a99cf06ac0d381e898771d7461d4afd8b824d7a503c2d92e0621521c6c107140d0e061c6838115f9335e1d381b699a34e0494646e5af5619fc08581070dca0b5265dd621076532de006963c8c530a1414483a32a81189631286289643098459046a782061a9a65ad45b05b132860e884a2964b0f1c5924c93a3723f540c9906286c33f740c9906e85b70d84aad82da98f71eec99196ca9293172c2e1894898b7567c2384c378eba1d5c345896c964326fc92e44af964228f42578b32983325b42504c1592a60a92602d48512cd2eb635f89768fef23343fb9528965f164459741bd846606f2274c5cd09d1144e3c385128aaf08242ab486f885a4b12235c4c508d5032e0e880ca905b07ec41643b5876a21ba595c29716550fd62f283f4971f1dcca71498ba9f2262a4c4c5c3131123a601288e88583003416042bf801a0afa5bcc77319ad25160f892bc8e0b1c144a2494381aa250a5afc137273d2cde258937491c30034ab148d38262238209cc13911a51806109860096371614a204b0f8eba537a586c3bf1b4d2c0e13e8b5e92df082c4b74749801a1d2257ac2fb05fa409a168c09b04fe551c016817f82fe0b42557d51f04965c3a515ca2b23cd129e01284a68f4b027c05187a49457426c8ed82e721b125262e9894885db0bb4a754a25944a0e2c5154a8b91c613e42b34a7d8cd219ac1e6493986425c6c49c4a79850a516c12f4a71971a3124580945f18a1298eaa0828294570e5c5844a25966e0e246394977ae3625da510c3a3251a14124f5c9eb0652306250cc42d22a5283e8ae916b084e3c92506d1ed241a109c7b646818d0214ba1b7c24906dd28261d1825e86db093414242d1802e0b441b64a07821607a2501c6ab071d25a64b48b1a93e30b4c61b82d493bb2fdc5d68bf51a822eea4d0c76b0d221b2a188c31119350b4612582d106d504263b28108847708ec9ce499f8ba618ac1f0858e92e324b429744a79282129a4b4cafb163a350457a495999422c6c3e68c3e92ab24b4290806e92572d9c1978b80922725ec2c748fbad3217ec31a841891db45fc8b4915b084658f2452c42b22a51fbe5b388a50fdd1af635e858e91b31a4429e973d127921be43796bd16e9187630e82d2914b0e24569486f87160e2456e486b8eaa32da2d4c86b0b5210d421591a890d73cc48db842d234d205629a92df13491fee4ae960f268d134629a84d08f871f0c1dc460199d218023f7cb672d462df2339c5cb0ba61b0c339447d88fa268458e8573192909e60c2856884d3075c054893884cf09a413c82671f1d1c7e3b7871e8f7f0b5cb1a46b98d7232fa3b8c1391a1504264b8802d021225a2398c6b30a251b961e281e8884301ac09a84208b9f341c4ba45a99e5a10a479a4527925a24e41f04525926600b407f81648a33146490384351e9d14662148cb489db3b3c13e8f26887b09e47d9427b84f609f47d143e58a9253721f0c5f90d850ed61c38393072a2c3a176c2f514110ade219842d2bfd09ce4d98cf7086655da138c5290a0909be35f93ae84c704841dc400f8786003c3e2850a824f0554435412583be08c415240798bf21524361406781465a52006c26100ce0494006958125b2049c03c854d0aaa289406e944f24b208cca4b873108c233d203cc12724ba09840069581068204941e4807904c6196ca278233122a4bfc240938719a1098e093800d2b02019c03c8261144a080c755811f0771049e0068341024a0f24033807904c2049c6738555099653f487783d114c618f411b969705362422093c26100f20494006834100ce560496c82630466088448e95c7035a026cb1481270f7658441394263846e5a2402285a8824f0984006812508ce013423286d9093e173c877400d824e1544130812704060034092802504c608c415281df01aa03644ad8d2284c7098c0338261024e4eb44ab8203024a52a4a3e86c7121617b400680250c2e) (q (ReplayFast.packedGroup 6 0x80ca6e841a9d6f1dd475b4eed89fa11c25ccc42723f50d867768b9906c13bb68188fb9032a470275bc7791741303e13f8c0e96c32e0c5aa8d4116c10c262ac8308998b0d5c4ec49ed8bca27b46184afb9d6e0e2457d42b7856e331247ac6ff11e9301614c8c04914b3bb445282f71ad60b74218911e914b066c45282eb084643fa776d4891a5d3b262f592f09d7b081c036802c9d1f00c403b47af842633a497493370f5d35ce3938d730e5d14ce4c085328d0719fc74743db816655cc08b433386664d1c475874d0d061fec1ed4eb7af862c02759c2e305fa3c521c9c3932e6a2b4a757d50d07e13ab634e872e87270e1c1c98b009d530ca41978c2c99e3152409a8164914b229478c4cc59e2238d466282eb084a33c262dc92b0fdd175e2eb94d698575504238456389ca316a068c10d014a158c0684c259266256c0b248f7a9b223da57bcaf706523e2a57bcc2b15ee15d46124c0986563022753cf1305d63dba662cf0d05d63d422bed45b0afa29e25cac3b9075e1bfc9b142db83d20e3416d4b298772516c1d94ad595aa2e52593c47d166252ac29d8cc5164e32e2589cb290a7a14e45894c87801a2692594d4432b6e15cc5944b13962615cc643493f8d5a24fa751c1df022226ea707ce0f15853a7e65f88549d371dbc2d04e97951a2a3c2b88a9498ef31dcbcb4a5194a228b2728c02309c225c20d7d465035d38be00696fe9c271d2470987bc9c07087ca2748a7914e295a677ccef1c0531663a487bd0792163a453c00d289a2e82256c4ad18b212e445349d59ca22752528ca4514a2294c5278b0d14ad38965288a530ae22962652c5810b0a161c65248c39ec203947ec46b3931a1acc461417f804605fc12f4da19eca03947ee4d9181ca3de26c5ce971c49351e79b80e51f751e963d2895a9a1f0b2c7174d0185ba450a398c2ef1b15183e307873084a308cc128428793020a1a66bd49312c530560628cd685b7028c16d4b65804a3052235c02508d50dee1bd8b64965703546a3498983b22caa313c02513110a6e313829a8acb02942b248c78416231a15cc74d057108762f6821c8e1f1dac38742d184120b4203ac67f00e927a601289e892ab00444aa4693840e1a4a435c75d10d5267e313899e8e631e1c3984cd98e4a3402128cda104a1003e3c7800e8f3715d43cd4b1b877e2c6a46cc32f11b10e0e29e8382973f0bdc8a14b95973e2e542ba8ad6967b01b411b4b35a89e1ef2598ccd9166a2cf42b88b3096eb2dd4b2a8ba29873258c930924e946b53a49bb8a5309622e1a257c00d16a229641598ba2847f12bc68784b9047d0e5674c8199032e3dc211fc4af146a343a046c08d1b224c4c11f437b870e0dec1ca8c3899b333642bb857319a5324e0068acd05662b621f7c3ef19253a6680a914d032a3e8a74bc0ef01d63b6274acad115b20aec51644c18e921302748ca5317360aec5b74e8f85ae0b54085932485370a6cb3d4977843e18d2115d48504561d744bb4a7f856629fa57ad63d22c1258e7448af512c534e669c82f72ced34e669c96769d1b07d4b774e8985ea0bbc17b9036845308a403746678ee6199a4ecc38d05a5203640689d89d0f228428345af893612743a785ae93b327648184e83a4f2127432b841e8d131a240878e729d0355dca6189b29cf30aecbc14dc19b822c72739c9bb12da49e2737d60f036138be92b802c87df38bc1f74e6d855a49e2607d3ab0765105e607813d082e2eaa733c2ad094135c61108d7092cf08844b34e6392ce08b2730c5a30f2539664dd84a09cab40a417f91a49ca72bf4b244e51878a0b4a727c2451c552eae01689bb175512b62568a908bff17fca9544bb937612ec24e4e4b87aa1e4a724cf111c87446421391229593387c3034a1d943a2b2270fc7bb1c3d38fe92c80d901ba106a71ec8e9275638aa70fce1f2d321704b634e3981ce1aa271acf4705d63c2a2d7c1d10b5d38ce4c094629c6307442d644ad895a2a3a717c19703323de26e1d63d01e918766e1802c853b553447e829d0c3938ae31f829e9ae30a644b34cd99ae23362714c1f10b4138967ea80e51eb92c1610185511609167610482230532167205cc0b9017e00b2711c0b9017e07ec4b289ce9c3f1eecb4c88e924de0a7a0dac2a111d20a7c3ae87570c7e040c0da4aff8c7e0a8a544c433085a4452163c3c3078a08ee1638aff047512b625684b91511386e92d81b90a0938566658c6705762aea453c4b118ad190e32188a69c1f15dc56549bb81ae26ea706c06509412bee1b98afa946b12b451a4e0985f60bf48224e03a2160bac8d2436583d20d9468f4e0185a623f416a838d09265c0a35ec74d0d7937f60be85688d7b1d543ae86bc9bf758f488f4df59bea0bf4171913c9beb4714175910e9a1f12bc51d84b1163d241e68789069be704840b34def8efa0fda6f3cf1701ca3e8a6f1c7752cb237863ba86c89bbf4a342854dd58a9237526eec93b0e51375626288209847308c1948c629ba724640f4858901ae00b226cc4d906520cbc614497f92fe03ac0778ed09b9f0034b7e4dc78f02279a6e1c93300dd1afe35f88ea9b83289425a8be49243027c4904dbd802a59b26ddc0c1017624ca6dcc1451b6f1f5ca164855820621526d9d29d1f5d36be0f9977a93cf00944f34dad8e9219b26c3cd870cd9369e4bd92c09b4b) (ReplayFast.packedGroup 6 0x4902511cc4b09723132504c28914120a1232bc657272906360c68f89208927ce13e9560831b0634230905d20ee41e42338f83144627b20c6d0671fd23bcc0c682311fee00340778a23012106367b48fe920ce06344af85ef0aa2154cb3494fc831b3da42f78fe902ce08c47fb8ef320ce41cc21a939b031a1e9c3ef89f31f061194a7994fd123a27e24f9cc3120f127b60478c3113e6187c13e8add0aea27b27b4cfe91de63fbc7c180e5006200347b490789fe3015c2168f149fdf3fa4779800d144600d410887e1115e41e432f8fef256641727f7cfef08ca41127f7cfe91de60034511803504221f8445790790cbe25e4959906708c641727f4d0791fd2411447087e51056010c46b4fe99fd2419c0458233046a513c7fb9027001a41e451182e71fde400c781896305ba3e0c1e8827f06ae54527f7c7e1115e00342f2866505ce4acc31b900320ba186422989bf08ca29e47ec4fe99f124114233808b08c23e0c83c847520ba3f762249687109d3f6e262808a9fb30b741e84fcb866a0b5238fc6f30ae21c7a7e4c1d903a206c27e3c7431bc53e1e49685329ed71d5cb1096129e0b2cbc7c34dc3a6de182c1164d51a3d63dac213920a9a574394782842721b5321e5cd927f14a52c2e2bb8d2a946330dc25149f9ace6354430b40278866178c01346fb8caa1bea4ebcc3b275d1efe5858e791461183e231862e8a73308455a85391df50b1e16380f5801a03d2163c7bf02ae1d4c0e985ad13ae183c10a81e10eb61d943a981db0ec20f0c27b852f0e4e15ac09082c7136e2c9c70b49d786821efe30787bf09fa27e23dfc7bf03c21d841e483c309fa13dc10a852f05211efe3b28753001a19b423380f48c1f1efc3078ce90426543a3dfc1d30ea616b40f0876109f214bc3df89d70c2a1d6c3a98761078631624ebcc870429183e3df81e10ea6074c3b081570dc613e410a852f0b5a00345c9860e8f7f098428080f48c1f14046e14409881245448a68715229d144e2ee82a7844e1afa0a3c1fb0aa6048469181210aa624742a981211f8e04bc0ef8fc903f650740a3823309021c1c4eb839d074a183c15387bf0d62144a307c0850aa604847e4814713ae3f1c1ce870703be07ec0128933144e095430787bc93af051c0128dbb13ad3f2609081fb0aa61b8c0b2802512953f1e0fd802507424d7499e80bf12652b6e04f8ada9c474e6409881fb004a388c9ae4759804a1d644ba4fc5a4b6265214dc49b05361272289c0250e92144c3de4f099e520bac7844fb7933a4c927d5d41311b93836b9689a48d7b4f94a4b8e0c8a571af42954fa783a2077c0b24fa18242252c9cc4f97801a03ea7cac00d1b9e38bc29e958e9ef31d244c54f51a8063bea134c26918760c8a78ac00d00f537c62fd89a38bda54821e8c3d12106268c78a8f79226e0f448418df1004a3d4488f85ef09fa022c587914105ce42f47c980630f493e4e0128e669ea33c5465b8f79226e10bc7a84f15a0263e4c78a47a3807e1e8c4fe4f1587a2420c4d1cf151ef244dc077800d134645027c9c23505ea44227c2c00d01de3e127c7c4752b4d3e2e2f2800d0a2e23827bccf79223e3e2600695609ef3003423384611f424504897913f1862179430f808f15ba1f744f6882f29450f461e88fa104663de478a4dfb88624ac21e8cf8b1f1e0f448938057228200342f2807b01de44dc2338dfa87a301b47c485fd001a37c4b4c841f04620f427c7c2311f1e449c03685fd083e5a647c4800d1be20f46884929f0c0e2b2406e865b07a2026c13f8f932b8e404a7c9d29f00e2044c0b39337026a18f40f4820116b93e3e213842b223e119c89b4f8b84663c527c4c231249d36e60a88db89f0b10ac03d4f7d8f724aea7bcd14101ca003401a8f6998621f943d687b92a313d460aa913c9d1f03947474f4f832a2b72052c0a5121136de0d6814f028636da37dc6fb2779377600b877f0c1a184c6ee4119823258fa72ac3ad28a51a5634a898482531d340944e099c1239520bbc1d902ee269a6adc5e51ab539be73781b680cf57a40334f498e4e1be637d86f91309019e03381b09d2b130cacf4bb197620ff26ebc8fb1bad2b7601d952d1e050d261a483f495b751e414d858e95b3425c175907e84cf099c569472b8ea61d6c3954ad7823e132a569c1b706c21b42568c1b929b251ca567c95b27352b36a279448952718543de4a2d9a3e0b64011805c8da328b45498ad1159e185456d86d115a623545664a93adb22b4c54993ad15ad2a4e7a48a928da328b429a855115a62b5c25a86d0959f0aec56c4acd95ae3d3c549c53d0da32a4c56c93b715a222f444b88cb0efa28b41578acd0c2a2b6c9db8ad101262b3cb3086a5065e1b42549c65f1d2a5be47a88adb145a07d441d889f103e2b745498acf127a2b4444e8a2d0cbe324a549cadd1ea22b6c5498a2c9ea3560451682bb15a13d3e56b8f4995a612d45164a4185a60b540118a40848318841204f3d8bd217ac8b04c0f981e0ee2796c285222609241d940f5aac203d2786d56122b539d62fd8e74933713744cd85ad0eaa4272783c58f062e23f2781c03b042139a601a8e6891cb097412d863f11c938363038e0d04593bfe5bf8a4b09722df202ec05d01bd27364e68bd49d47076475143bb877e0eec6014ef9963228cc15d8b009deb4c1c1018919098e)))) (q (q (ReplayFast.packedGroup 6 0x3fac3ee87f3105e39f422486428ec340d461887e50f7240d43b0902d04fa4aec003803b01ce1eb403b4761a0661d4c81490350f061184815475b89f6059a3a9c8e10fca20ac02188d720691cae21397b08c873fe44df902a88230014208421b9dfe086c52a45759ee60bd47d143c981ea3e0a1e3c08302c10f161218e3c8787193c20796ec878315d43798819116e4c821b3c3c10c850b1e121836703b23eaa10ac04d08ca3af424e41e5844238aa0f0c6e32f45076e04581d388c2128a0aec4a1011503d607a81e5046a17bc19383c5078e0f241e1834103a613f427d95370aa202fc0ae8efb25ce185c16a85fb13365d420aec1e501ea00343ad87650ea6076c3b083c30cda4b04233815d136e1cac1448ad483a707941a080f5046a00340f0875b0eca1d4c0e9876107860854a4d8163058e13dc280852f0b5a26dc14489a483cb03d40f0875303a61d84a8981e4933703d425283c707860f2463c86ad0f7a1d6c3a981db26d64e2405f8c210ac214f45f682152f6e28720f2c0f50bde33a4109876503ca1d4c11b808b1ed219b4b34498d81060214016419383261b42395c3c507861cac11d8e1692ab03142394411aa7a10423d4d561205101fe03f87a912d506664c089708327064c81a8f81033241d208bd641022d24f6335866919f9248e02b85f52b19065e07788c28327248c0cb81931fc5248e7de8195238d228e26484728e671cccb6a48a18cfe082c2f686e1108724343514837835e228200fc01b003d200600b8fb68f0717944f6477d83ca2b6a3a8c2c71b711cb61638db68667080419946cb802a39421b2c75b06c9176e16385da8d130f2c05f46878f06238a08cc12f02310dbe2a2899a8307060c1b746498caa2caa2cec04b018e06a416389228ac307dc74642b98aa60ae2168c2d12b8501d62f680748977011425d44978792167200fc01f12a90a76aa7829c88d7082c34443658d0e0d92207c5fb1ab90da600b836886ff58f47d242f3931a4d8a0e1c8fb28c902fe36580be81e30e8c4f340bf81e214d45c2931517b64c0c5e18a87004a37ac62581f5017e31443c095f5250e12944bd8c451d82224c4288c5d038659446f141c38d4a1aac356858f106e33a205fc02517b6373c5c29303262a03c429a8a871bd6312c0fa8bc315ba0bcc386840f160202fc4f58c030d5a2a14b4884a506fe2714237846b11a2070c2208c491a32210c2b0440f8d2225141cb972928790bce6f58add1896031458082f318a22e3458e85772e562512179c7812bea118c308860b12f61cb4960827f0d32129a078cb8517b603c44e88c4a81e32f6c6e793150eea2a1c0fa80f11786009417989eb1806103c3568c510f024a1c62286110c1625ec32482cf139a0a1c396870506e20e8c624957b185d0bce5ed8dcf262a1dd454381f501e24c0c01283c7066a125c62887811caa4a1c58088fb12f651942c789cd2f121a941678de305f21a3417983f711c6312224bca8703ea164407893150e1a1a4405f8b1d160229c42bb93eb112a22dc990873b1bc624c4bc440f1a62a2f6c9818a87004a129407880eb2bea31445c68751081e1dac4e280bf066a2c74580879b18925274b5a844f0196125a207cb85262a2f6c98186cb0ea2373c0128c031a8230bc400812d139a1b4c3be84a5138a157c3a58fe908a2103a3bec6cb170a1d4462593151806200409689cd1a8230bc386877d1b9d20063658b85262a300c6a08c2f13d62a1c3a88c4b03ea1c345c68bdb26062f0c6e7837f164627343becdf714e205ec9c4437f98961ab43b78581078212944e2949d2876268462488c90de620041bf88a28ea327445ed46cb97b63fcc5ed8b8526064c5419786cb0efa2a8c1c58691127a23e49ed881b1032273454d88cb116e13743a888572b7e129429a83cf26191d4626e93150b2215dca6c8a331502588c6a0874b0ea229ca3bec6cb065e07dc6e78bdb004a57d472a84a5146618443058389059e215c4e68573050e1c1454d46cb865e07dc6e78bdb004a0abc3658bdf2bea39542528ae30c22182c1c482cf10ae27342b982870e0a2f5a365c2af065e1df4348893d11f24f6c40d881d139a2f5c465889b0d222f6c608853528462ea435686ca98235c847608ae3094a5274b114b858c2a2f6a4bec32914e502fe3868b8512fa0dc43a880bf268125f66e7897d0dea30bc1d080bf0ea125f698a8c4b1ffa2a1c0fa8bc30ed61c345ed94611a3211ac62287510c9221cc3a58441272502fe92a82cb059a373c0128fef017e343a3a8c70d262a2f6c98180251fee2a1c6258b8d03ea25f46088371268205ec3a8855f094a2c8c4e686c10c22182c65f497d864e04cc6e78025293e020c042897d271130465438c4b03ea1c3498a8c111a325a3c7fed78903f60cd40908cf098232a1c62581f5262a2f6c0128c110abe1294591893113993fde98a97af1fee0cbc34888f927b627344988a9a9fef0abc197869111f24f6c4e6893117ad3fd62a889469fe72744bd74fef844a1d34abe4fe98c22182c2ee40bf817e32d27c1c92104b53da62f78fdb011611844fc425984b2097409289209de71e3c6d6410980ba042274cd2530bba089c16b4395872a3a647d881932045180e297852d0c061072441d7bd1106325a4e3c1fb138d2b7656e87750eee312a56ecc990efa313a017c02f018e) (q (ReplayFast.packedGroup 6 0xbac70c8de9251a24dc1a193171b91106e052841b0a421184390811311111c8620d852108c21c8427b8d6c91130bfc6b64721883600ac05287211ce24a4c43388891c2239ea390c4610a4302940158521083638b401580ab014a161c2c28e410e2a384444588b12a4a36fc3908e950d0e113c26e8ca88e431c842278bb989ba3292390c0a70c5a160c2c2858126ca32e4667933f287d148671b8e9d1c81106e052802b0b0e1124425888b1c2239042c384491096222c708879d25263a8417f84f71afd08662c385850431075604785870b06580c390402b8056391c2308e7f011e00ac72380a50b0e160c223884b0f3a222c9498ea509ee36143908ebe805702942f3803d08363ad40ea8e7f005639945a085211a223a94219933a805702942c28581084a53dc01545218b0e160c5a085fb0912344420c843309ba31f220dc0a50bce2ee47328d171d4a03440ea8e7e81a31484244841b194a03442d289189a2f0294949879d1052216a5dcc0a50b06160475f885b104620a43cb888b04d615ec688819528b1213eae5840c8e43160c2c096248db3160c2c08bb910b507564278cde814b3b1c0528e4d03aa27cc6a4426b8b0e161402b84270819075639081d50fba20bc41286d883ab09ac01a81d49a2b003410840a5814a3524233872084d709ac68b484f905e208cb1d426b909e39341358d490e4216142c08471168239ac68a8ebb1bda1094a7b4d1582be055470582f50319213e1358d49014b1c842308e850f063b0a050c0a1014909ae390826b08ce3932135c72104d61b662318e8484d7011413585870b06187c222884f0fce558a135c7210b0e160c2c0826104d6118c6e88e850db2187c0c58ec32be6111216dc069044a0b6a489c0571f090dfe489837f0df20394b1e915f22a617947f846f9ac7a3c6231fd39b0941091637c828483d3009431f824503d1344e01280850106239a0f4c93303d12b4e0f6879a8f474c0c336455d80c639621c6c38d0059149e3d18527046a14042f786e304625cb42ae846f0e462d1439286690f2a00943e28cc9094e1864569800d0cbe49043868d13276e4e6c9408f9495a70d5c66247a38a4e140437185ef2e5a11842ae8b450e4a36b22aed405001a371c56986170bf61342293cd15004a1e0432f82350a02490413085ef0dc608c43869287050a0a2439184f50f2a03c42008699138a332410e8619049a149c19a83e10c06014c6ad8d190aba3e7c8088f1301ca1e8a2aec2e91f0241d42ae906a9a33416c174912c9a27356c6894d158dc62d1414443958bca4e2c108427b84f60e543684d0f8e920a8c3de4cfd868a063417483d0868b0bac1a24ce98da207bc0f68a4899cf00946de959d08ce2eac20e4cdd9b8a18e212cc6572a565bb207ac0f504b124f607a893c82b303d40ac48a181ea22823acc0f50eb127be07a89ee814b03d4052492181ea2482295c0f50a5528b607a8a2c99b303d477a4cc581ea3c1a65fc0f51989317607a8cdc982303d468a49d981ea27625f6c0f51d3d0b6e07a82da8f4b03d43d24bdb81ea380242ac0f510a91a0607a86808b3303d42cc4bd781ea374a488c0f512212f4e07a8d4a970b03d468d490581ea241221ec0f508790e3607a838c96db03d4673462581ea18924cfc0f5133d149607a8524968b03d466c4b2b81ea2db2155c0f505550ae607a82b893bf03d44ef490981ea24224e4c0f51391272e07a89ca924b03d4492458981ea162248cc0f51231245607a8914921b03d448648fd81ea23f2477c0f511dd18f607a863c8e2f03d438b47d781ea1f5a3e2c0f50f8921a607a88688ecf03d43b3405f81ea017a36bc0f50dad1a3e07a868e8d0b03d434240ff81ea03fa2c7c0f50b1d07a607a81e8960315247d04af1a8fe13745e949c581ea009496086d719911d8e578876313892bc64e284b52e5d0a6607a829912292b7617a9008955b0bdc0c64a0781ea281c0118da491e300345a28a4b05662dfa37cc0f51242097a1b2d45d16c90bce1798d3b0c2a2ab219cc55727e10bceac0813306720bcc0a38b0707721d2457842f3826637949a9802507620ebc0fd836503b2019437c80f50efe1adc01287ab0c021b9c39382f30ca623bc478436581ea1dfc68f83652dcd2b6e1dc814707612ab69b987bc93eb113cb6549ed8eaa2ab24f3c0130046259a4dbc013136d27461d0824305050a6e1d082c683432254970889310160a6c0d049cd8c2627d2473c0f503f6239a4dbc0231c9d26be07a8167010a14924cdc2031fe9259e4b3898a92770bb46ca89ae8a3f15dc28f4913801a3562470c0f50f02244a421c015059624e214dd36727bd099e13384fb2bbe13d430a829b134a0f3cac4429b85364972133c0f5079e009430586150bde210c14d84fb293a140433f869904ce3bccb1a429b879e13ec27a802508de0a6ca6c93228537100423780a72b3e26fc4b88e3f053503c607a860b004a045433f893b0f0225040788f068f2b03d43ca476588c6129a14dd497137e0a6a3b0c2831f2d1d4e9f281391d79190e3a990290c86119c81690350bca003433287611dc600d410887e1115e1194959902a8ec31d4c814864308ce40b481a8665001a1794045823508ea119480a903320564acc74488ab09ea20bcad3902e8c871d4c81490351ee61d84771808b08ea0a2411983d91862) (ReplayFast.packedGroup 6 0xac2c385830b0a582426a84d3001600242de85bb082620cc424844d0082140444487f0808300dc01ecd6308ce1fe2002c5870b061614020842501a213542698005007903462c3858510ca1e743cc8829081610342d995ca80830104411879710c609ac10c960901a101062c185850082135426980050b6e0ff2020c8650f3209ac10c804101a3023410c80d1046605546a740d184d6339427f802a808321943cc821904d60104675823105ea33ca020c04110ca1e6410c823311ae36aa046cd090466368a01ec0090b6e133c2064037811a00dc01e836f011a105426484c3006e1e442c385850a4100f620a808d0992130c01b87910b0e160c62a8cad05762a9a01bc03703aa160c2c081c7007a07040ca857b110e222c43188292c124c2429f84151cca034475241c1811a105429f845b1ace12242a28820807b00dc0ea845b007a361498481c1104500f601b81d5007a161c2c185850b0206542bd8887111e222c3cb87c9105258ec2d995cd0825071e22d8d7f03aa00dc01584f11d4258243ce882926123afa0e0c79704d6086467282331a9d02362c185810382023459681d5006e2aec05795608383071c32f808d08b610540ea80370b0e160c2c28581098a2c7c55480af038209dc9848d7d104616f443184d31aea06547504277838e10542628bb88383116c0e08036838f105429f844f099507066c281951d7d023620a8579004a116c0ea83f3005658542388489098e114404684db0a6102362c184150af216042278abb098a332c263848d08b606dc1b8818b006e075401e802b0d1a07043a387450e7e071c39c8535139205ec6218547199a1b2446488cf101622ec1aa8667056609dc310808c8af3160c2c085871956116cb46453f9c8a075222dc45b1aaa00aa26dc5ed1301116e20a802b09f213fc22d853f09b6122448b44db882a00ac27c84ff08b614fc26593d326d50dbe1b7874d09b514fe2638791082a161c2c284c30a43329c55282bb18a5131e2c185850b0232942278cb888b71054263845b0a42113c652452189921052263c4150992009401584ff09f210542c385830b02131465587050bda260c2fd852a88b7161c2c185850b0232e42638ca2889300acad9925b0b0e160c2c2858109f213fca6c928f1972130c651441583aa0fcc23941d5805610540ea8501006e11843fc87ed032a19da0eac415006e075401585011ada39ec0ca800d0b0616042248cff01ca02ccabf87b6889300ac2808d6d046a0bd46ff41d5805614040ea845b1b090756015858709ea0754750960910ce21242248ebe882b00dc20a84711c8e30c43ee87e50f2e1eb42bc4415806e1054290879d08e21fc47498e27046633e4216853f1c7514863f185208af31fc46cb82191c4e39d45a080531d1e33e229fc02b09fe13c46b196091c6d136e3a58af088b7161c7ee41ff82fa07fc0d8441589b610546b1803708b62114720445b8faa136c2c3858308b607fc0d8817d0af1116e26d85830b025a3464744158faa136c01585870b0616142c085f10a7e118441c8c8f18fe32244f2867b02fa116c4b681b1082a328241cc53f03fe06c40be85870b0615e62618c7c8a7f00dc230802b0be2160c2c28581107235fc6b684fb09ea337c6bd8d7510961e7443f888b09a614fc2bc866f2b9d20e6230802b09ea20e40ca8ea11cf64a2cb0447d589b61f543f84845832a20e62c385830b022c4458b94d316291f563ea865d106b13ec01547d58ff200ac43e86d88cef1f5444386768fab00ac43196090db313d43e544db8056136c28087f089b700dc01584db0a0200dc2c3847109122a5c0728b4119f1136e01584db0a02389a33bc5830b0215ea26dc0a509b620e43f385219862391a26dc2190a42365c20dc23319f10296280802a806f00ac0528d1d006e140469440378836161c2c28581006e34b421287210a8216cc65e8878806f106c2c28581006e150443f88292c6100de20d843319c2010c01b40fd8cee03f426d441b9a7a00ac05284ff1a3902966a180a51a52010401585850b02235c411882910c621fcb048d3709e234f42a080a51a520104219842519c200dc69640a5805613d469b960910ce21240528d31104a350a052c4610fa900de3ea8b411a621b646a1402b805620d469f802b106a350c01b841b014a36242308d30906b00dc233841a8e3316142c0842d106a14862c385852b7102564128e2c806f22c42908037109e2ec4052841b08c60bdc04a8ebf0db239ea04ac0a50bce0ff4414888b104620bc2c18581108a15e473f8e070e32025470e8dcd04fe1cb25d8c8b10a4200dc05282ff014a35fc4228d849163106c01588b10149148620d802b014a1484458cd291c8e39046c4888988c638b2290c8b10836148475f80430db22222290c0a505fe02942908d851a22054c17b8e068a43148405248b18086213a444c4631cf521162f38844909f02942f3802b1a8634fc422cbb11c211c862c385850b0210942a0887910fe1e5c414884e8db32114412441b814a1f443f6841b0fe21486708888b1052355a20dc02b0faa1fb43e880a508ca36243e7402b805602943e887ed08360bfc3fc441b88361f2c38a86d909ee1fc220dce9d0fd900ae052802b0bc2106c01e8d5307fa20a44458e111d42106c052802b007a17841fe88291116384441187f305fa))) (q (ReplayFast.packedGroup 6 0x496c6ca82d715a20e8c1ab839f0046122c03c83a5091a131468743a588e2008c245845f0b960ae21b3c627140d09ae62f978918c5099e8c791911f5e1e0c8ba421b84d619fc10d85f10e4a1c8c105894100f20b5418d820b128233142af8fdb046d086e10d82cb04d619fc2f8820b128201e40878107003a0d5c39287230d3a13ec3ca800507c2099c253426b8be21c94391826a86ab2604133c4510c05086e1aa867f0be2082c133896d052a086a133c21b0cfe0b5c1ab85f10416099a1aac21b0cfe0b5c1ab85f104162504133c07908c230ea10dc3a3026e099c09b867f08de0d54b078367043613d476d43678cfe0b5c1d1839f06ae01e418d840112521ef21aac7250e461e5433f85f1026e082c2ee835508b211ba1aac20b0cfe1c8c2f8835706aa177422c862f12da0a521aacd450bb90c2ea4c832f095904de09b835706161c94391867f04161a844a087950eca19b2185c067026e0e8c6de867f05ae0e7c392872306160c6c62c430b87460e7c1ab84c0853b1c94391820b0c020c6c3128cc8852b5cb42654277924e0c8a09bc0670cfe0b6413b84631b7a09fc3928723026e1a843ca84a6826f019c33f82d904ee118c6de827f05aa04dc00e960f0e4a1c8c10585ed0f2a30ec2ee80790df625b44778203099509de033867f05b236f413f82d52b66082c13b85f108ca30ecabe833504661d6a13bc67f05b211a439296bf0046361c39287230d4209ae34e8716845325b42288b24843719fc105848b2c2617c44b641d596d62dbc5b98a4906162dc2039c28b00e6254a0e5d33326621d7c689400180020d9a0e3c0010e1d06b6000881282f30004a81417780021f4a05ac0010395029600088a880f31c94391858e80cf071c0528341066a086c0bb81ad00ce1c8c39281fb0f8a163c05a80791a4502d61a08335026a0f82052c21b02ee069c0d680670e461c941d28e5503f60094052858f016a2db44ae886902f2026c04e862f0bf200120bcc1310e461c942c787c5135e16641f040b58e461c942c787c5004a1c340ef809712be05941e3808509f616640168179016a0a842fc8005168a4c8c30c84f10cbe00340ea80032ac200fc8209043207a40e42ac8cdc83ab0e54ab0904303670bd48af40b58c02087c361829d0a4602d20bcc3c70e4a075447740a5843605dc0d381ad00ce07ec05281df02ca0f1c27d817911de124c24c41798ca217da052c21b014a05de090875f2662344c9998341280a05dc36b93d682ef07ec3af93311a2606cc033821b004a3324060817902ed086e090821901fa057c0fd81b102f2076403381b70e461c941a083352c2a5a34012869907ca13ec02889c704360f3448882290571086e27d96f483ab4a1c5a241c79caa1d22033c29500cd0256463893880cf019c97d80950f790346090821880cf395404a81c703aa0344012811f2bce019c3dd82a1054608840ef882d099653f449d4067804a071c078872f03f604849eb8066838f07ec012817b280e0e9412781c7036653044b2421983f606c4b0a81d91a264cda0ead33f2cc1071e37f95c881e31dfc7a440d1838e03c41d680d1024207ec0d882312d2d071e04a80f1075a4bec3de413d84363bfc25a84b7173503f6b0a81fb02c606c40ec8d1281e35144068c34102424bec04a872f075a0e94af380d1251a1ef428583ff04624b9c9eb836481a3034439783ad012a048497d811f001a1ef406e8a3509965802068c72f014b00946dd8b6c812b00946d3408da32e0bac882403d89ee13f497f856a805700343684009801a25aa002c5ed0f8a1772000c02b0bda00042fd8f89001213ec37087f10c2e034400240378bf604f441040058cd6009400085fb005617b401b85870b06160423184c9250e0f9c65540018002001472f802b007a13c472b403d8002001472f86df006e119c713802b1aae208c431960909fe359a005cc071591002600280370cba119c71d40059f12000401b800b007a00240028cf905ea08d46fc4005801200ac2f680710fe200f408985352736059c3718005046233649db92811f2a03c41748dda801300f401b8467006e1fb42c3846500121f443e7964f2b4d00f601b8f89007a3e2401580a509f21fc471b809510961e7407e84491bb5002e71384670dbd00162f68da88003001400581c7000238ec04a88470f3208646cb87190835000601b81c708c600140008833109202342128eb5104a39da046c7971046023441988490b0e160c68685b5088902361fc8e7e800300dc0e38463000a161c2c1858504d608640468425081a102c00380010b660fec411882f088e33fc1198d9c838f001400587f10cba1f442f18720808300d41084005805613c40e380410016001401b8e37084e34141198ea51b3e08644198849104a07520e3c00501a2010401b81c703ab118c73841c7800a03440058e371d4a161c2c285e3104a3434417840d1046572a04ac03708c6025472341c1812e026448440d189e200aa020c02b000a13c43e5400b800a0026015803708ce1b62002c0370012001400584670cb9002e41a8005801200140158e3b001613fc6b1400b800a582443287990432365c11882f51bf1002600285850b020024432879910f608640208d9700161502020c03708ce00244338849006e1fb42c384650fa2569c3e7400b885a106a004c005006e) (q (ReplayFast.packedGroup 6 0x388455c88ab0b721fcc157823c842b05140a887d7004a1d442ce806512c906ae3c684c90f45046603282da8153087c05f4097823208c41198d4d276e048c08d8215012e35c405f4097846618543088231012e046400681ab1a9a4edc09082150226182c0128a4b17022d9c1c986d1262236ccbaf87771bce19ac33480a912f63834b968a1516fa1bf41fb8b7a842b4dbc05f41ab801a046404b86150c2208c43058025276e04844f5892b044a0a144ad8249049a3cb42ee826f0f025ce442a4119801a00f2054d3b704c5023676b8f531ece1e0c7b2403d8c2208c4119860b004a353401e895b011a4f94b4c975b050e11742629278811b02a40468025007a256c08d8123024208cc9db80970c2a04641e795df07e213442808da71e59046611993b70c2a08c46a692ff0c1619a408c946503550466334866b0c2a18443058025042a04647968e63049a25ec592411982322d7210ac2851b8604664d280bb84062572054c025007a256c0908233276e185430882311a9a025c30580bb0152029c1428dc30da25194082960508c20462082ca4f14ae280c52440a9812e11bc04b8025007a256c30a8611046208cc6a692ff0152182c9db808d0236048c3358669020a17743b3826f0357398c5ae410582424edc32f8619049a18ac12a83af0b1e50141bd91c30f6a3cd205dc02527ca5a6414384c5100d0236012803d12b6021c04b8231046602348c88faf1e4602ec618837900ae1f948ba91690f723a4c95d917e811b009401e895b0236048c0908233276e185430882311a9a4bfc04b860b011a25740998203020a319414386c1253e0b6436b8cb507720ce2082c615046208cc305802527ca2e4c50c8f2d0a0225ec99f89c4811b00941168dc304a619444f380a7049e0a1c1d78e0d0476451c78b8fa306f2453a01ec12104664edc30a823125fe025c012805300360884112806900da266c01e80bb1432140427b8da70a5a2e4c144857d11ee2c9c04640bba3223ebc7918db300764a84618403d804a185430882310036266c03682250442048411993b7012e182c5ae84d919b60a24142857d096a0dc4ab380bb2c0a19ac3348105133e282408c803d1b422cc40d4d5dd18ed0466ab08d8c820b197c48b86b909ee046205dc53d0a6e308c48b84f709f20ada04bc6150c2208c4119860b004a02ec08293e5012e006c00e8221044a0194ace88d504c24bfc0de81a9017e06ac1f88a190cd619a4231956109b20b744ea89bd1626446a0d5c6110c2a182c01284670a0211944de85111b4e2c9a0d4c2330cbe026405f8615046208cc32f811908ce08540bf81a50c3e1ed47ad84431e45069628c922482ff3d4c8f9842b24210466b6f95611e82366c8ea4097804a025c4ad409988c611941f88118812f025c04d8dc3020a4f9423c8cfb0136027404b80990c22009461d936f020a4f9405d8615046208cc30581bd12ba080c4eb8bed0e961e0433584a7059a0ecc11d8283001a16a43b089a518b5041602586110462182c012817f039e07440d28105013602746e1886b28ca4a3c94f88fb08d6193c3358bec820b012c012802d020a180c4b88355034f131465941a58176012c30882310c16009400d822500da5674b828a01079e118c43584f904fe2abc927417f846208cc96f40bb8352069449280250176259208cc1192c7a3d048f391cd041e179402b861f1f0a47542319736823352a4b1e8f4123ce36348e685e500ae3c52060c3cf0c161b842f688a108e611a406086d72871030604e949d004a177433e8119034e019c06096351b762644472411987720ebc3c094d91b0d017e0af84ff00be04640bf81c1039652020bfc11902be017c6c9860b09fe13c411984fb004a1b8429a868d036e0034451847308e233a49818317094a19ac95580051c5e563c31286a51bc5046602f8289008a0a0c30584f1046613ec01285ed02325274234862d043a513c32782d102fe157208cc05f1b8e1b8449e405f8c1600942f68295059609fc02f87810d3225ec3b2855e80bf17b437084f10596070402f86a301060114012802d276e303a02fc045004a06ac0d3806700be574c08c802c859713ec23882950dc213ec142860b0bda4ce434c82ca862f11c410e829d898a11ca14ac5ed0dc213fc14a823302be0c5c9a3807905390c5e2f686e109fe182c27d8025062e332434c890d0c960ae218bc5ed0dc213fc14a84fb059724f4239429d89fe4edc10c83b8852b009402281c12d525204448805f00ce00b40a489910d4509de2f383fc827f39e409f4229a54a0fd210dc0230596097a105c317063608da03cc079026e086c70d40798bda086c1148079041604dcbdc835718760b2c3928723164a0c6c18b8237010a020c4fd422984361d2409b83a32b66288209bc229002a55ac09b821b08e20a541cf867f2c1e1c943918133053a0744246940f06ce09dc0ab815f00a10d9e18d86e6853b277c4848050852b086c09b847284531a84105867f0e461c9409b821b08e20e7c1148473053a250414a429d8cfe583c2788edb026e086c238820b0e461c941cf82292b3e0a74239806700f22c9418b83a5075a132c9d685a506ce0eba1d6c23702b64aac51643a5826e086c2388725073e082c3918b2508b201e418b867f2c1e0a74165802d046e056c02f439f843604dc23984710cfe) (ReplayFast.packedGroup 6 0x156a084c0ef1b21037e049808700be13ec06f846508c2065a06fc4fb0126021c27e865f01be119c072890b0382357c7e840df89f6024c04380df01de48b206fc4fb0126021c32f80ef041e187c909409389fa017c30a80250cbe13ec6d3809308ce119427780df021206347ab800d0bca145cb69410982120bfc77541098e2a197c00687a312361e34455882f05fe3ba47738f8f1381024e27d84fd00be024c06fcef105fe3dba049c65f00be13ec0498087001a28a407587831ec211847ab40b187c61ec4a93409389fa3b2c76e800d0bc2246c45a87e72da5021e27d860b0c2a184427780251b4e017c04381ab0322087404986911edd024e058949d0322017c2778087004a369c30886150c161c5438d8f3b01be1e8c049878f1975024e058846f021218540d581912b3e00340498571050a294a049c61509fa13bc04381ab004a369c058846f021206443058611043a1dac1f9853515365874049843e8163064430586150c2213bc0128da709fa021c0d5821d0ed60fcc29a84a508ce11841f38093087e2a6c2b88a9c812702c448085351082226446781fd1d2e22f40498a77066a08620fec5351bb207f419383312b3600345224191804a369c30a808703560fcc29a8aa3158a08f4252843f1082226445e8190847b00946d3861509de021c0d58ac515460fcc29a86110c16037c3d1846f0f1e2a5408489c127b222f211dc0b1120108760128e0f158628fc2b88abd0e0258820c8d3b7152903a6084846e810f13bc27e86110c2a182c012865f010e13ec6d3819101be00343d184a508c213241f380b1120206dc1b880e90e2a2a8c5658a59158a3764aee8e9681d300340c680e91b363f420c8c02509f6369c27786110c2a182c06f819083c715241e141918cd6100427d84ef09fa11bc0c8810988a604220c8c78d0f1e1d3c3a5874d004a369c30886150c16064426b80b1138e24020c8c191003600740a4828512ce0282043c4ef09fa021c27d86110c2a182c0128da701be07067c082ff1fcd037e006802508ce11943d183e70f1a02c448080c51c4902c65858abf0ae62b12043c4fd0c22182c01881e309f6003404380f9032a0f6a043c00d0156197c0c685e90d523c0c80087e50fc21ee43ff80b113fa0afc04381c10516118406f41e389fa41ac00681952dc217a427d923483830bfc82d410989de04220add751017d042694287810f1e0814327949d079e13f402f86110c2a182c01284fb02121eec142925d0292056c19a846f287611446c585dd15aa1a2c0db9283270d056e11b87af03f60ee41da897e8293292c52b8a4914a6236452c41098212525c2a48e3e8213184430580dfa93a0f3c23780a1937e4ce431681e280bf1844305823300be02841e7949d01be056c0a48109050a24840e084ef011611bc228944f2672078e53c868a83830284239810982b6020c042805f0c22070410e81e3004a193c3288108843b02841e784ef01161194ac4825883c7037c050805f046a184430595f5004a07049db80c5010a020c016815b02aa11a428584e503c5043608784eb0219078e678850b25de139c086c10d0bba4ce4758871281bf02841e782332afa028402f82350a6a18549db815501be258c1b8800d0f4608743c68a571492078c5228a532ef6165c969421d843a08ec6d78b67095612d45b4820516dd08ee5c084ab096a2e2c1028b9c843b2d5425584b516ae08145ac40df82aa028402f823505d9028602f8233046a182c0128fdb0cd619a411d808501064edc0aa81490142070426280c71b4e344c0e580df05421df4acc9347057102860ad81550106021411d805f046608d43088025043a1afc9a3824d255609a4050823d071909369a393b70aae09341d88962849b019c1d78dc6843b00349db823b0c2a2d7410e423b8a9219a43358fdb04aa08ec126425582aa0aaa126d3b70cd6184430a860b004a17741f08673133e243414280c50e2508ee0ad8233046a184430580250d7e55f49a386bb0c4e1d5411d824b098a28b211dc0250d7e189c0ad82850506129c0e0823d0ff508767ed84c9094a185411d8471014208f4484821d098a15943528a7c847b123402e423b8c2a4c0c119805f1fb6055404282a1289e262c2b1850a843b0034012808501064edc0a488e7017e38bcac78ce92d6d06a617a8aac830f001430c820e82db0ecc66b4105812e13fc006809709fa05b423882330c2a08c40c38473099219a42529699276e14d40128da709e615240908123023608541da83b90da206a40828b5d1a8e089456a845712b50856144828512ce3cb4ab38cbb2b3d06a61da87ef0772278a0c3c16d012e13f414e416d812e05449db814509fa185430882310466182c01287d7042a098406284f309fe256c2a4811b1b4e0884112806d124a02fc981818703120d0c0d4816d098a1af20d4c19b2ac20bf469392832285061e38083e7030e32ec531416d8c2a025c2a893b7004a05140a887d712b608942218233044202fc03684ff09fa05b4231948882db18541198231012e13f410a84ff028a05443eb80c5004a256c03693b7044a088405f9303124a05b46d385510236152429a8469035219ac4ea41a9815606a413f924e83533b24130865f05060dc410e81a9191a55845d2820f1c6906a659881a909b1087632f8a0f1aa234ac26c8cdb0c42))))) (q (q (q (ReplayFast.packedGroup 6 0x9432f956100a648647e691d50bca30c458187e50c321eb4143807f007a3f6c0038e8f1ea501fe90883c3081e022c8f989131ea5014e00695610c2a4c0c00f800f0cbe014c7ef8fc30c3e1ed409b8ed680a70034ab0801f001e197c047846f007a27dc8f3403d898a003400f860b001e3f6c046807f00a600f412b413781163f6c02fc09b0935014e00680e5006225ac3d987a700ee014c20e95ba803f003c012801f03f604844a58d22803f017c00f87810c22182c30a8025079e19b4b9c890c80bf017c00f802512f61e0409b8fdb08ce003c0b385270e4d04de2808726803f003c30893b700be23543058025003e04dc233866b0cd21184262810908325124340861507d23e5209bc01f0c2204dc327975b2f3504de0ad860b003e04dc20c8611004a0a1c30a805f001e1b4c351841d003a5a64210840113d252741e782d70c5e14bc27b846f19ce09fc5f0415b8c16007c09b84190c2200941438705083a0074b4c805f0802003c9db88d50c2a1194acf8929050a3e5209bc05f003e026c00786110c1604dc01282871172201c228895b273632ca04dc60b001e0094a95808b010602147ed8be301362eaa00fc05f001e009400f808b046a3f6c327810dac5e0b24250401f801e007c02f84f70b3604da00fc00f2736059c118810d039e01bc94093b700be2354012813728c60f3c233801f0ee2285a00fc6151e5a007a09bc00f11aa056a086c00f11aa53740ad405f801e235402f409b804a1dc436596490e9a4a1a02fc05f010a020c11981370c22182c0078615004a4c0c04d841d1c661dc44c5802d003e030605e836c813718549818085010608cc11a93b70c22182c0078025250e131404d8bab0e9a1e04011930d130e032c2ca810d1965017e09b93b70c22182c0128287018202fc02f9449098a03742288cb280bf1854981800f0ee2017c07181231315017e118805e818304dc3058611004a0a1c30c800f0cbe03040068187046204dc30a8acd0302007a0c3c00f046e00f40b340c1801a166c0d780c12dbe0adc107956105d213e47724181866a182c3088025050e1c1400786d3160218549818135030e0644943818104e650e413888e0832300943a687810d9650e416b8272830f0cd430c800f001a182c30a80250cbe046c0919261029e2f5c0c387810cd626b43da9561287238d20c3c6152606184430580250f464a1c20e801b031207e44f6824b0c1d06060d78a4d13a904de09b815b8c2a4edc0078025001a4c0c08289a513ce38fc4698acf12b6095c94041378c2a4edc0078025046a08cc00689a5020a26dc1649280820b02fc08285370a7a09ac55b82af17d5045603c95d280c7011c4a6819900c6261a084c1d7039e077c0d38588820b041429d932a820b09ac55982af17cd03b60fc818881d327544d940e3a76e4e6c94080be81833c445448e4881370814a27801e80bf003c119810502cd00be0068289036e064a00fd3b71f29003e0069561003e003c017904300be0bfc8f7405f801e007c0178a75001e007c017904301d206ca007c00f005f0414093400f803e003c76486152606003402f86110c16197c04d802f0cd60aac99c80c0805f026c00f800f1d92003402f865f08d211cc01787e1115e038c13f932306ae33da071c00d0c72038c8f682752341026e00f800f1d92003402f865f0136388431c90df0e2a436a060c90f013722d43f3802e801f1854981800d003e017c3058025001e11cc33584ff000a49040849438801f13fc00f865f0c2a184402f800d0136003c2f2802f0fc222bc71086391ff61c34ae982e92175026e006801f00be184430580250cbe13fc2f2802f0fc222bc31c86370c32177433f809b0182446c17291a081831c6c174910a81371ea438d9040805f0844b6980351dc9003e04d86152606003402f860b004a197caec827f001e1c343c08067000a00bc076400f8c2a4c0ca1c861104fe576400f860b004a1774002800f0cd60302084c0250cbe1c3466480ed8c32356a074c115026e371a071c7150e36469206fc03512e5028677282ff1e8d024e17f903a810f47848e9842b1e8d007e00f84c5010e11940f14087803e1314074401f810e13f402f865f0126007c335866908ce11840508ed913ee3d52050c0a11efe0de482c40a1801a182c32f82ff1abe009432f81872439007e049808709fa017c00f84fb08ca028432f820f0c3e487417f905881433bbc17f8f6c803f5274049808709fa017c30a860b08de362c00680a11eba3b642f2930303561e8cb7080fb0f1e1e040c580df264e10643ec96990022007400f82148143017c043846f293a0f3c04984fd0c221854305800d01c64c9c20c87d928925a6400d801f09f602842a2828501f657c2071d2411b16527498181ab0f461e3c06f8fd523f630c402b92a081bf003423780fb08960a14acf862d01be13bc2b584010302259a06fc00d01f629e427d815a8127021c27e907505fe13ec91e408781be0bfc277802501be1a346d38093010e13f430886150c16197c071846708ca0f9c00680ef01da1e8c82f906520a61e3c3c68715123615646368ccf1156334c19782cf143d038e06f8093010e13f40848461099213143058611004a0f9c3468da709fa185432f800d01ca038c7c08f7b1eee375438a891b0ab23dd44558cd3192a32bc6678a1f08f6) (q (ReplayFast.packedGroup 6 0x8cc8bf8665001a0fcc03d8f23004a1e8484588ed05ce3e2c2fd96ad2cba431c8ba81a508a21254229890500c603ec8c9407b80f60034786407b80f6119c8bf846522ea464430f857e84cf065c0c9407b801a3ebc01887a1232217941338c3104b21f848bf88af00f638e4a97842b218e45d48b482090c5a17ec2ee81a509d21254482919300de463a133d19122b617940068faf00e203941bc89790e5645d48bf9169167a39d212cc46708c2099a086c10d0bfa08cc0848166849b17948af410d849a0964131810d2309098e17f808884b3003404482ff2ac24582126c4a5003a003c2fe822d0466008c00a824d0bde06942d88753292e53f2126c00d0112093412c95611e310966218825785fe4582126c00d0df203bc37c8f3d080d08762008d64840b17f40d241dd93ea132a0e7c0690462073c0eb85fd040e08cc09a813318220774a86824d043a33f40a28f4b040a06942f7823d017a173a10ec23103ae073c11981331822003c0ef85fd0bda087430b424d801e077c2fe82570bda185cac0824c84af01a409a950d03ba08c40eb81cf046604cc608800f03be17f41038cfd249e1d240a282a31e96576411e85ef009e185c09089cb1515077611881d7039e08cc0998c11025e077c2fe820705ae0b4c2e281a50aa65bdc0ee894684ab132ca7e82ec849b1d2448a8d0e847b51f450c837e843b17b414c869700e701cc15142198b96170c0d24087810e2ce210ac1fb02420f92107c1350a924fba102c5530e0e279c4a341fd8e161e520fcc7950349078e3038299159107063748e4a83670bec17e818c83570bdc7ec41a78a720d820d2c00f0c2d065e24d9279081e04e44dd41938bde5e849ca861683231c0c31e418ba7ca08da0c3c4fd004a17bc04589ef08a22c3c03196ad1f25045e3dc87c7032a045a0c0c92115fd056e06a895b1f4d02c601c8195016104368cc8089232e1794230917b08ce3ed40068f4e81ef10b4460408981ee3dc48119025001a022480e87832036118408640f781ee3e2480b40f78112119c80e40899f12405c0448f7101ee119480d40f7a04611047c490170bde12940ad901f01ee13d4810818d001e40940128715030210d477082330116195ca2786170cc6560450e41819f12405c0ad901f09ea063481190250e2a12942f7802501ee003c8108593030211d423b90190bf6208430b85290c46317464d41819f12405c0ad901f09ea0634811902503022174456806e83033e2480b902302b603dc81085932cf240920add0231f12405c0ad818d09f640842c98559099a11042f784a5204a003c0c085fb0c2e188c23f808f0ad1060681190210b2611042529019060a10a42d79429191d056e8118559099a11047c490170bde1a3428390250e2a056c01283e7001e185c078854f295d056e0448f711f12405c2f9815a82ff579c2e8933f0d1e1e0430b408981123b8481280ab1f12405c045800d001e11d42f280eb07b2199461896e114aa0a4c3f2818b203621842278629097e2cbc81140e7894a11ba044c0890bca4092044c00d01ce00c468a89130fb61f943f087b910c21ffc45790250cca01ec95d956f0c6e18e416084350112186c0f783911da6236c9e784be82b7119481185bf2035052601285c10b960a9a09bc6e10212003c5a28afc821b558480b4109801e268a07ec35719f903ee346834512c60d5c49b8b7711fa0b4c3a681070a5d038e259883a81371b543128004813306a46b74087810e10c46cc407b81ce1794781807b0fca001c7be409789fa5442047c1cd13a5023601282870bf638ca03fc2010266575a037c00d13fd01ae408802880bf07cc6c140538f0e014c01285f108ce11944a084f5081e4d5c304810880a71f1433e864f0f3d00f601289410c9e4c9c0358346803f399c31f400f8c2a4c0c01e805308ca119c007805f0115003e012800f1f42182c01e805308ce52741e789c508ca235400f861100fe4c1c4de806f1ece489491b80ef047501be007807f02ce08c40718327007a014c23384650c2a4c0c00f93b70c22182c32f806f07ba366c908406f88ca119c9cd8cb302ce0c9c0128fa1293a0f3c4e2840107e623540068dc113821d8c07d844b1266273c0f588db103620fc0378403081e10ec14386190afd01be012806f0b5200b419f8c0f094d01fe01e805308ce0f3c2328401001e235430a9303001a007c9db86110c16009432f8097023613dc6b0930d07ce02fc1e1840f034a05fc30f87b51eb63d947b185592c39014e01e800f001a007c9db86110c16185432f805308c652741e789c500fe026450584bd012e4a0405f89ad135255842f291db1e8203bc048407f8c1600f40298463293a0f3c4e2809d001e184430a80250106256c5054053807a003400f800f004a197c029823501063c3403f956105ea40fa03fc5db12b5014e006956123aa479c6cd8f40807b185402987a30f02527401e800f11aa4c0c00f93b70c22182c0128473011a01fc11a808b0136043203fc07f001a0094b02814904760fa491b92231eca0a1c2f28913012248149f290ae811b1004a1d8457011624cc22a82870bba138c96a84d708320764bc992fe80ff048407e4053807a1854981800d003e182c007866b08c2009432f95611f86479c8f2803b1606286c30c800523d100f630a9303001a007c308860b001e) (ReplayFast.packedGroup 6 0x3402f40ad853e2664150405f82f20cd40568b9b07be1ef40be8ba102f225dc5c8805f0a762dfa02fc179043e1d2415281df063a02b45cd83df16e229540f994250eaa1a949ee943502fa2e84197898f1746047c1b195932e7e017a0bec0ad1736253c0bcc0ad17365cb40be8179015a2e6c1a08ba316e20e2c1938b5b17421ab43488d41023e080c5b18a5519d21b441dc805f2a0a14d440c85ad116e49142ec8b9682fb02b49d68b9a82f32d6c0568b9b07be2dc419480ad17360f7c3de81790da202b45cd83df16e21d24012899b2e5a004c0118ba315fe5b9411c824f102e52345b14179815a047c5cd40ad83ba02b4368806717461dbc2c88293024207ec52a8b7f027a33c40fa94bf1722224c405817d16e226c4a6d93a517420dc41ce874d150a1aac5b18b5b02f224bcb3082c3169a0a3cb37417d82fa0cbc1948ba105e62d6a0eec32702fa5912056ca550b220a4c0568b7103ba2e84179813d0fd62d6a0eec1dd16e102b614995810676536c9d28ba11d6e0dc43a587851746251444b88cb16fe02b42a48b910d22538a056c591027a2dfc4a288931102225c41f8201067607c40128063128e0e040389447172e574438f938d015a561c21f4381a59e0cac5ad4293852656041ed429396e20f6c0be82f306522d6a0eec32f02fb16441e583d902fa1b442b98577172e2e8c1f1829307c22dfc0ee8df7071a0e04b3e8ba087c70f2c3de417d80ce2e8c2b88b970f7a1644149817d03bb0f845bf8b911c7e07749c29165080a2e221f0c4a5270a28d21edd75517410f662c8813d10ae0d8c1c580671745063667e82f703190e362a3838c879f137476240bba5fe353405d43878a6e10da1b3c6ab00bd05ee08f817b018a00345b7417b80ce047c0688367023e0344639838702f630ca1c3c11f1a820d04638417b82f64e1a1b3c3351815083e91382fd236d05f60be820e86470d9c191436d9ea2018a1b2c02d0442262a1b1c389070e1b4207ac6eb01ea003c0af823106c6019c1b285a3275a35ca1b2c4cb289e0c521b1c6eb01ea003c0af833b1cc21ef41b682ce82bf2d1401540f5801e0d9437592e726c21d241e786eb25ce08c410c815f062a513c14982a50b4a168c97e80d901ea4c9c1ec836318b2082ca7383e087b3055c5f043658e5e1bac9738231043217b418a8749052650041b243cf84620cec26043b183563d2a046c549011908ae008822a83cb00440f243ab87560ec21e6c0351a29037e02180de878f008c4214149866a05221b7c54506dd0f0e1038e98876b57145ca42b78a6a0ada1d8c3350a250ebe0d58d26875b009425442df84121e9207ec0fd12c506360c683d105be33f21d3c23b08fa12dc78243a5804a1294a7e844f074a0ffc23443a5889e372ca0b8e73080211a21bac1ab06e90e7e52b832b14890e4e1d39452871b1ad44da437f8762019c1d7437b8bd21794916436d823e0a4a1b5c97d150d0d9e9a386bb2b610d56754835486c30d841978ae486c32e9c1958bce86ab30341958c748097012c009945b14f2380ca33434788e639d42384345993e2a8c1598bde867f06ac0cd43398efe1c8c34d86b2847b08f403141d583aa1ef218dc755160e21541904317801a229a182c7890c261a142c542e5835634ba16dc04300763f0216cc8af00dd0b4622884a2859f35cc1dc42cd876a0ee400b41d3804a074c26542cb8bfa0a1c14c80be85930e6c1d48968854f1a5c4b68684852b194432794b485270cec0eac1d50682255a0eac1d5054e0a4a10ac00d052a29120eac2c1064e00340ea82c907160b2c11782150da204f428f42cb85820034a278a352bba4b62164c2c1001a29240fa8b7109720cd45a98a850a7a4b62153c335001a0a9c160832700ce1b4467492d9027a14f42d08897113e232c40f97490baa2d4a0eac6c50582003434881d511f2293c15d8b9083ab29240fa81d4858300347484181804a048c4ad811b03010ae64c487c285571a7407842a78eee1dcc5b8429d95fa0a1a14acb5305762d6a149c00d16e9068637a93a30a35066634886ce805f06844a2402ba5ce4d8200bc08b002e119c26282350466536c1448b34802f005c015802f03320a4c1ff804908ca25b433c82950a0e139c26f89bb1d050a5623286790eba13dc61b9589020617fc25d42938332196c2a98028833300ac0cc8465054d0666015802f002e012423286791cda126c5d5850709c20a72017c02b0092005c27d850109ea17c42328679052a195ca9595890eba005c6d88bab12e2066409c9405287100ae23780170056020c12c402b801a0a24015802f0cca08d4149800f2c8d0a9e24d8549053b195ca95402b836e0fbc015429586d6127433e867f1d450a4e1498fb902aa15d2149c00d0466003c29a8289052617b414a92e70d460a1c70694050bf6518a14ac749001e1914306890509810a4e7df82f71f450a1e2f681a484eb190c17a93c884e7132c22984a283a726ec0e9427185662f72137c2ad1f4d09ae6e58996830f17bc027808b030e00940078b0f04cd09a62fd81a484b327bc4ad40fba92a327203dcaa1193a0aec627406380c6003412c8f0c80c745fc03d8f23004a018c8ad808b0092003c00680fb08ca46447d7918f0bca1994075803b14365b848c981950a02022207dc2670cae064c329869f0e0d018e8c8807b1e46))) (q (ReplayFast.packedGroup 6 0x269a010c0530dc6003c11a815f00560f84b9685ed034a17ec10c808d2ce64b9c19d82310d1a4c1c9cd8b6501520a540d3802081530a440548c211df60cd42b097791bc502de2b58235260d02ce6108efb16462ad2054c30b293212b411f86cf18c202da04fc00f03a9026e62684b1150d014e2a886e1001e026c029809f1df5026e08484f1001e1b842fe85ed2ce6086427d83ef054a132c0ec947108d2117c76d802a80a713c40078df1013e014c48b8ab480a7027c05487750a6a1b840078df109f604242f696730bf217f427f805301364b9c34686ab29c60e0c468889b26c2019c09f8561071e038c54840a980a6003c08480b315520fbc05440b380a6003408485fd001e17b437092e709f602cc1f788e9099632c45c38473057609fc6bc8c568167003c054cc21013f04dc6bc409b8136027c64b8c7f153a0acc1f78bd8813f0034346809f14962a5ca2780bf182a28cc0f880a91bc2378c46884a511365b8c1788a9a81531ab43558a73294e2a6204fc00d0d1a07d404f8c8100be0fbc05f8c15163202a435686ab182e529c64540a99bc2378c46884a511365b8c1788c90813f07d43469345056612e444b8de311961ab435586cf064e027c1f794251825027e5ea94a71751026e6418c9d15420fbc1384053821213c40078df10dc2086427d85350bda1a3423a84cb08e611a4220809d0292014c04d8c9d15420a3c64c409b88ea53f4265800d1426026c04f81f51f8e21ca04dca13004a325c54e80a92f8e2cda029c6e1001e37c4084802509e213ec23a84cb08d20864239809d08be0524a6c844129fa00342fe92e70a6a17b4346809b0166034c02985331f0e077c06193c5190d034e06480cd01a62d9453440538d1a003c01284f109f611d4265846908821b846f88109043211cc04e81490bda14d400694fd013602cc07880a900a61b24468887510b24ec49c78cc081e3309c53b8c1f0ee605d459b40a98d5a1b340548b5881671dd404f83830e8621ca04fc00d0166378c04f81f100be255451e40b3804a1ab449f8a450153030c7c3409f8eea1b246f188d1037e270a04dc0250136027c5638a5714f61de44aa80c3147e3e1c714819d156d027e147805f185a030c39b8f87198d026e0128cd5158630a45ce926501863e1c6614053801e1b845bc8c61168a4f9a01ec0a909f6027c78f80f900a602a4078846f1e4e1994baf82611d9e14040448f25032a02cc3d9885d004a17b40318593085212fc78d84750bf609a436e8623013600f455540538152027c78f80f10bda119427d80c500c63c9401284f508523c6c2fd826907ce014c311869d074d03e605485010112027c78f80f104c203e42328f1d1e4e3c9427a86651e42179417d92b30ab23c5c455827f105e54a477e40f981521404044809f1e3e03c4767975f1e4a065451990f9026e018cb0f816e813f027c05440f1815203c404fc4611e4a027c78e40f19e4e003c78f800d0163199402f40a99f123c6204fc4671d9e140404484f51e42003407c80b080db17ac126404b8bfa012c0d2405192920a12025c2310e5e01442f785c50e1a0984054823300960a2c10f82d500da09fc70f809f191a0d24ab090be80db012c02885c5043e0b5405485ef04c201b404fd63d1a4d01b602582330bde36d402885c5043e0b5411080a90bbe09841a389e1033608443f2882b10b60eba025c04b00a217140c6806d05a9012e119800f0152073c39783a900a217bc2e285c30bfa081cad8809f04fe002caf3933f064208b400d8065133602fc02582950995027e504828502fe027c051929f13be4f9411e40a98e5e0ea4078804b0c2602a44f540f180a217bc07882850222087c615411181e208cc39785ef1caa003c309811082ff54c4504411187520a141b881110d0e0ffa088ccdb13d60d5425284d9099611c43bc82bb1d26113c57981110ae60fdc17f8a0c8223302463540f181e201b62f785c500da4cfc9d740f1801e1cbc13f82330752081caf38613018602f47a882a306ca046c4af406d80a24a34036405187461cba025c5fd040e012c2f7817e809703c40258e1f00a209fc39740518096087c007851d01e2387c12386930b8a0b54b4c849f014e196c9f282310466081c202805106ca24b40b393370b8e0442202c0f100965a6424f865b1c3e029c103812302360d92025c0f127ca08c4303804b07462ddc2a683a3253e4a3400792e700db56c4285404b84624f94303929f00da5a646ee828905060864aa3896f0096258a078c233010e101c1d182310466003c10380f125ce1012203c2fd10d9101604388a505ee0bfcad8808887ff3a5423843fda67e1bb21fdc92105090fe635689a082c30cec4c6816087eb036c7e480d712c90fbe111944e87d3302c3578c5e84d317bc13443e587462372002c0050dba0a1a1f1c09f014e128a1f0d49b02424cc21edd52b25fe2caa1ecc78b0b1503ee07d8aa08043003414480210da1062eb56818a871b513c150829f09961d3c7184381885a3a2c4604363850a130218ec26f18310bce948856c855f1194233849a852b128423184a282fb05f447e415b8aa60a549d480d902b50a5632a87070cb21a7a149c6b10d1504fe09f87be851f19043bc8872827f04fca1b41dda4a22ef41578a8282fb0b4c14a89d8814b1bd447593470d4a0b0cb8a80a482f3) (q (ReplayFast.packedGroup 6 0x225c449880510a204545518c9f1836321462095eb065653b44dc90c0822b07c45428c1718024ee453940f98a6a251a07bd3ad29fa132c9d287850e9a0cec1009581001a23c45be8a4b17062e04a6a889d03ea2d541958a85230a205472984d0813b12945024077970a08b202bc3a311e9011690d92390f063f82020c60d139500fe10d8cb4801300dc00284fd007e00242808187046d00fe280800909ee00fc0a9820f001a011402b815f06f6010202bc2fd2159010602087dd05fa1e5c91080f723fd00fe00b8f31236e46f48dd9093236a178402283cd007e469a004c2310a0234e2003c077000e002201bc005006e140411884fd00ae489c17b806280af015c02cc5ef0409015e2808535030e16c409080590a0214d4103804f06824bfc38385ef0bfa13dc0ba805719da4f94288823b001e560478283b307720acc15d815b18ee2f2a02cc23100b1016e4f3836480b3048428082070bde17f4028863b2b020ecc1dc815b017d01462f781a4806f001427e85ef009e13dc0288121004a53cc280811b030e4bfc02c809d04d217ec01b86c51bca1c1c7e28ced032e0b4c930878b0efe11941a183570cde0ee413080f900b6045491588c30475045608a92291faa43b431080311b16145208ac23b01ca3f5c7c687150bc25474ade40f9a44e488c9128fd3118a43aa04ec04f09fa13dc02881210a02061c02c8d4d023653cc00780250bde187404e922301f2498456885d325ce05d41ec83b9047602f4b0240f98bde37940a481a4813b014427e8501030e3534012811b009e187427b859b29e6003c2f7809d0d7e379419986490a71027602884fd0a02061c6a680250236013c30e84f70242016400785ef05a649841ab866f0ba60274973817507b20ee405e805a813b03e408a975d085a027417b90ac822b0bdc91040f9a11245f407c9165013b143c2fa84110701016608a813700b23c7c07c809c80b3016477b90ad2102428485486c7085a217a02cc05924420b84898405980b21b1c1708f0f224210b42a1963701ed01667b083d100b247fa09bc02504d200dc2e48707032e11441498984822b018c91382e122650276844806322fa44040c7916481274984172405b9e3e3d7c7b08f5d1eb23b5478086c711fd015e09c841680a313f402890ab064e13f41ee801f06f60f343f287ad0fba1fa402a8035046a0d0403b82692c0a47e4396827f124643aa028c01f004a003c02784f709fa17bc02283410286053c2cd833b00a206d4469892112b50146a798538808b0d04134403f8fba1e5c07b40218246231a002c0450042027402887bb007e17ec012865b048e00140ee4051807e0c9cb4c803f004208dc1a9965c804300fc022832700a2003c01096ad0466426431a8c790606445c7a881b91d89008601f8045064e009411b8607044a0bdc17a82ef05ba478481d919d222e17b4ad9811506b61b743d58021264d0146022809d05ee0bd417782dd23c240ec8ce93ff222d011602291db22ae007c8f08157012501168ab801f001e14d419a834125ce340c35382d6807f003c0229157007e08cc17a82f705ba40ec8f091170bda0e6492d4045846a00fe8ef91cb1e7e00fc04e85e5008a02ac072846d050a01441448ff1014e476c53c81371a0501168ef85e5001a3cfc01a82110fca1eb43ee87e9239602747e0804504fe435c491909910de476c0298231041101168ce82ef22ae007c17e91e0807f0a2c8e5800d047e00fc8ab8231046a426479f80550c8d00fe11f88d302d6472c0068327007e3cfc02b8e6907e2014ca44403f847e0a2c012809d001a01141199099136e17d402d8933117e05fc01f814d207505ae16d8fc10516472c006823f04221f743f287e90f5a52f484c82331e7e015c747409d82d6477c2f2824f21ae06fc11882331e7e09343f088af001a003c02f95490e1a1ef41ef927523ba11cc23487150e3615dc04e91e1233a1b4402985ed2b8e26c4136424f837e26fc234424d879a08fe2f291de837f05ac11982210462455c3a481bf054603544af8d4d0246231c13841bf82d608cc10f82210462455c1038297049a093c11f820129b606fc65f827180a606aa126c16b043e08c48ab82dd1276519c88b423f843e08c48ab800d16ba0a640ee41bf8a4a048c0b3416b8e92003484c81bf0516513c15281d103be03640bf801f046a05ac79f8055006a22fc2fa9327239505fe8ab82f52076048c0bf82dd222d06fe006800f00be1ef40df83df24ea08fc02991db2b020c5c29e88f0847f06fc104d15703bb0bdc8f041bf801e0c520dbc959193100be0f8802e834f07745da8a7f03ba30d20cec0c501a106561218c1c82ff040c46389211c5505d63bf83fc82df0e941d3415f85fa3d82088c307054100ae0158b450512007c01585ed0222014c231972d1f4e27e42654111801e04442f6967325ce08640918053003e00ac6c083ab0236259c1b64111822202a41424111801e118c012801f0bda13e408d81111cb6176c4c64111804a007c02985ed10e23b1434b826f12da062c2514109836e09ea07cc435085a4592078c2dd201d034e23385048153183436e801f00a6082421e89cc80431d5c2f682a6803f17b4371800f04620094029868d043206940af802b06764b9cb39808d0bf608d4b9683e10042050c08d8123075a02a4156801f04e6) (ReplayFast.packedGroup 6 0xb1404082470596125c0b640819c3e1eec0408c45188e0334357812d016e0c4a07cc02f017e026c96c80250462056a04dc02f017e4b6431380250c2601d4a278c450136029460180fb01f2044c09183c5185e519c16281211df22becb8b8c4b09961de43e683f7221a31446248339147103e61a0802f017e4b643138025130a26dc03a80f9185e090c9d5829f131a257a07cc02f01f23be405f92d90c4e00944c286b100ea513c62280a518062a1c07d80ff1c0a314207fc17103da1904066876d0dea4ee458d8c4b126a311a07cc02f017e4b6403a944f188a026c0528115023e132c49d40a5805e02fc9b9802f00ea029407f859102f5029607d802f00f61dcc03a8ef9020e30bc1de80fb00ea00bc05f8e03188a190410f92d9066a03e40528c50820f00bc96c8107017d03fe01780bf25b203fc01792d9066a067208ac24326b2193207fc0ff020f090ca1340ff805e3be403a8c4b01f62a1c05f92d9185e4ee407c8c5081f701d40178c4c815b0074041896719c6079203ac3cb25b21a24012807502be02b40838a9f00ea0f2c3448a8106e603ec70f833714e60dacbde881b100a26e40408a9881f702b454083cb047203fc539836b01f6041e0fb81ef153a047c51940fb87960b141b980ad153e03ecbde8aa3102e019c405834f1df103fe344937300e902b603a83cb0d1207cc15d80ff022a02b411c937306e60f2c60b8329058a03ec64f80671df20d3c40588172e5a220a07dc2c506520dcc1a89504815b0f2c07f8115057607cc03a86891c3e1eec19b8c81182e033419480ad1632019c64f94ff025502b660b82c502e204da03ac07501fe1a241e580fb043e01d415d81f300f60cbc08a83732f76205c4058107193e047405683250472322c9ef88f91632047c64b411d879601ec197807503e60aec0838c9f022a0dccbdd881710164b6434480fb043e26dc70182c3251a0474966966f1632324411c8dfd1ed60a82083c3cb0d1203ec07c92d881f701d415d81f3079601ec19786890516305c07d811506e60b146a097bb193e206c40b8067004e20144058ef929da26e41a78107218208e470f90fe81f703fc03ac3cb00f60cbcbc892d90d1201d407d816b15460e2c0bb829b032a3be454d83c12e9105de1e5807b0d124b6403a80fb02d62a8c348838b04865e440dc89d128b60a0c77c80ab06b607bc3cd8cbb153505aea6583a30dfe07340ec82c727c61b9439440fb879601ec03a8a73065e5e443448a8101f60dcc1628067004e3be4ba48171061e016c096972d1532132ca7e89f1220101d61e5832f25b21a24006821f1c060cd49ee82370486022c9a380f900ea2a8c3488af4820f0b0c15d8803182e5e441e5807b0d1200940dc83892e9203fc40d811505aa0b4c4028171137217342e985c5003a041c02d8c8b083a14ca07cc21f1c060cd4b309347136e189c105822b004203e208ec2c306ee05c41e582bb299a202c40b96e5023a0cbc03d411d8d120ca49b98c1681ff0f2c08e8ef901fe4b64344802502bf0d040ad4137850204ae0408c8a823b1a241e589d125b103febc883cb00f61a2496c82431c3e0aec0f9832f2e92206c40c8805116e03fc9ee8c17023a327c47986ff07461d3c1f286830e510476356832f0d22263c2ec85351922065416181af2896322a07fd791079601ec19797491036232c96c82bb0d12147464f833507f2305a013c067005e003c96c80bf0a3a2bec1938ef9051600341a0807b004e29cc543969d15021ab416281ef07a605c402d881b103a205c532830f152e201442c880b0e7a1bdc0e4812d061a0d3c86087f7090d009e007802f00ce3be419392d9017e14741a0807b07762bec0f6811502e2047460182c500b6311401380cd2c5602de4028176804f003c01780671df20c9c96c80bf0a3a0d0403d8115023a31343b98afb180605c4162805b188a19040d686ef0d5a55ec624812d0256311c013854909ba02da02dd44f0f76084c11c94b70619009e007802f25b202fc28e80250246054c0ab9467029e009c06e865b01fe016a013cc451d56026c2659135001244cc0138f0e823b00bc00780671df24b6405f851d022a07b4193834100f62bec15d97bb182e206c40b82c5100a202c966830d069e3244109823905421d3c0f088e2822b30bc15d8c3c81f303e43bf80250c26183434a85d081f308d4033802f001e4b6405f80f90a3a2bec08a8b4500ea09d208ac51d0116377c0c640f9805e003c05f802504463324b96825481ef300c6a08c4e80ff12140e295e0805f4edc07b93a50f0a4eb419d82011af25604006802f11e204f45be8a4b17062e0406e8e030f7607d45b08b55144e2a140428814805f03dc9d287850ed235e41b893ad06760804ac08025263e0e6c08a807f1c06497c3dd82c9047203ec0178c9f1836310425c80f9023900be07d81f1004a00bc61e8c3f180212e407c8a84805f15dc01280f9005d03ee5398aa115023504551407fab020d1409b815f0f9a07c42bb80fb03421a446a08113123e163429a80eb00fe29ca08acc97153a0c441598e0317b103de9d28785275a0cec6bc958129fa03dc98f839b022a0d1409b815f0f9a325c54e82b317b1057e5198b1905662b8a09bcc3d15020acc5db4115a9fa0cec98f8785073606dc3b48201004a0a2c44e925f05920c440f880f90b42)))) (q (q (ReplayFast.packedGroup 6 0x1ef406e80d903be0744006805f0e920064b7480b703023e9c72e802c816f003400787bd01ba017c00c96e90e9208cc15080d5032a021410c825d16be03e47d3802d00a6132c05b80d10b462d74167810881f3003c3de874901b2077c0e881808083003c68787bd0e920a9411981670db6088411180d7068e1d2400787bd1a1e0a941198167024603ec1118905090203e430980d7003208841f880c104e631ec02088c715b60da207dc00f0f7a1d2415282230466059c06b8d0f001a048436886db0442384c07d8b5d047903ee007821512ae1ab400c800d2a1a4f34160813d16ba5a9a07cc203030a094c07040d780020142066ca1d0d223bea064c44f02b50306a7e84cb00120fcc0cb40bfa2260082046ccd104d5022e29e801880eb1a4446888df0e664c8202dd76d0031012623096cb099500b60128f89000900960248235046617bc045800f0732513c041802d043209a497397a1011a0abc0128177089e114c2308b2102e6034408e818f019213bc0af8a7900b5009601682690116003cbd082af0bde08640468233289e012411a8399032627e426181d30192035c012810702fe372c277815f14f2096c92e805b80be29443688317056649d45a38b3f161a2d22016c083001e012411a85ef0116154c306958100b600040bf85d703f6033407c85d3017e01d401680c1059903e604680fb2d5a5bdc25140cd8c1a154c228845301f603e44c98194817f02fc06682d081d3069c50e8efb1a8231e2014c29f001e00a43c98539003e03a20cbc3f10031009601283f4808300940204161804a05820cac0251319064601282f2831f009418e418b804a0d920c3c02505550616012830482ff00941374177804a09620bac025032102e601280b882e700944cd4171804a26720b6c0251f0d05ae012870282cb0094295415f804a3a8a0aec025063d056e01282788273009472c4137804a2c12096c025199104ae0128bd6823b009460c4115804a2eb2083c025055903fe01289ce8197009406540fb804a261207cc0250d3d03de012818481c300944ba40cd804a25b2063c02512b500b6012802c817f00942ee40b78f7a031ca278ad681630c5c34884ae815f3d441488062815308d44b1409780861c5404b409d815202747c48f2a81533cc40548f2b00863ce40578f17003e3cec79b827705b2209a057c0a91e563cc417b8f3b00a63cd42178cb681533ce40548ed11e6209f4144800f016102a679c800d1e6219942f28f3108ca3cdc79792b3116622340578f3b003e3c5c05480b585ea190a057c2ff0c8613f427b8f351e66164c2ac967e813b119c2308ed11e72027479b40a985ee140479d40a5a6364fa204ec7831e5d026e0818ebc812f08a446b4095896a0062047c1210bb65202040c01f02cd01ee2e6822724c101d600e8139083d00c601284a50802099ca7e400180ea07ec10081cd03d65c5c1f98113009e053c0a8814d0a021c1c24084f7023605d4762856b00f61294265846103a6100c9f28de50102023c04a8a25012e000441e92e1033e05cc70a400188ea00045478ac5153a29dc5608439065200c48ca863322ed0006057809b189631bc6058c5f18e6319c5b783e908720efc096876d02e61bcc4b380e1016a00045e5409b815e0aec02f89671841025e51d8b0916660ad415886d112ce2baa04ac8090b3e225c44a883f25c2025c04a8a33070e28da04bc09517ca1cd454d83871561025600c80e50871023e11d80e51e0a02547908f291e4e3c7415d87150ab231b2040c075029e0544280804f09ee01ecb8b846708c2132c23a8ec50e0e046c0e993e5010212040e6856b02ea07ec10086c5011e025c7d68fb51f663ea433895a724ee56f204bcde5012b3c1457b82bb18ed023e7d882f71fc9020624081cd0ad605d40fd82012e2e08ec5f28fb11f763f947e782e107660ed47ce834304c20d5c4268f9080f701d40a781510a0213dc76280250e0e0fcc004809d1cce053c0c540758682016e02d971700ea132c230807b09fa140401285ef09ee0ab47628081146101ee03a846108ce00942a9816502ce3e9c024807b0152123a03ac075009e01242a9816680eb5c5c01285ef0aa6008c03a875d0e9e1d5c3838097054e022c48e407580ea33c404781671f4e2f4c0ae4023804a008c00e8c2480b70d0402d8103009e5c5c2a9850109ee1c1c762807503a602062fd83da80eb140402783f3004a00240c394fd02d204c45d5405b80b6154ca0e80750372141a03dc16502ce1c1c09a96ad03b501d6a0e86e480b7154c1a08fa6805f5d4400c40278246025200cc00f005e020403d8075014a300c54392d9017e27ac04d8c4b144607d400c8535150a3b04628889702d6201461789b90a92311a00cc075005e2a1c04d8a231896020405289eb004e01ec60180bf00c65e243698019185e0b5407b82c518a2440403384cb1df22bec0b8805a803301d4017808100f6026c6258027014a27ac0319789026a2a1c51192d9017e0094121816b1c3e234c19e801914e1026e017802725b202fc012899b24be4daa013c0fb005e020403d877300ea02946018a8725b202fc0138c51171a3504617824313a20a1477c8b1d01562b4c624819503725362040c341010200bc0ce92d8810300bc309809b00ea03e46178ef902e22a1c0f68213014a300c1dd92d9017e) (q (ReplayFast.packedGroup 6 0x5c44ae406b8aa603141a0820c80d30e6c6bc4065a68e23ac03c933e809b0e8c1cd80cc8063119c018805309fa0bb402f80c5017a13bc00c80530bde13f40188467009a0c9c3758231029609a410c816d120e09fc474833b027e045408c86ab00ca5a9cb96811680cb04fc0668eb907d602ca018c46508ce017c06284fb0aa2043c018815b2bce1bac0b78086805300a406c403f805237ca00ec019046617f414380590432052c118801d043e017c0258023253e4f9449780cd067d008e01f8284803b052c00e82d528b6017a00ec231029617f41438c39046601ac00c8059043206341ba8123004608b4303801d00d2019415b83b100be05444ef828506ba03a2011c0190bfa0a1c11980591d92052c10f828b0462026401d81cf01ca34d461c80e1057e199404981811a4e063421384330762008c0cd82eb21fd008e74996990922008c037418185ae4984086409381260bb2070c03b0ffa1f7c1e64099846617f4143814b04622044006821f0442026466d839f26da279c16a80c70319026607281ab24c20262008c0110036020c070417f88e2057e2278096818308c40af400f801e0302066c00f0199035e00780d68093003c02440b1801e02c2057c00f015d000600780008063003c018416f801e05ba015c00f005505f600781a68167003c059417b801e0e320bcc00f06c505de007817882eb003c0e94041801e01020b4c00f0381057e00784c082b7003c0c94159801e396a09fc00f027d052e00792e6827b003c6494137801e2872098c00f1cc104be0078b448257003c1484125801e1ef208ec00f18f104660078ab4822f003c6104115801e3bea088c00f2ce5043e00794fc8213003c5e64107801e2fa2080c00f18d103f60078bf881f7003c53540f7801e2ef2076c00f17e5039e0078aec81b7003c5d740d5801e2fea067c00f17dd028e19882d48137250c0c54097801e132a043c4fd035235da037c05f00de0a14051848d1dd901be00d801d01b63bb44ef844f01d9000e27e847300a613f400c805f01aa09fc00181230896055c11b809b0015000e0068ec9010e025c073956101ee19940378a1b1156000c873803505ee1fcc12090d51c6a00ec1a180cf1b1d039e073843108463d3204bd0e1000a18c404b8b991eb903566bc800f00a61cbc02f91130506055c09380ad143a102407c822501a903e609188c7249d02b60ab8123015a0a5c05140f79e8a244c8e840e79e86244c8e740d385c60f4202ec05d02b1029e759809c80db05ec570403d8512017a01cc03b007a029c073806d00be098404180d31f4a0a1478182df0fca022401c915c81a7020c02f80bd032a031c04482e904ae43f4029810f01a5039e036915f00be09840028233001e020c0ce908529fa0b9c33296e3217e0b7c04496d30fc222bc31c870d1e0a4572053c05f023e080c2a88eab275a0d2c04fc0bd1e5900f6012803b9e4e00f404c8f29013e3b3c05385e500763c7c7c48f1909ee3c946928f2108c23c7430f950924e249ea053c03b1e3e3e2478c846709d9027e01d8f1f1f12119c78c403b9f123c6401e85ef007603e404c804f013e040c1ab95b128ce174c0739323014e5504602811481cf039c01e803b01f2576404c403b9e4a3e2478c8f271dfa0af42f2803b1d9e03dc04484651e3a00f479484f71a4a0c24790403b80763c9c2f28efd007a3ca469280eb10ed03e601e8f2905fa027207bc03d05fe3ca207ac54916ed03a64b3824481bb1a34025402396da11c200ac015004502de3a580b681b304840e5403d803e00f206ac5531ea100e601c811681a30e142c640b982fa2f6a05bc7570635027e6b58f08805b088408c402980ce027c007811f03f6048419a8341046a08c46919307273650cc0978131005a00a471180b901d2049430281e8813f0d0405b85ef04d2003cbd0811f0242034406a80c5013d035610c81fb024206c47e493cb08de59a4abc40d18996119c2308fc9094502de1a0814b001e047c0fd8231043202dc26580f5289e51b40628244816f11cc062805f801e00b6016823100be00b419d81d50f7a1d2415281df01b2035409b405f846a00b2020c95104e500b6006800f00be00b41ef93a52b021d3402080b7037a0c5c93a88eb003214f40688062816f02dc016804107be0804007874903ae077c097813505460a94119816702461d6471f83e3018102de020802d04021d24957816901060602020c02d0e9202dc0208111054608cc11080d5018e257a020c00f005a240c25783df001a017c93a9581062e014c29a93a50e9a0804a6d80b101ba04ec0a481332afa0c840208233020613f40918121004e1b44b5c8577003204ac50640dd87be49d41b8800d01a21b3c8cc972111a21994368889b2d420e749a28e9b0e2229140dd8a4681a300341cf832b05662cfa05bc0d1005a536c05b835700a60632068c02d016e0f5ca6d835d040205544ef8127052e304205bc02d1206536c05b8121076d02de016804100a60342020d3a50e9a214c119957c805b003c3a487bd005a343c70982a50082088402980a3016e0346520818c816f00b40078d0f00821ef43a482a50442028c0298e13001a05d45ae80fc8147048c09089df0146040407b8171031100b600787bd03b2077c06c80d5005a35344af949f00a6048c4638237249e087c15c402d801e) (ReplayFast.packedGroup 6 0x2fda00cc11f002a0f2c0228116802b009c00a806700510056013806b010e015c00c801514de15dc5174019804e1644035808700ae004400c84b303ee0f2ca8b889f103e01bc00a8a6f145e299c28f83271422296c35b9353078e04ec04280810002048c0018191079e057c757408580ae0212043c011001a599a037c06b00ae0044013801909660aec537806f145d015e34e805680d7009c0c3803e8053051c01f402780220aecb8b8a68802b0aec008c01101aa061c00880d52e5a03b407d80fd004e0dc400a40278796009c01480e6804f03f400880d52e5a03b407d8389002b582c00c40118e1a009c02c80ed023e039c1c8801501b6016407680fd01f60f2c00880cd065e041c0958366804f005406d83350e1a03ec1e58177129e01ac35b80ed01ce00fc1e38019096a01bc0678709004e0204042c09f032902062a99242804f04eca238026802b1c3407d81f30032005402c80fd01da0cb4356811f01ce5b9440c88b70d22263c2ec853b019e0dbc083401580321c341a0806b01021e2410185b1002a01dc18083cb076602e424140158aaa080c3c48341060205dc0b58173002a02140c140818e1a01ac07380fb01da12d4194851e80d7051c08f80ed007f01d401f8bd101aa0aec537403f80ee01ac01f80fb01ce02543e6403f80ea01dc01f82bb27722b8201fc077007e28ba035c08100d60162040c059152601d6ac096f900b2020402f405980b201d2040c077274a1d349d683932df22fdc0768bf515d62774348892f05864a34a679589101e2f9c4658b8f17b101de0be8077177e020402c93ad1775020603b8bbf2e5a2eec028817c80ef56040be4075808a2ff200dc01f1be9004e009801b0492200202dd6f9179e03f4024c2bb009101660288049008a2f4415d80d480a3022c02296f900a201a45e080490676536c1b893a50e961d3410080d5268a224c4058059176604cc497813b05864a349668bf1288e031c2b5810b02c10166154801880a35be4022800d16a101260228a6f009200348fe8a42809329b407d877314be0cbc0248a2f2e92207444d8a61009f14f44b04049808a019c5374045808a01240068a4280930114536804914be1a4419793db14ce0fb4517976d14c1012607d8393145e01a452e803f807e1f32022c045009201441c9804e80a3012407e82bb179d013e0068b4e809b00345a14049808a01240bb839300921c34084809500ee577400c4049809a225c4658048809b022c9a24049811601143b7870d0092033402486c90d9e1ab43558327023a046431a81fb02420942024c6910d9e0c9c98f805e808b07d43b7804515de039c25c8049027a2b8c29e94bf112e232c3488b8f01661b3c57386a50e761ab41938adf009a04ec2b88ae91bee508c26e87050006375c0648af90439013644a88b70ede531c38e40499cf2039a022c57703ea1dbc022804902ee03f43488d79073603dc3e680eb01a10126022857703ea12e497b93b9112a22dc386804901621a440264049872e15dc3b7871d0e7600340248b4f009b01a45df404981660062022c3970aee07d43868591022a03340228109008212e497b94b3014a225c449889b0cc21cec3a088cb038e01d4082893106c1011608a832f00b501060848087179100fe2598a60806300345a5402f9a42000c4b1402580be00bc01f80250102009401f802f123a09a4017803f004a00c4020928d0a0d00c6134802f007e009401880419d020062018c02f007e06bca2d84651d0d00be012802f008a08da017c05f0062014c01f85ef004a1bac142828904d2052c088804f009a07e41af8049008200ba024c025007e014c01886eb00be0a24134814b009e013402882850bde07e41af81fd03fe0cec1d94041809201049f9404f8bde1bac088814b04d2017c0188289050a014c01f80252e5a0e8c0178049008202f2017cfcb005d01361ea81690262169c0178e6f16510116118803f004a059c2a98058807f02b401f85ef009e13f40128001022201143c88219046e046c0a1814f0182262c1e44045800217bc08880d7009e13f401280c2807f000427e85ef09ee035c10c8165022202bc02780250236262c0658025067613f401f85012e5a53cc230846705120ecc026812b008902be06b85ef09fa009400080510296086408880af02924982057c4f702ca057402780af0187003c08d80c2815f1e44057811b12cd035e2fd80d68197003c061c175027102b62fe80d6805b0d64016407781aa0e2c084402d8646519a00ec2dd1e15000e02f802d0242055c0a8815529b6560427983df25b60e6c3a6874b003a5764001814b02b2049c23180972b6217042b387bb275e01da00ec02d2b020074093402d82aa049c001802d015a1eec2a88096805b055400184a500a6049c0908157022604fc01682850156154c02581370346154408b402d80a6049c0aa8151028a248405e80c301f200b492740c386ba57641ab8c1104ca007205ec25f27e65ea431e8218816714f46f1405dae5a007c08f93ad07660ee41ac8357017a030c101805d02ae00842d5891908ce118c41b850280bb01742618eb880bb080c2a885ab01fe0174117817a813305fc2394045808a48ea049c1a904c64662043c4b928bd0216bd5899480df0e2428f945f05f237ba008c3350406152c94793cd03862ddc00880cb010a))) (q (ReplayFast.packedGroup 6 0x27cc7894017801a009402987f5001a558c3f2882b0bd6003c7cd913b06f2079c6fd91291c863a4c8994007802236d40078f0b223a3e6461880070fc900562f68053004a003c00881cf040a08f413281e2800f1ee43d680071f31004e0078674800b0004012800300a6003401180150fea005c0078add21f9000e006800f0051000600780110002009400f8231002633bc0538be11d922b641e68043000601543f2801b0f5a10cc03e4001801a003c012802b0006007c002800100621fd43784005801e0044ab08e3480030034ab0802d0056007c0128231001e000cbd6800d1d9200d410887e510c2576467a802f000a118c418817b072a000438a909f051a437a002c037000a1994699402f806a08443f088af0fba1fccaec80ef006e118c4188637072a0acc38a91d9119a437a016c01f005e003c008802d1d4d00c60078d06805f009400f800f002200b471a89f30add00b6012801f001a3b240088db504221f943dc87ad005a1fd4017800781ca001a017c00f1a1500b601580250006007c006800f2ac25eb2015c025001a003c00f956119ed009e008809d05de00ea011c017001e004401d82f51dbd0086007806305de0b74887401785ba0ba40444015801e26ac07880628027003c17e80d2801f0094009801f002600540078231002e040c01081231ef100861418243066a519a00bcec9001a004406f81b31c12084404e86430fca20ac01980171019004e0078015002208dc110821f0042496cbd58013021900864b18cd7020602fc09187490135005600a80212c860d040a54021801a00540078011002e007c0d98e09101a1fd404e4017801a014cab08e08802b003ca6d800f0022006411b85fd002a19fc59d820b0276005c05f8124802b003c00695610029006629a8053005d00563988b9f2349003e00a800f0372496c0018502801f00540908011066a08dc10f800f002a0044105813b00064b3c02f8015018e004411b807b050e012c04f400f8022005400189db259e00443098237063202dc105813b0006040c1dc83b3165200841e180bb1ad2194cb08800e802b005400f801700a6005600a850c800b001421a8a2a802b017c00c801507361bac0a580a2802b006400a827f018a0c9c29a837100461294231805d012e1eec08b96a30032005402e8117027e000429a80ab06e21bac08a808d2ba204041598a8c80470034ab0800d00323b24013800501de08c4048802a80333e2400c40159f120054011833b046205e449b8508804700547648027079a1f743f486eb046208640a5802b00aa008c19882d50736017a011c17906ae0dfc16a830100460a2c10b402ba13e0bfc7f640278022028200cc1a904c659c200bc01102cd00560d4809301120bfc12b89f31f6900460388011002a006400f8f89004e00e41778016803300540088be102a6493a00ac015003213e402395b329b2000c00f8103002200ac04785db024205341418bff0eb1006600a801f0022004c0068018802b005401585db01060082015c011007900560548011804a08d400a8141029a017c0088003069500a6ab083ae802b0054006801905ba0bd47c49008802b00540a0814d0052004402f40298206011c0a68003018e1d64030802c802b005433f802900be09fc0068053046617b47c48fa7003201cc17a80011ff60a347f64029802a00a433f960f00f256049c38b28802b003403881a9002900a6097829c804f01c401c82ef05ba442a00cc071002b558401c401385de02d2008c5db07f5000600093ad00020054008972d17a2297c2c8971700da2f3c0f680132cc62f2200ac1130022000400a9717179d0056008800117861b142a88203009a3ae400a853b178e04d46914015804a00ac2864013802204245e1800114be4dac1b7874b178e14eca699447178a05cc9328335174d000600a8019002200045e78013009a01641d1807714be04243bc81f5178614f407182a9112e2e9c465833500ca03d45e380dd29c5000600880190002061c5e84001802a004400c8a5f021212e43bc804d00260dc4386803f07422b842bb93eb11262254428888125c200040898553123a01c403f80ab004e4e0c5e48041069a1a342668506804f0064008810914be2f1404b8b37088211ba000c01100321c340268013002a00fc1d08a5f021212e457081a30ef20dc41fb8bc9015615dc9c18099012e00048314019ab020062009c0150026011469d80150026009c0088a5f021212e40fa80ab0e1a00fc022814715c215dc1cb93eb03464dec44c8113038a1f04079855300e22472013c011002a004c0228d3b05120132009c011002601d402682890022004c03a804d015600545e880770506019c88982392a822b841be943117922214ab8872f1b9607340eb84f109f206540b140138022009c5e88011009a00a40098ba68053004400a8ead00b6297c356832b248e2f0a009c2830496004c19a8149026604b40948321027600844b140279a76006600a8051005100560188011179601a403a401180320054008877b0796009cb968049065e0aec0668137027e5d2440d8819119622dc2ec8a6703320dbc0954049802a0f2c08a4027802a009c014cbf500b60162013c02700220054024402780322f6419783cb00221dec0139749103a226c0278116804f0f2c09f4019802a047c00c806700b2) (q (ReplayFast.packedGroup 2 0x8dc0068003000a001caec9561000e009400780110016002400e803a8017003c8af82dd22390026012803500a6004c00685e504221f74417800b05ba42fc310857f0012118c8ae91552a52156427c91588017003401a85e504221f943d68025001e21bc0059114800f00940078011002a0b7400380171d9a) (ReplayFast.packedGroup 1 0x3400080250006009c00c80210fea00141718d00800b003c88582ef21f9000e0088001004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38873 : (runProg 6 (evenMask 217) (s38873,get4 s38873 0) p38873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6289 := (m.poolC false [18, 57] [30] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 43] [30] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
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
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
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
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h26 h72 h76 h82 h84 h88 h90 h100 h102 h106 h110 h116 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s38873 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R Z7080 u118 118),(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4676,Z7782,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5588 u100 100),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2633 113),Z6468,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3733,Z7325,(R (R Z167 u12 12) u20 20)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z4839 u72 72) u100 100),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z1999,(R Z5765 u100 100),Z1999,Z1999⟩,⟨(R u113 Z2952 113),(R Z6624 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4002 u72 72),Z7571,(R u65 Z437 65)⟩,⟨Z1341,(R Z5138 u100 100),Z1341,Z1341⟩,⟨(R u106 Z2182 106),Z6000,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3162 127),Z6786,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4348,(R Z7669 u110 110),(R u79 Z657 79)⟩,⟨Z1508,(R Z5380 u100 100),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6156 u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),(R Z6899 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,Z7113,(R u65 Z27 65)⟩,⟨(R u84 Z949 84),Z4720,Z7822,(R u84 Z949 84)⟩,⟨Z1817,Z5640,Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z6530,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,Z7363,(R u65 Z233 65)⟩,⟨(R Z1177 u88 88),(R (R Z4866 u72 72) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2028,(R Z5788 u100 100),Z2028,Z2028⟩,⟨(R u106 Z3008 106),(R Z6659 u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R Z4042 u72 72),Z7598,(R u106 (R u76 Z498 76) 106)⟩,⟨Z1390,Z5169,Z1390,Z1390⟩,⟨Z2217,Z6044,Z2217,Z2217⟩,⟨Z3203,Z6823,Z3203,Z3203⟩⟩,⟨⟨Z695,Z4458,(R Z7693 u110 110),Z695⟩,⟨Z1534,Z5415,Z1534,Z1534⟩,⟨Z2479,Z6274,Z2479,Z2479⟩,⟨Z3326,Z6970,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R Z7133 u110 110),(R u1 Z44 1)⟩,⟨(R Z1048 u17 17),(R Z4767 u72 72),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1871,(R Z5671 u100 100),Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z6555 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3842,Z7425,(R u102 Z291 102)⟩,⟨(R u24 (R Z1208 u20 20) 24),(R Z4898 u72 72),(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨(R Z2056 u38 38),Z5857,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u127 Z3063 127),(R (R Z6696 u110 110) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4176,(R Z7632 u118 118),(R u76 Z593 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5315,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6088 u110 110),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u63 Z3240 63),Z6843,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4522,(R Z7723 u110 110),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5453,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),Z6312,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3395,Z6994,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3694,Z7153,(R u65 Z117 65)⟩,⟨Z1076,(R (R Z4803 u72 72) u100 100),Z1076,Z1076⟩,⟨(R u102 Z1951 102),Z5740,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u24 Z2863 24),Z6584,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z354,Z3879,Z7454,Z354⟩,⟨(R u26 Z1292 26),Z5091,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u106 Z2113 106),Z5955,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u116 Z3111 116),Z6736,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u76 Z612 76),Z4300,Z7651,(R u76 Z612 76)⟩,⟨Z1490,(R Z5353 u100 100),Z1490,Z1490⟩,⟨Z2319,Z6130,Z2319,Z2319⟩,⟨(R u127 Z3259 127),Z6868,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4568 u100 100),Z7753,(R u79 Z752 79)⟩,⟨Z1659,Z5484,Z1659,Z1659⟩,⟨(R u49 Z2546 49),Z6420,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3491,Z7030,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,Z7097,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4684,Z7790,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1772,Z5603,Z1772,Z1772⟩,⟨(R u116 Z2678 116),(R Z6488 u118 118),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u1 Z195 1),Z3745,Z7336,(R u1 Z195 1)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z4851 u72 72),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2004,(R Z5775 u100 100),Z2004,Z2004⟩,⟨(R u113 Z2958 113),Z6631,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4010 u72 72) u100 100),Z7577,(R u65 Z447 65)⟩,⟨Z1356,Z5144,Z1356,Z1356⟩,⟨(R u106 Z2186 106),Z6011,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z3166 127),Z6806,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,Z4358,(R Z7674 u110 110),Z669⟩,⟨(R u26 Z1512 26),Z5394,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6167,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),Z6931,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z7118,(R u65 Z31 65)⟩,⟨(R u84 Z953 84),Z4728,(R (R Z7828 u110 110) u118 118),(R u84 Z953 84)⟩,⟨Z1823,Z5648,Z1823,Z1823⟩,⟨(R u113 Z2743 113),Z6536,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,Z3774,Z7377,Z244⟩,⟨(R u24 Z1184 24),(R Z4879 u72 72),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2036,Z5827,Z2036,Z2036⟩,⟨(R u63 Z3023 63),Z6670,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4126,Z7607,(R u15 Z525 15)⟩,⟨(R u26 Z1395 26),Z5181,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2229,Z6063,Z2229,Z2229⟩,⟨(R Z3225 u118 118),Z6828,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z708,Z4468,Z7700,Z708⟩,⟨Z1541,(R Z5433 u100 100),Z1541,Z1541⟩,⟨(R Z2501 u110 110),(R Z6286 u118 118),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3353,Z6974,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,Z7138,(R u65 Z65 65)⟩,⟨Z1057,(R Z4788 u72 72),Z1057,Z1057⟩,⟨(R Z1894 u38 38),(R Z5712 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6564 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3858,(R Z7432 u118 118),Z300⟩,⟨(R u26 Z1242 26),(R Z4902 u72 72),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u102 Z2070 102),Z5862,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z3092 u52 52),(R Z6712 u118 118),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u76 Z600 76),Z4188,Z7636,(R u76 Z600 76)⟩,⟨Z1465,Z5322,Z1465,Z1465⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6099,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u63 Z3247 63),Z6849,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4534,(R Z7732 u118 118),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5459,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),(R Z6335 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3420,(R Z7007 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,(R Z7159 u110 110),(R u65 Z128 65)⟩,⟨(R u18 Z1082 18),(R Z4809 u72 72),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5744,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u116 Z2891 116),Z6598,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u24 Z367 24),Z3883,Z7460,(R u24 Z367 24)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5097,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2121,Z5966,Z2121,Z2121⟩,⟨Z3116,Z6741,Z3116,Z3116⟩⟩,⟨⟨(R u76 Z616 76),Z4308,Z7655,(R u76 Z616 76)⟩,⟨Z1495,Z5365,Z1495,Z1495⟩,⟨(R Z2343 u110 110),Z6136,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3264,Z6877,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z757 79),(R Z4578 u100 100),Z7762,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5496,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6435 u110 110),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3498,Z7056,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R Z7105 u118 118),(R u65 Z19 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z4694,Z7798,(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨Z1789,Z5607,Z1789,Z1789⟩,⟨(R u116 (R u84 Z2686 84) 116),Z6495,(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩⟩,⟨⟨(R u1 Z206 1),Z3756,Z7342,(R u1 Z206 1)⟩,⟨(R u24 Z1135 24),(R Z4856 u72 72),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2010,(R Z5780 u100 100),Z2010,Z2010⟩,⟨(R u26 Z2978 26),(R Z6639 u110 110),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z455,(R Z4026 u72 72),(R Z7586 u118 118),Z455⟩,⟨Z1366,(R Z5149 u100 100),Z1366,Z1366⟩,⟨Z2192,(R Z6023 u118 118),Z2192,Z2192⟩,⟨Z3185,Z6813,Z3185,Z3185⟩⟩,⟨⟨Z686,Z4366,(R Z7680 u118 118),Z686⟩,⟨Z1516,Z5405,Z1516,Z1516⟩,⟨Z2454,Z6246,Z2454,Z2454⟩,⟨(R u127 Z3300 127),(R Z6942 u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,Z7123,(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4757 u72 72),Z7836,(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1831,Z5657,Z1831,Z1831⟩,⟨Z2755,Z6542,Z2755,Z2755⟩⟩,⟨⟨(R Z270 u38 38),Z3814,(R Z7390 u118 118),(R Z270 u38 38)⟩,⟨(R u24 Z1191 24),(R Z4889 u72 72),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2040,Z5832,Z2040,Z2040⟩,⟨(R u127 Z3045 127),(R Z6676 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4142,Z7612,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u84 Z1425 84),Z5185,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2240,Z6071,Z2240,Z2240⟩,⟨(R (R Z3229 u110 110) u118 118),Z6832,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R Z719 u110 110),Z4496,(R Z7708 u110 110),(R Z719 u110 110)⟩,⟨(R Z1548 u90 90),Z5441,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2505,Z6291,Z2505,Z2505⟩,⟨Z3372,(R Z6978 u110 110),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3680,Z7144,(R Z87 u82 82)⟩,⟨Z1064,(R Z4794 u72 72),Z1064,Z1064⟩,⟨(R u102 Z1900 102),(R Z5716 u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2841 127),Z6572,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3863,(R Z7442 u118 118),(R u15 Z318 15)⟩,⟨Z1280,Z5077,Z1280,Z1280⟩,⟨Z2102,Z5867,Z2102,Z2102⟩,⟨(R Z3096 u52 52),Z6720,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u76 Z604 76),Z4270,Z7642,(R u76 Z604 76)⟩,⟨Z1469,Z5326,Z1469,Z1469⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6108,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u127 Z3251 127),Z6855,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4542,(R Z7739 u118 118),(R u79 Z744 79)⟩,⟨(R u24 Z1624 24),Z5463,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2533 113),Z6347,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,Z7015,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3719,(R Z7165 u118 118),Z141⟩,⟨(R u24 (R u18 Z1088 18) 24),(R Z4827 u72 72),(R u24 (R u18 Z1088 18) 24),(R u24 (R u18 Z1088 18) 24)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5748,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u49 Z2920 49),Z6607,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u24 Z373 24),(R Z3978 u72 72),Z7473,(R u24 Z373 24)⟩,⟨(R u26 Z1300 26),Z5101,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u106 Z2165 106),Z5982,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u63 Z3125 63),(R Z6746 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4322,Z7660,(R u15 Z621 15)⟩,⟨Z1500,Z5370,Z1500,Z1500⟩,⟨Z2351,Z6143,Z2351,Z2351⟩,⟨(R u63 Z3268 63),Z6889,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4588 u100 100),Z7769,(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5502,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),Z6446,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3506,Z7061,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,Z7109,(R u65 Z23 65)⟩,⟨(R (R Z939 u17 17) u20 20),Z4710,(R Z7810 u118 118),(R (R Z939 u17 17) u20 20)⟩,⟨(R Z1812 u100 100),(R Z5615 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2700,(R Z6519 u110 110),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z225 65),Z3761,Z7355,(R u65 Z225 65)⟩,⟨Z1168,(R (R Z4862 u72 72) u100 100),Z1168,Z1168⟩,⟨Z2019,(R Z5784 u100 100),Z2019,Z2019⟩,⟨(R u106 Z2997 106),Z6651,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4034 u72 72),Z7592,(R u76 Z486 76)⟩,⟨Z1381,(R Z5154 u100 100),Z1381,Z1381⟩,⟨Z2205,Z6028,Z2205,Z2205⟩,⟨Z3196,Z6819,Z3196,Z3196⟩⟩,⟨⟨Z691,Z4440,(R Z7687 u118 118),Z691⟩,⟨Z1520,Z5411,Z1520,Z1520⟩,⟨Z2475,Z6256,Z2475,Z2475⟩,⟨Z3320,Z6961,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,Z7129,(R u1 Z40 1)⟩,⟨Z1023,(R Z4763 u72 72),(R Z7845 u110 110),Z1023⟩,⟨(R Z1841 u52 52),Z5662,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R Z2777 u38 38),Z6548,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z281,Z3828,Z7411,Z281⟩,⟨(R u24 Z1198 24),(R Z4893 u72 72),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2050,Z5853,Z2050,Z2050⟩,⟨(R u127 Z3056 127),Z6686,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4152 u100 100),(R Z7623 u110 110),(R u79 Z551 79)⟩,⟨(R u76 Z1430 76),Z5190,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2248,Z6080,Z2248,Z2248⟩,⟨(R u63 Z3235 63),(R Z6837 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z723 u110 110),Z4510,(R Z7714 u110 110),(R Z723 u110 110)⟩,⟨(R Z1552 u90 90),Z5448,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2514 49),Z6302,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,Z6987,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3686,(R Z7148 u110 110),(R u1 Z101 1)⟩,⟨Z1071,(R Z4798 u72 72),Z1071,Z1071⟩,⟨(R u102 Z1907 102),Z5729,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2850 127),Z6580,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3873,Z7448,(R u79 Z343 79)⟩,⟨(R Z1286 u90 90),Z5085,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2108 u42 42),Z5871,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u116 Z3105 116),(R Z6727 u110 110),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z608 76),Z4282,Z7646,(R u76 Z608 76)⟩,⟨Z1479,Z5348,Z1479,Z1479⟩,⟨Z2300,Z6120,Z2300,Z2300⟩,⟨(R u127 Z3255 127),Z6863,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4550,Z7747,(R u79 Z748 79)⟩,⟨(R Z1654 u88 88),(R Z5469 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2537 113),Z6410,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3467,Z7021,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3725,(R Z7172 u118 118),(R Z163 u12 12)⟩,⟨(R u18 Z1093 18),(R Z4835 u72 72),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z1980,Z5752,Z1980,Z1980⟩,⟨(R u113 Z2940 113),Z6612,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3990 u72 72),(R Z7488 u118 118),(R u1 Z415 1)⟩,⟨(R u26 Z1304 26),Z5127,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u106 Z2172 106),Z5991,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3151 127),Z6774,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4330 u100 100),(R Z7665 u118 118),(R u79 Z646 79)⟩,⟨Z1504,(R Z5376 u100 100),Z1504,Z1504⟩,⟨(R (R Z2369 u38 38) u42 42),Z6150,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3272 63),Z6894,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z784 u12 12),Z4640,Z7777,(R Z784 u12 12)⟩,⟨(R Z1735 u38 38),Z5506,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6455,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3536,Z7071,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,Z7081,(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4678,Z7786,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1765,(R Z5598 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6474,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3739,Z7331,(R u84 (R u76 Z175 76) 84)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z4846 u72 72),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2001,(R Z5766 u100 100),Z2001,Z2001⟩,⟨(R u113 Z2953 113),Z6625,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4004 u72 72),Z7573,(R u65 Z440 65)⟩,⟨Z1343,Z5140,Z1343,Z1343⟩,⟨(R (R u106 Z2183 106) u110 110),Z6004,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u127 Z3163 127),Z6788,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4350,(R Z7671 u118 118),(R u79 Z658 79)⟩,⟨Z1509,(R Z5381 u100 100),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6162 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),Z6900,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R Z7114 u110 110),(R u65 Z28 65)⟩,⟨(R u84 Z950 84),Z4722,(R Z7823 u110 110),(R u84 Z950 84)⟩,⟨Z1819,Z5641,Z1819,Z1819⟩,⟨(R u49 Z2719 49),Z6532,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3769,Z7365,(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),(R (R Z4867 u72 72) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2029,Z5823,Z2029,Z2029⟩,⟨(R Z3013 u90 90),(R Z6660 u110 110),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z4044 u72 72),Z7600,(R u106 (R u76 Z500 76) 106)⟩,⟨Z1392,Z5171,Z1392,Z1392⟩,⟨Z2218,Z6050,Z2218,Z2218⟩,⟨Z3210,Z6824,Z3210,Z3210⟩⟩,⟨⟨Z697,Z4460,(R Z7695 u118 118),Z697⟩,⟨Z1535,Z5416,Z1535,Z1535⟩,⟨Z2497,Z6275,Z2497,Z2497⟩,⟨Z3328,Z6971,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3658,(R Z7135 u118 118),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1051,(R Z4784 u72 72),Z1051,Z1051⟩,⟨Z1886,Z5698,Z1886,Z1886⟩,⟨(R u63 Z2815 63),(R Z6556 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z292 102),Z3845,Z7426,(R u102 Z292 102)⟩,⟨Z1235,(R Z4899 u72 72),Z1235,Z1235⟩,⟨(R u102 Z2058 102),Z5858,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3068,(R Z6699 u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z594 76),Z4178,Z7633,(R u76 Z594 76)⟩,⟨Z1447,Z5316,Z1447,Z1447⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6095 u118 118),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u63 Z3241 63),(R Z6844 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4524,(R Z7725 u118 118),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5454 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),Z6316,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3397,Z6996,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3697,(R Z7154 u110 110),(R u65 Z118 65)⟩,⟨(R u24 (R u18 Z1077 18) 24),(R Z4805 u72 72),(R u24 (R u18 Z1077 18) 24),(R u24 (R u18 Z1077 18) 24)⟩,⟨(R u102 Z1954 102),Z5741,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u24 Z2874 24),(R Z6588 u110 110),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u24 Z359 24),Z3880,Z7456,(R u24 Z359 24)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R Z5092 u100 100),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R u106 Z2115 106),Z5956,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u116 Z3112 116),Z6737,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u76 Z613 76),Z4302,Z7652,(R u76 Z613 76)⟩,⟨Z1491,Z5360,Z1491,Z1491⟩,⟨Z2339,Z6131,Z2339,Z2339⟩,⟨(R u127 Z3260 127),Z6869,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4572 u100 100),Z7754,(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5485,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),Z6424,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,(R (R Z7032 u110 110) u118 118),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,Z7098,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4686,(R (R Z7792 u110 110) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1786,Z5604,Z1786,Z1786⟩,⟨(R u116 (R u84 Z2680 84) 116),Z6491,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩⟩,⟨⟨(R u1 Z199 1),Z3746,Z7338,(R u1 Z199 1)⟩,⟨Z1129,(R Z4853 u72 72),Z1129,Z1129⟩,⟨Z2006,(R Z5776 u100 100),Z2006,Z2006⟩,⟨Z2961,Z6634,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4012 u72 72) u100 100),Z7578,(R u65 Z449 65)⟩,⟨Z1362,Z5145,Z1362,Z1362⟩,⟨(R (R u106 Z2187 106) u110 110),Z6012,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3175,Z6808,Z3175,Z3175⟩⟩,⟨⟨Z671,Z4360,(R Z7676 u118 118),Z671⟩,⟨(R u26 Z1513 26),Z5395,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6168,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),Z6935,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,Z7120,(R u65 Z32 65)⟩,⟨Z960,Z4732,(R Z7829 u110 110),Z960⟩,⟨Z1825,Z5649,Z1825,Z1825⟩,⟨(R u113 Z2744 113),Z6538,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3810,Z7378,Z247⟩,⟨(R u24 Z1185 24),(R Z4880 u72 72),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2037,Z5828,Z2037,Z2037⟩,⟨(R u63 Z3024 63),Z6671,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4128,(R Z7608 u110 110),(R u15 Z529 15)⟩,⟨(R u26 Z1398 26),Z5182,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2236,Z6064,Z2236,Z2236⟩,⟨(R Z3226 u110 110),Z6829,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z711,Z4470,(R Z7701 u110 110),Z711⟩,⟨Z1542,Z5437,Z1542,Z1542⟩,⟨(R Z2502 u110 110),(R Z6287 u118 118),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3355,Z6975,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,Z7140,(R u65 Z66 65)⟩,⟨Z1058,(R (R Z4789 u72 72) u100 100),Z1058,Z1058⟩,⟨(R Z1896 u38 38),(R Z5713 u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2834 127),Z6566,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3860,Z7433,(R u15 Z308 15)⟩,⟨Z1273,(R Z4903 u72 72),Z1273,Z1273⟩,⟨(R (R Z2081 u72 72) u100 100),Z5863,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R Z3093 u52 52),Z6713,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u76 Z601 76),Z4254,Z7638,(R u76 Z601 76)⟩,⟨Z1466,Z5323,Z1466,Z1466⟩,⟨(R u76 Z2275 76),Z6100,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3248 127),Z6851,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4536,Z7734,(R u15 Z741 15)⟩,⟨Z1606,Z5460,Z1606,Z1606⟩,⟨(R u113 Z2530 113),(R Z6336 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3451,Z7008,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3704,(R Z7161 u118 118),(R u65 Z129 65)⟩,⟨(R u18 Z1083 18),(R Z4810 u72 72),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5745,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u116 Z2902 116),Z6599,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u24 Z369 24),Z3884,Z7469,(R u24 Z369 24)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z5098,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2125,Z5967,Z2125,Z2125⟩,⟨(R u116 Z3117 116),Z6742,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z617 76),Z4310,(R Z7656 u110 110),(R u76 Z617 76)⟩,⟨Z1496,Z5367,Z1496,Z1496⟩,⟨(R Z2344 u110 110),Z6137,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3265 63),(R (R Z6879 u110 110) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z758,(R Z4580 u100 100),(R (R Z7764 u110 110) u118 118),Z758⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5497,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6436 u110 110),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3500,Z7057,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,Z7106,(R u65 Z20 65)⟩,⟨Z917,Z4696,Z7802,Z917⟩,⟨Z1791,(R Z5609 u100 100),Z1791,Z1791⟩,⟨(R u116 (R u84 Z2688 84) 116),Z6514,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩⟩,⟨⟨(R u1 Z207 1),Z3758,Z7346,(R u1 Z207 1)⟩,⟨(R u24 Z1136 24),(R Z4857 u72 72),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2013,(R Z5781 u100 100),Z2013,Z2013⟩,⟨(R Z2986 u42 42),(R Z6640 u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z459,(R Z4028 u72 72),Z7587,Z459⟩,⟨Z1367,(R Z5151 u100 100),Z1367,Z1367⟩,⟨Z2193,(R Z6024 u118 118),Z2193,Z2193⟩,⟨Z3186,(R Z6816 u118 118),Z3186,Z3186⟩⟩,⟨⟨Z688,Z4426,Z7681,Z688⟩,⟨(R u26 Z1517 26),Z5406,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2465,Z6250,Z2465,Z2465⟩,⟨Z3316,(R Z6944 u118 118),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R Z7124 u110 110),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z4758 u72 72) u100 100),(R Z7839 u110 110),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1833,Z5659,Z1833,Z1833⟩,⟨Z2768,Z6543,Z2768,Z2768⟩⟩,⟨⟨(R Z271 u38 38),Z3816,Z7391,(R Z271 u38 38)⟩,⟨(R u24 Z1192 24),(R Z4890 u72 72),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2047,Z5833,Z2047,Z2047⟩,⟨(R u127 Z3049 127),(R Z6682 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4144,Z7613,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1426 76),Z5187,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2241,Z6072,Z2241,Z2241⟩,⟨(R u63 Z3232 63),Z6833,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z720 u110 110),Z4498,(R Z7710 u118 118),(R Z720 u110 110)⟩,⟨(R Z1549 u90 90),Z5442,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2509 49),Z6292,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3373,(R Z6980 u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3682,Z7145,Z88⟩,⟨Z1065,(R Z4795 u72 72),Z1065,Z1065⟩,⟨(R u102 Z1901 102),Z5726,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2846 127),Z6575,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3864,Z7443,(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),(R Z5078 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2104 u42 42),Z5868,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3097 u52 52),Z6721,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u76 Z605 76),Z4272,Z7643,(R u76 Z605 76)⟩,⟨Z1470,Z5341,Z1470,Z1470⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6110,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨(R u127 Z3252 127),Z6858,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4544,Z7740,(R u79 Z745 79)⟩,⟨Z1629,(R Z5465 u100 100),Z1629,Z1629⟩,⟨(R u113 Z2534 113),Z6348,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,Z7017,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z148,Z3721,Z7166,Z148⟩,⟨(R u24 (R u18 Z1089 18) 24),(R (R Z4828 u72 72) u100 100),(R u24 (R u18 Z1089 18) 24),(R u24 (R u18 Z1089 18) 24)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z5749,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u49 Z2921 49),Z6608,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z375,(R Z3980 u72 72),(R Z7479 u110 110),Z375⟩,⟨(R u26 Z1301 26),Z5116,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u106 Z2166 106),Z5983,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u63 Z3127 63),Z6747,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4324,Z7661,(R u15 Z622 15)⟩,⟨(R u26 Z1501 26),Z5371,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2352,Z6144,Z2352,Z2352⟩,⟨(R u63 Z3269 63),Z6890,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4634,Z7771,(R u15 Z766 15)⟩,⟨Z1712,Z5503,Z1712,Z1712⟩,⟨Z2594,Z6448,Z2594,Z2594⟩,⟨Z3517,Z7063,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,Z7110,(R u65 Z24 65)⟩,⟨(R (R Z940 u17 17) u20 20),Z4712,Z7811,(R (R Z940 u17 17) u20 20)⟩,⟨(R Z1813 u100 100),(R Z5616 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2701 49),(R Z6526 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,Z7357,(R u65 Z226 65)⟩,⟨Z1171,(R (R Z4863 u72 72) u100 100),Z1171,Z1171⟩,⟨Z2024,(R Z5785 u100 100),Z2024,Z2024⟩,⟨Z3002,Z6652,Z3002,Z3002⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z4036 u72 72),(R Z7593 u110 110),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1382,(R Z5155 u100 100),Z1382,Z1382⟩,⟨Z2210,Z6030,Z2210,Z2210⟩,⟨Z3197,Z6820,Z3197,Z3197⟩⟩,⟨⟨Z692,Z4448,Z7688,Z692⟩,⟨Z1528,Z5412,Z1528,Z1528⟩,⟨Z2476,Z6260,Z2476,Z2476⟩,⟨Z3323,Z6966,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3652,Z7130,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1025,(R Z4764 u72 72),(R Z7848 u118 118),Z1025⟩,⟨(R Z1842 u52 52),(R Z5668 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2778 u38 38),Z6551,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3829,Z7413,(R u102 Z282 102)⟩,⟨(R u24 Z1202 24),(R Z4894 u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2051 u38 38),Z5854,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u127 Z3057 127),Z6687,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4168,(R Z7625 u118 118),(R u79 Z555 79)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5191,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2250,Z6082,Z2250,Z2250⟩,⟨(R u63 Z3237 63),Z6838,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4512,(R Z7716 u118 118),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5450,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),Z6304,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3380,(R Z6988 u110 110),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R Z7150 u118 118),(R u1 Z104 1)⟩,⟨Z1072,(R Z4800 u72 72),Z1072,Z1072⟩,⟨Z1911,Z5730,Z1911,Z1911⟩,⟨(R u127 Z2852 127),Z6581,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3874,(R Z7449 u110 110),(R u79 Z344 79)⟩,⟨Z1287,Z5086,Z1287,Z1287⟩,⟨Z2109,Z5872,Z2109,Z2109⟩,⟨(R u116 Z3106 116),(R Z6729 u118 118),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u76 Z609 76),Z4292,Z7647,(R u76 Z609 76)⟩,⟨Z1480,Z5349,Z1480,Z1480⟩,⟨Z2303,Z6124,Z2303,Z2303⟩,⟨(R u127 Z3256 127),Z6864,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4552,Z7749,(R u79 Z749 79)⟩,⟨Z1655,(R Z5470 u100 100),Z1655,Z1655⟩,⟨(R u113 Z2538 113),Z6411,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3472,Z7026,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3726,Z7296,(R Z164 u20 20)⟩,⟨(R u18 Z1094 18),(R Z4836 u72 72),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1989,(R Z5762 u100 100),Z1989,Z1989⟩,⟨(R u113 Z2943 113),(R Z6615 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3992 u72 72),Z7567,(R u1 Z424 1)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z5128 u100 100),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R u106 Z2176 106),Z5992,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z3152 127),Z6778,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4332 u100 100),Z7666,(R u79 Z647 79)⟩,⟨(R u26 Z1505 26),(R Z5377 u100 100),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6151,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3273 63),Z6895,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4642,(R Z7778 u110 110),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1736 u42 42),Z5507,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6456,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3538,Z7072,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z7095,(R u1 Z5 1)⟩,⟨(R u79 Z794 79),Z4680,(R Z7787 u110 110),(R u79 Z794 79)⟩,⟨Z1770,Z5600,Z1770,Z1770⟩,⟨(R u113 Z2635 113),Z6476,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3741,Z7333,(R u84 (R u76 Z181 76) 84)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z4847 u72 72),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2002,(R Z5767 u100 100),Z2002,Z2002⟩,⟨(R u113 Z2955 113),Z6627,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4006 u72 72),(R Z7574 u110 110),(R u65 Z441 65)⟩,⟨Z1349,Z5142,Z1349,Z1349⟩,⟨(R (R u106 Z2184 106) u110 110),Z6007,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u127 Z3164 127),(R Z6789 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4354,Z7672,(R u79 Z659 79)⟩,⟨Z1510,Z5391,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6163 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),Z6920,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R Z7116 u118 118),(R u65 Z29 65)⟩,⟨(R u84 Z951 84),Z4724,(R Z7825 u118 118),(R u84 Z951 84)⟩,⟨Z1820,Z5643,Z1820,Z1820⟩,⟨(R u113 Z2738 113),Z6534,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3771,Z7369,(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),(R Z4877 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2030,Z5824,Z2030,Z2030⟩,⟨Z3018,(R Z6667 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u106 Z503 106),(R Z4046 u72 72),(R Z7601 u110 110),(R u106 Z503 106)⟩,⟨Z1393,Z5178,Z1393,Z1393⟩,⟨Z2223,Z6056,Z2223,Z2223⟩,⟨Z3216,(R Z6825 u110 110),Z3216,Z3216⟩⟩,⟨⟨Z702,Z4462,Z7696,Z702⟩,⟨Z1536,Z5431,Z1536,Z1536⟩,⟨Z2498,Z6276,Z2498,Z2498⟩,⟨Z3351,Z6972,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,Z7136,(R u65 Z62 65)⟩,⟨Z1052,(R Z4786 u72 72),Z1052,Z1052⟩,⟨(R Z1892 u38 38),(R Z5709 u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2820 63),(R Z6562 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u102 Z293 102),Z3847,Z7427,(R u102 Z293 102)⟩,⟨(R u26 Z1236 26),(R Z4900 u72 72),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u102 Z2059 102),Z5859,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3071,(R Z6700 u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z595 76),Z4184,Z7634,(R u76 Z595 76)⟩,⟨Z1452,(R Z5317 u100 100),Z1452,Z1452⟩,⟨(R u106 Z2269 106),(R Z6096 u118 118),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u63 Z3242 63),(R Z6846 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4530,Z7726,(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5456,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6330,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3417,(R Z6999 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3699,(R Z7156 u118 118),(R u65 Z126 65)⟩,⟨(R u24 Z1080 24),(R Z4807 u72 72),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u102 Z1957 102),Z5742,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u24 Z2875 24),(R Z6595 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u24 Z365 24),Z3881,(R Z7457 u110 110),(R u24 Z365 24)⟩,⟨(R u26 Z1294 26),Z5094,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u106 Z2116 106),Z5959,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u116 Z3114 116),Z6738,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u76 Z614 76),Z4304,Z7653,(R u76 Z614 76)⟩,⟨Z1492,Z5362,Z1492,Z1492⟩,⟨Z2341,Z6132,Z2341,Z2341⟩,⟨(R u127 Z3261 127),(R Z6874 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4574 u100 100),(R Z7759 u110 110),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5486,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6430,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3495,(R Z7033 u110 110),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,Z7100,(R u1 Z14 1)⟩,⟨(R u26 (R u18 Z881 18) 26),Z4688,(R Z7793 u110 110),(R u26 (R u18 Z881 18) 26)⟩,⟨Z1787,Z5605,Z1787,Z1787⟩,⟨(R u116 (R u84 Z2682 84) 116),Z6492,(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3747,(R Z7339 u110 110),(R u1 Z200 1)⟩,⟨(R u24 Z1130 24),(R Z4854 u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2007,(R Z5778 u100 100),Z2007,Z2007⟩,⟨Z2965,Z6635,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),(R Z4018 u72 72),Z7581,(R u65 Z450 65)⟩,⟨Z1363,Z5146,Z1363,Z1363⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6015 u110 110),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z3177,Z6809,Z3177,Z3177⟩⟩,⟨⟨Z678,Z4362,Z7677,Z678⟩,⟨Z1514,Z5396,Z1514,Z1514⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6242,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3298 127),Z6939,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,Z7121,(R u65 Z34 65)⟩,⟨Z969,(R Z4752 u72 72),(R Z7832 u118 118),Z969⟩,⟨Z1827,Z5650,Z1827,Z1827⟩,⟨(R u113 Z2745 113),Z6539,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z258,Z3811,Z7382,Z258⟩,⟨(R u24 Z1186 24),(R Z4881 u72 72),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2038,Z5829,Z2038,Z2038⟩,⟨(R u63 Z3025 63),Z6672,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4130,(R Z7610 u118 118),(R u15 Z531 15)⟩,⟨Z1401,Z5183,Z1401,Z1401⟩,⟨Z2237,Z6067,Z2237,Z2237⟩,⟨(R (R Z3227 u110 110) u118 118),Z6830,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨Z714,Z4472,(R Z7703 u118 118),Z714⟩,⟨Z1546,Z5439,Z1546,Z1546⟩,⟨(R Z2503 u110 110),Z6289,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3357,Z6976,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R Z7141 u110 110),(R u65 Z68 65)⟩,⟨Z1059,(R Z4791 u72 72),Z1059,Z1059⟩,⟨Z1897,(R Z5714 u100 100),Z1897,Z1897⟩,⟨(R u127 Z2837 127),Z6567,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3861,Z7437,(R u15 Z309 15)⟩,⟨Z1274,Z5073,Z1274,Z1274⟩,⟨Z2083,Z5864,Z2083,Z2083⟩,⟨Z3094,Z6718,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z602 76),Z4256,(R Z7639 u110 110),(R u76 Z602 76)⟩,⟨Z1467,Z5324,Z1467,Z1467⟩,⟨(R u76 Z2278 76),Z6106,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3249 127),(R Z6852 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4538,Z7736,(R u79 Z742 79)⟩,⟨(R u24 Z1617 24),Z5461,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2531 113),(R Z6343 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,Z7011,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,Z7162,(R u65 Z130 65)⟩,⟨Z1086,(R Z4811 u72 72),Z1086,Z1086⟩,⟨(R (R u102 Z1973 102) u118 118),Z5746,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6600,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u24 Z370 24),Z3885,(R Z7470 u110 110),(R u24 Z370 24)⟩,⟨(R u26 Z1298 26),Z5099,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2135,Z5968,Z2135,Z2135⟩,⟨Z3120,Z6743,Z3120,Z3120⟩⟩,⟨⟨Z618,Z4318,(R Z7658 u118 118),Z618⟩,⟨Z1497,Z5368,Z1497,Z1497⟩,⟨(R Z2345 u110 110),Z6139,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3266 63),(R Z6880 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4582 u100 100),(R Z7765 u110 110),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5498,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6442 u118 118),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3501,Z7058,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7107,(R u65 Z21 65)⟩,⟨Z936,Z4698,Z7807,Z936⟩,⟨Z1808,(R Z5613 u100 100),Z1808,Z1808⟩,⟨(R u116 (R u84 Z2691 84) 116),Z6516,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3759,(R Z7351 u118 118),(R u1 Z213 1)⟩,⟨Z1155,(R Z4858 u72 72),Z1155,Z1155⟩,⟨Z2015,(R Z5782 u100 100),Z2015,Z2015⟩,⟨Z2992,(R Z6647 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u26 Z465 26),(R Z4030 u72 72),Z7588,(R u26 Z465 26)⟩,⟨Z1369,(R Z5152 u100 100),Z1369,Z1369⟩,⟨Z2203,Z6026,Z2203,Z2203⟩,⟨Z3194,Z6817,Z3194,Z3194⟩⟩,⟨⟨Z689,Z4428,(R (R Z7683 u110 110) u118 118),Z689⟩,⟨(R u26 Z1518 26),Z5408,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2467,Z6254,Z2467,Z2467⟩,⟨Z3317,Z6945,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3647,(R Z7126 u118 118),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4760 u72 72),(R Z7842 u118 118),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1836,Z5660,Z1836,Z1836⟩,⟨Z2775,Z6544,Z2775,Z2775⟩⟩,⟨⟨(R Z272 u38 38),Z3817,(R Z7394 u110 110),(R Z272 u38 38)⟩,⟨(R u24 Z1196 24),(R Z4891 u72 72),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2048,Z5834,Z2048,Z2048⟩,⟨(R u127 Z3050 127),(R Z6683 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4146,(R Z7616 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5188,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2242,Z6075,Z2242,Z2242⟩,⟨(R u63 Z3233 63),Z6834,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z721 u110 110),Z4500,Z7712,(R Z721 u110 110)⟩,⟨Z1550,Z5443,Z1550,Z1550⟩,⟨(R u49 Z2510 49),Z6298,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,Z6981,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,Z7146,(R u1 Z91 1)⟩,⟨Z1069,(R Z4796 u72 72),Z1069,Z1069⟩,⟨(R u102 Z1905 102),Z5727,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2847 127),Z6576,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3866,Z7445,(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),Z5083,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2105 u42 42),Z5869,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u116 Z3099 116),Z6724,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4274 u100 100),Z7644,(R u76 Z606 76)⟩,⟨Z1471,(R Z5342 u100 100),Z1471,Z1471⟩,⟨(R u76 Z2287 76),Z6112,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3253 127),(R Z6859 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4546,Z7743,(R u79 Z746 79)⟩,⟨Z1645,(R Z5467 u100 100),Z1645,Z1645⟩,⟨(R u113 Z2535 113),Z6404,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3463,(R Z7018 u110 110),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z154,Z3722,(R (R Z7168 u110 110) u118 118),Z154⟩,⟨(R u24 Z1091 24),(R Z4832 u72 72),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z1977,Z5750,Z1977,Z1977⟩,⟨(R u49 Z2929 49),Z6610,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z406,(R Z3986 u72 72),(R Z7481 u118 118),Z406⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z5117 u100 100),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R u106 Z2170 106),Z5984,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3128 63),Z6769,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4326,Z7662,(R u15 Z634 15)⟩,⟨Z1502,Z5372,Z1502,Z1502⟩,⟨Z2358,Z6147,Z2358,Z2358⟩,⟨(R u63 Z3270 63),Z6892,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4636,Z7775,(R u15 Z767 15)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5504,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2610 49),Z6452,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3519,(R Z7064 u110 110),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,Z7111,(R u65 Z25 65)⟩,⟨(R (R Z941 u17 17) u20 20),Z4714,(R Z7814 u110 110),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z1814 u100 100),Z5628,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2705 49),(R Z6527 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R Z7360 u118 118),(R u65 Z227 65)⟩,⟨Z1174,(R (R Z4864 u72 72) u100 100),Z1174,Z1174⟩,⟨Z2025,(R Z5786 u100 100),Z2025,Z2025⟩,⟨(R u106 Z3003 106),Z6655,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4038 u72 72),(R Z7595 u118 118),(R u106 Z492 106)⟩,⟨Z1388,(R Z5156 u100 100),Z1388,Z1388⟩,⟨Z2212,Z6031,Z2212,Z2212⟩,⟨Z3200,Z6821,Z3200,Z3200⟩⟩,⟨⟨Z693,Z4452,Z7690,Z693⟩,⟨Z1529,Z5413,Z1529,Z1529⟩,⟨Z2477,Z6263,Z2477,Z2477⟩,⟨Z3324,(R Z6967 u110 110),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3653,Z7131,(R u1 Z42 1)⟩,⟨(R Z1045 u17 17),(R Z4765 u72 72),(R (R Z7851 u110 110) u118 118),(R Z1045 u17 17)⟩,⟨(R Z1843 u52 52),(R Z5669 u100 100),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2779 u38 38),Z6552,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z283 102),Z3830,Z7422,(R u102 Z283 102)⟩,⟨(R u24 (R Z1204 u20 20) 24),(R Z4896 u72 72),(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨(R Z2052 u38 38),Z5855,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 Z3061 127),Z6688,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4172,Z7626,(R u79 Z556 79)⟩,⟨(R u84 Z1438 84),Z5192,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2259,Z6083,Z2259,Z2259⟩,⟨(R u63 Z3238 63),Z6839,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4514 u100 100),Z7717,(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5451,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),Z6310,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3392,(R Z6990 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,Z7151,(R u65 Z115 65)⟩,⟨Z1074,(R Z4801 u72 72),Z1074,Z1074⟩,⟨Z1913,Z5731,Z1913,Z1913⟩,⟨Z2855,Z6582,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),Z3875,(R Z7451 u118 118),(R u79 Z346 79)⟩,⟨(R u26 (R u18 Z1290 18) 26),Z5087,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R u106 Z2110 106),Z5874,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u116 Z3108 116),Z6730,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u76 Z610 76),Z4294,(R Z7648 u110 110),(R u76 Z610 76)⟩,⟨Z1481,Z5350,Z1481,Z1481⟩,⟨Z2304,Z6126,Z2304,Z2304⟩,⟨(R u127 Z3257 127),(R Z6865 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4558 u100 100),(R Z7750 u110 110),(R u79 Z750 79)⟩,⟨(R Z1656 u88 88),(R Z5471 u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2540 113),Z6412,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,(R Z7027 u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3727,Z7320,(R (R Z165 u12 12) u20 20)⟩,⟨(R u18 Z1095 18),(R Z4837 u72 72),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z1990,(R Z5763 u100 100),Z1990,Z1990⟩,⟨(R u113 Z2946 113),(R Z6616 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3998 u72 72),Z7568,(R u1 Z426 1)⟩,⟨(R u26 (R u18 Z1306 18) 26),Z5135,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R u106 Z2177 106),Z5996,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u127 Z3153 127),Z6781,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4338,Z7667,(R u79 Z648 79)⟩,⟨(R u26 Z1506 26),(R Z5378 u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6152,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3274 63),Z6896,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4644,(R Z7780 u118 118),(R u79 Z787 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5508,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6460,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3546,Z7075,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3578,Z7096,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4682,(R Z7789 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1771,Z5602,Z1771,Z1771⟩,⟨(R u113 Z2636 113),(R Z6487 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z194,Z3742,Z7335,Z194⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z4849 u72 72) u100 100),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2003,(R Z5774 u100 100),Z2003,Z2003⟩,⟨(R u113 Z2956 113),Z6628,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4008 u72 72),(R Z7576 u118 118),(R u65 Z446 65)⟩,⟨Z1355,Z5143,Z1355,Z1355⟩,⟨(R (R u106 Z2185 106) u110 110),Z6008,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u127 Z3165 127),(R Z6791 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4356,Z7673,(R u79 Z660 79)⟩,⟨(R u26 Z1511 26),Z5393,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6164 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),(R Z6930 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7117,(R u65 Z30 65)⟩,⟨(R u84 Z952 84),Z4726,Z7826,(R u84 Z952 84)⟩,⟨Z1822,Z5647,Z1822,Z1822⟩,⟨(R u113 Z2739 113),Z6535,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,Z7376,(R u65 Z239 65)⟩,⟨Z1181,(R Z4878 u72 72),Z1181,Z1181⟩,⟨Z2035,Z5825,Z2035,Z2035⟩,⟨(R u63 Z3019 63),(R Z6668 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z512,(R Z4048 u72 72),Z7604,Z512⟩,⟨Z1394,Z5179,Z1394,Z1394⟩,⟨Z2224,Z6062,Z2224,Z2224⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6827 u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z705,Z4464,Z7698,Z705⟩,⟨Z1540,Z5432,Z1540,Z1540⟩,⟨Z2499,(R Z6280 u110 110),Z2499,Z2499⟩,⟨Z3352,Z6973,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,Z7137,(R u65 Z63 65)⟩,⟨Z1053,(R Z4787 u72 72),Z1053,Z1053⟩,⟨(R Z1893 u38 38),(R Z5711 u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2823 63),(R Z6563 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z294 u72 72),Z3854,Z7429,(R Z294 u72 72)⟩,⟨(R u26 Z1241 26),(R Z4901 u72 72),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2064,Z5860,Z2064,Z2064⟩,⟨Z3087,(R Z6711 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z599 76),Z4186,Z7635,(R u76 Z599 76)⟩,⟨Z1464,Z5321,Z1464,Z1464⟩,⟨(R u106 Z2271 106),Z6098,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u63 Z3244 63),Z6847,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4532,(R (R Z7728 u110 110) u118 118),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5458,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6332,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3418,Z7000,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,Z7157,(R u65 Z127 65)⟩,⟨(R u18 Z1081 18),(R Z4808 u72 72),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u102 Z1963 102),Z5743,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2880 u52 52),(R Z6596 u118 118),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z366,Z3882,(R Z7459 u118 118),Z366⟩,⟨(R u26 Z1295 26),Z5096,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u106 Z2119 106),Z5960,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u116 Z3115 116),Z6740,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u76 Z615 76),Z4306,Z7654,(R u76 Z615 76)⟩,⟨Z1494,(R Z5363 u100 100),Z1494,Z1494⟩,⟨(R Z2342 u110 110),Z6135,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3263 127),(R Z6876 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4576 u100 100),(R Z7761 u118 118),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5495,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),Z6432,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,(R Z7036 u118 118),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3593,Z7102,(R (R u1 Z18 1) u17 17)⟩,⟨(R u26 (R u18 Z882 18) 26),Z4692,(R Z7796 u118 118),(R u26 (R u18 Z882 18) 26)⟩,⟨Z1788,Z5606,Z1788,Z1788⟩,⟨(R u116 Z2684 116),Z6494,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3749,(R Z7341 u118 118),(R u1 Z201 1)⟩,⟨(R u24 Z1133 24),(R Z4855 u72 72),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2009,(R Z5779 u100 100),Z2009,Z2009⟩,⟨Z2966,Z6636,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z452 65),(R Z4020 u72 72),Z7583,(R u65 Z452 65)⟩,⟨Z1364,Z5147,Z1364,Z1364⟩,⟨Z2191,(R Z6016 u110 110),Z2191,Z2191⟩,⟨Z3182,Z6811,Z3182,Z3182⟩⟩,⟨⟨Z684,Z4364,(R Z7678 u110 110),Z684⟩,⟨Z1515,Z5404,Z1515,Z1515⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6244,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3299 127),Z6941,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z7122,Z35⟩,⟨(R u84 Z1004 84),(R Z4753 u72 72),(R Z7833 u110 110),(R u84 Z1004 84)⟩,⟨Z1829,(R Z5653 u100 100),Z1829,Z1829⟩,⟨(R Z2750 u118 118),Z6540,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z261,Z3813,(R Z7388 u110 110),Z261⟩,⟨(R u24 Z1190 24),(R Z4882 u72 72),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2039,Z5831,Z2039,Z2039⟩,⟨(R u63 Z3037 63),(R Z6674 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4140,Z7611,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1407 26),Z5184,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2238,Z6068,Z2238,Z2238⟩,⟨(R (R Z3228 u110 110) u118 118),Z6831,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨Z718,Z4492,Z7707,Z718⟩,⟨(R Z1547 u90 90),Z5440,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2504 u110 110),Z6290,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3359,Z6977,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R Z7143 u118 118),(R u65 Z70 65)⟩,⟨Z1063,(R Z4793 u72 72),Z1063,Z1063⟩,⟨(R u102 Z1899 102),(R Z5715 u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2840 127),Z6568,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3862,Z7439,(R u15 Z315 15)⟩,⟨Z1277,Z5075,Z1277,Z1277⟩,⟨Z2095,Z5865,Z2095,Z2095⟩,⟨(R Z3095 u52 52),Z6719,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u76 Z603 76),Z4266,(R Z7641 u118 118),(R u76 Z603 76)⟩,⟨Z1468,Z5325,Z1468,Z1468⟩,⟨(R u106 Z2280 106),Z6107,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u127 Z3250 127),(R Z6854 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4540,(R Z7737 u110 110),(R u79 Z743 79)⟩,⟨(R u24 Z1623 24),Z5462,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2532 113),(R Z6344 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,(R Z7012 u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z139,Z3716,(R Z7163 u110 110),Z139⟩,⟨(R u24 (R u18 Z1087 18) 24),(R Z4812 u72 72),(R u24 (R u18 Z1087 18) 24),(R u24 (R u18 Z1087 18) 24)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z5747,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨Z2912,Z6603,Z2912,Z2912⟩⟩,⟨⟨(R u24 Z372 24),Z3886,(R Z7472 u118 118),(R u24 Z372 24)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z5100,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R u106 Z2164 106),Z5972,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3124,(R Z6744 u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z619 15),Z4320,Z7659,(R u15 Z619 15)⟩,⟨Z1499,Z5369,Z1499,Z1499⟩,⟨Z2347,Z6140,Z2347,Z2347⟩,⟨(R u63 Z3267 63),(R Z6883 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4584 u100 100),(R Z7768 u118 118),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5500,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6444 u118 118),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3505,Z7060,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z7108,(R u65 Z22 65)⟩,⟨(R (R Z938 u17 17) u20 20),Z4708,(R Z7808 u110 110),(R (R Z938 u17 17) u20 20)⟩,⟨Z1809,(R Z5614 u100 100),Z1809,Z1809⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z6518 u110 110),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,Z7352,(R u65 Z221 65)⟩,⟨Z1167,(R (R Z4860 u72 72) u100 100),Z1167,Z1167⟩,⟨Z2016,(R Z5783 u100 100),Z2016,Z2016⟩,⟨(R u106 Z2994 106),(R Z6648 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4032 u72 72),Z7590,(R (R Z481 u12 12) u42 42)⟩,⟨Z1371,(R Z5153 u100 100),Z1371,Z1371⟩,⟨Z2204,Z6027,Z2204,Z2204⟩,⟨Z3195,Z6818,Z3195,Z3195⟩⟩,⟨⟨Z690,(R Z4432 u100 100),(R Z7684 u110 110),Z690⟩,⟨(R u26 Z1519 26),Z5409,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2469,Z6255,Z2469,Z2469⟩,⟨Z3318,Z6959,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,Z7127,(R u1 Z39 1)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),(R Z4762 u72 72),(R (R Z7844 u110 110) u118 118),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨(R Z1839 u52 52),Z5661,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2776 u38 38),Z6547,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z273 u38 38),Z3823,(R Z7397 u118 118),(R Z273 u38 38)⟩,⟨(R u24 Z1197 24),(R Z4892 u72 72),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2049,Z5835,Z2049,Z2049⟩,⟨(R u127 Z3051 127),(R Z6684 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4148,Z7617,(R u79 Z550 79)⟩,⟨(R u84 Z1429 84),Z5189,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2247,Z6079,Z2247,Z2247⟩,⟨(R u63 Z3234 63),(R Z6835 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z722 u110 110),Z4502,Z7713,(R Z722 u110 110)⟩,⟨(R Z1551 u90 90),(R Z5444 u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2511 49),Z6300,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3376,Z6985,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,Z7147,(R u1 Z92 1)⟩,⟨Z1070,(R Z4797 u72 72),Z1070,Z1070⟩,⟨(R u102 Z1906 102),Z5728,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2849 127),Z6579,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3868,Z7446,(R u79 Z341 79)⟩,⟨(R Z1285 u90 90),Z5084,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2107 u42 42),Z5870,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3100,Z6726,Z3100,Z3100⟩⟩,⟨⟨(R u76 Z607 76),(R Z4276 u100 100),Z7645,(R u76 Z607 76)⟩,⟨Z1478,Z5344,Z1478,Z1478⟩,⟨Z2295,Z6118,Z2295,Z2295⟩,⟨(R u127 Z3254 127),Z6862,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4548,(R Z7744 u110 110),(R u79 Z747 79)⟩,⟨(R Z1653 u88 88),(R Z5468 u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2536 113),Z6406,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,(R Z7020 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3724,(R Z7169 u110 110),(R (R Z162 u12 12) u20 20)⟩,⟨(R u24 Z1092 24),(R Z4834 u72 72),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z1978,Z5751,Z1978,Z1978⟩,⟨(R u49 Z2932 49),Z6611,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3988 u72 72),Z7482,(R u1 Z414 1)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z5123,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R u106 Z2171 106),Z5990,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3140 63),Z6772,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4328,(R Z7663 u110 110),(R u79 Z645 79)⟩,⟨Z1503,(R Z5374 u100 100),Z1503,Z1503⟩,⟨Z2364,Z6148,Z2364,Z2364⟩,⟨(R u63 Z3271 63),Z6893,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4638,Z7776,(R u15 Z768 15)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5505,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6454,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3524,Z7067,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,Z7112,(R u65 Z26 65)⟩,⟨(R u84 Z948 84),Z4716,(R Z7817 u118 118),(R u84 Z948 84)⟩,⟨(R Z1815 u100 100),Z5639,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2706 49),(R Z6528 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,Z7361,(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),(R (R Z4865 u72 72) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2027,(R Z5787 u100 100),Z2027,Z2027⟩,⟨(R u106 Z3005 106),Z6656,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4040 u72 72),Z7596,(R u76 Z496 76)⟩,⟨Z1389,Z5168,Z1389,Z1389⟩,⟨Z2214,Z6038,Z2214,Z2214⟩,⟨Z3201,Z6822,Z3201,Z3201⟩⟩,⟨⟨Z694,Z4456,Z7692,Z694⟩,⟨Z1530,Z5414,Z1530,Z1530⟩,⟨Z2478,Z6271,Z2478,Z2478⟩,⟨Z3325,(R Z6969 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3654,Z7132,(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1046 u17 17),(R Z4766 u72 72),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z1844 u52 52),(R Z5670 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2806,(R Z6554 u110 110),Z2806,Z2806⟩⟩,⟨⟨Z290,Z3831,Z7424,Z290⟩,⟨(R u24 (R Z1205 u20 20) 24),(R Z4897 u72 72),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨(R Z2054 u38 38),Z5856,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z3062 127),(R (R Z6695 u110 110) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4174,(R Z7629 u110 110),(R u79 Z557 79)⟩,⟨(R u76 Z1439 76),Z5314,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2263 u42 42),(R Z6087 u110 110),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3239 63),Z6841,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4516 u100 100),Z7718,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5452,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6311,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3394,Z6991,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,Z7152,(R u65 Z116 65)⟩,⟨Z1075,(R Z4802 u72 72),Z1075,Z1075⟩,⟨Z1923,Z5739,Z1923,Z1923⟩,⟨Z2859,Z6583,Z2859,Z2859⟩⟩,⟨⟨(R Z349 u72 72),Z3878,Z7452,(R Z349 u72 72)⟩,⟨(R u26 Z1291 26),Z5089,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u106 Z2112 106),(R Z5947 u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3109,Z6735,Z3109,Z3109⟩⟩,⟨⟨(R u76 Z611 76),Z4298,(R Z7650 u118 118),(R u76 Z611 76)⟩,⟨Z1482,Z5352,Z1482,Z1482⟩,⟨Z2318,Z6128,Z2318,Z2318⟩,⟨(R u127 Z3258 127),(R Z6867 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4560 u100 100),(R Z7752 u118 118),(R u79 Z751 79)⟩,⟨(R Z1657 u88 88),(R Z5472 u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2541,Z6416,Z2541,Z2541⟩,⟨Z3489,(R Z7029 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3729,Z7321,(R (R Z166 u12 12) u20 20)⟩,⟨Z1110,(R Z4838 u72 72),Z1110,Z1110⟩,⟨Z1998,(R Z5764 u100 100),Z1998,Z1998⟩,⟨(R u113 Z2947 113),(R Z6623 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4000 u72 72),Z7569,(R u65 Z434 65)⟩,⟨(R u26 (R u18 Z1308 18) 26),Z5137,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R u106 Z2178 106),Z5999,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u127 Z3154 127),Z6783,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4346,Z7668,(R u79 Z656 79)⟩,⟨(R u26 Z1507 26),(R Z5379 u100 100),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2401,(R Z6155 u110 110),Z2401,Z2401⟩,⟨(R u127 Z3291 127),(R Z6897 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4648,Z7781,(R u79 Z788 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5587,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2632 113),Z6463,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3547,Z7077,Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38873 ok38873)
