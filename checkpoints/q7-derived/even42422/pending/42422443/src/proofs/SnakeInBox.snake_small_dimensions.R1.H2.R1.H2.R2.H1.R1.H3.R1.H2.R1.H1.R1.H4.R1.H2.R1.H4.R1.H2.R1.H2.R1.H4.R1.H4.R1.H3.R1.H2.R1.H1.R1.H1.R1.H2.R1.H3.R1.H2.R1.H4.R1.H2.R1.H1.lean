import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s33609 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539279) (lf 8117450179329202356244) (lf 57349)) (node (lf 15101075617) (lf 8855446040869469945872) (lf 15101075617) (lf 15101075617)) (node (lf 14295801989) (lf 9150548947436481200212) (lf 14295801989) (lf 14295801989)) (node (lf 16846266603) (lf 122607492726834) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731907719) (lf 864780748316999696) (lf 990902974870536228) (lf 9731907719)) (node (lf 1053937981793255562) (lf 1080980466318344216) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131956429406352) (lf 122604942032908) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712114419) (lf 990900782491205702) (lf 16712114419) (lf 16712114419))) (node (node (lf 10805715081) (lf 981880387217866798) (lf 1098986069003108400) (lf 10805715081)) (node (lf 133602945163411) (lf 7084369471799921393704) (lf 133602945163411) (lf 133602945163411)) (node (lf 118211661586583) (lf 105013293416468) (lf 118211661586583) (lf 118211661586583)) (node (lf 974959) (lf 6789149491433807593480) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 1117015865977405536) (lf 1098989367538040892) (lf 12550627467)) (node (lf 66524279119897) (lf 864793387331960884) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843297) (lf 105014501376038) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 801717703512834060) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204363) (lf 3490139) (lf 828755793682972708) (lf 1204363)) (node (lf 100617059377319) (lf 819747494782369816) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630345) (lf 860264503768612872) (lf 1630345) (lf 1630345)) (node (lf 1957999) (lf 101162049855544) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 95662008287256) (lf 882796790993616934) (lf 11476885643)) (node (lf 4094042125) (lf 7600815248872875294748) (lf 4094042125) (lf 4094042125)) (node (lf 133605092909203) (lf 891789698409218060) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 122609103339594) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 878307492667850806) (lf 9002839868166017318962) (lf 1220629)) (node (lf 64324987412501) (lf 9150512894450206359592) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120967193) (lf 97862910623780) (lf 8120967193) (lf 8120967193)) (node (lf 1958079) (lf 801715507442368520) (lf 1958079) (lf 1958079))) (node (node (lf 121506572230805) (lf 6198808649475800924176) (lf 8707809069770579001418) (lf 121506572230805)) (node (lf 33539064487979) (lf 1008922871206674484) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 891806191083634730) (lf 1876131) (lf 1876131)) (node (lf 3309863) (lf 1098955282677465100) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 134148203610148) (lf 9463472261)) (node (lf 22542605918217) (lf 1116988373152940056) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 860285394489851912) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946281) (lf 6980100156) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85771571798154) (lf 136352529055768) (lf 93465468174378) (lf 85771571798154)) (node (lf 131403384971407) (lf 1080949679992504348) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241820741) (lf 105013292859412) (lf 6241820741) (lf 6241820741)) (node (lf 1153058410315284664) (lf 120959097700444) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 954848892909928580) (lf 954868685058244672) (lf 8117513246216660074546) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 819750793317351470) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 115455096930340) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018049) (lf 765688905285795852) (lf 17249018049) (lf 17249018049))) (node (node (lf 188431) (lf 783705503489703952) (lf 188431) (lf 188431)) (node (lf 4362575901) (lf 8855446061760190873654) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 107758515421232) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 81367081975828) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 108856349261860) (lf 11208351879)) (node (lf 57727649128457) (lf 963872580610506776) (lf 57727649128457) (lf 57727649128457)) (node (lf 12322920488879339913230) (lf 1004418174752014344) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662547) (lf 990899676537126980) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 878307491728326696) (lf 990893079265738800) (lf 11745222791)) (node (lf 4362477609) (lf 8855446047466539712540) (lf 4362477609) (lf 4362477609)) (node (lf 134705007206597) (lf 828743701672427540) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846266589) (lf 630578717843881992) (lf 16846266589) (lf 16846266589))) (node (node (lf 31337759285257) (lf 981901280086278228) (lf 9002893914660080746552) (lf 31337759285257)) (node (lf 1515577) (lf 8265069182209072152622) (lf 1515577) (lf 1515577)) (node (lf 121510733455517) (lf 860285396503117862) (lf 121510733455517) (lf 121510733455517)) (node (lf 3260681) (lf 6789167508031340363788) (lf 3260681) (lf 3260681))) (node (node (lf 8191210140627507527822) (lf 7822284257551779889168) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 106115624272032) (lf 9150566950839874437184) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040911015) (lf 134148203995184) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 990873288056373268) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155655) (lf 3293523) (lf 9002956945263654748180) (lf 155655)) (node (lf 352291) (lf 783712100156669976) (lf 352291) (lf 352291)) (node (lf 12027664488512300269574) (lf 9150666041026793046100) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943787) (lf 1098983324385181746) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342520453) (lf 963877532305375248) (lf 1062964968028782628) (lf 11342520453)) (node (lf 4094042155) (lf 1080981565829988376) (lf 4094042155) (lf 4094042155)) (node (lf 50033618214931) (lf 105012756086796) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114389) (lf 108858631249990) (lf 16712114389) (lf 16712114389))) (node (node (lf 5570207763) (lf 1116988376039227438) (lf 990902974870536240) (lf 5570207763)) (node (lf 1089971177395601554) (lf 7822257249148155150376) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108007568553951382) (lf 1062972117538930708) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105591) (lf 765686707470549000) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 756683904919994384) (lf 134148204068924) (lf 1286173)) (node (lf 66524279021593) (lf 927847081589604404) (lf 66524279021593) (lf 66524279021593)) (node (lf 843877) (lf 1062972118746890278) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 7453313345080875483148) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 945849385739436068) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 963862685005709336) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107553867) (lf 666607518017028104) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 107764957872188) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559947) (lf 107214866432024) (lf 93462515286058) (lf 15944059559947)) (node (lf 7315365925) (lf 8264898035527627112476) (lf 7315365925) (lf 7315365925)) (node (lf 8929206032956583854226) (lf 1004413776973873164) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577650871) (lf 1099000918181838922) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 1116999922186387510) (lf 1062947375842558002) (lf 46731190542357)) (node (lf 31339638464533) (lf 8855392010868080934952) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 12818284580) (lf 1794139) (lf 1794139)) (node (lf 8658034801) (lf 882780298319200264) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682637) (lf 7822122127965194256400) (lf 121506840682637) (lf 121506840682637)) (node (lf 855786745484361882) (lf 1008923970718318644) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892515) (lf 945860936517435434) (lf 1892515) (lf 1892515)) (node (lf 3457325) (lf 8117450174931155845132) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3342697) (lf 891810587452260388) (lf 13221601413)) (node (lf 57727649128487) (lf 117653515960344) (lf 57727649128487) (lf 57727649128487)) (node (lf 7315628107) (lf 105012487749640) (lf 7315628107) (lf 7315628107)) (node (lf 13577380161132323242032) (lf 134153237332028) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1140973579) (lf 89620667072540) (lf 97860561813552) (lf 1140973579)) (node (lf 1071961176664260750) (lf 8265006121918684200988) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704818709) (lf 747678908379611156) (lf 5704818709) (lf 5704818709)) (node (lf 8255135803) (lf 1062970465587028060) (lf 8255135803) (lf 8255135803))) (node (node (lf 116558702747780) (lf 981891934036115520) (lf 9003001997752602951730) (lf 116558702747780)) (node (lf 135802102669491) (lf 963865983540690990) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321755) (lf 122610311200804) (lf 6510321755) (lf 6510321755)) (node (lf 3162371) (lf 882782497342259212) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 7822203192758487072784) (lf 1319063) (lf 1319063)) (node (lf 516151) (lf 9150666026733141884986) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 122608834625584) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 891794094777729044) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 6979813412) (lf 13356032135)) (node (lf 12349415590) (lf 963875879145439256) (lf 12349415590) (lf 12349415590)) (node (lf 16040714439) (lf 105012488110088) (lf 16040714439) (lf 16040714439)) (node (lf 16846315731) (lf 122608700686404) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175854093) (lf 1080971124227833896) (lf 107756703416368) (lf 26939175854093)) (node (lf 7583834161) (lf 7822203205952626606120) (lf 7583834161) (lf 7583834161)) (node (lf 1098999269653364932) (lf 882786897200971796) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443613405) (lf 6789068426640514777096) (lf 16443613405) (lf 16443613405))) (node (node (lf 84626873552489231146975240) (lf 981902379597906006) (lf 8707854095871248138296) (lf 84626873552489231146975240)) (node (lf 66524279136309) (lf 9150539919346505515054) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101304989) (lf 105014501015590) (lf 15101304989) (lf 15101304989)) (node (lf 3408145) (lf 8707628891700623392780) (lf 3408145) (lf 3408145))) (node (node (lf 6509830173) (lf 9150449830861283524624) (lf 6509830173) (lf 6509830173)) (node (lf 1597507) (lf 7896161339924160348238) (lf 1597507) (lf 1597507)) (node (lf 1108016365720617126) (lf 97862910705714) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293511) (lf 801722101559345172) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 801731996492808228) (lf 1138821)) (node (lf 1466531) (lf 954848888546885656) (lf 1466531) (lf 1466531)) (node (lf 14430101703) (lf 8855446079352376918102) (lf 14430101703) (lf 14430101703)) (node (lf 9224444023324234301610) (lf 1004410481391730744) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033271307) (lf 1080953530431176720) (lf 1099008059235991588) (lf 5033271307)) (node (lf 2885984269) (lf 1117012562409111576) (lf 2885984269) (lf 2885984269)) (node (lf 102158438002440724053245970) (lf 1004400582834143244) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 1062972120894373958) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 113262784528436) (lf 990907372917112880) (lf 12013707411)) (node (lf 31339638579237) (lf 8043645199630836695080) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120885333) (lf 91265840758820) (lf 8120885333) (lf 8120885333)) (node (lf 2056439) (lf 990866690986606600) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 864770297587499024) (lf 7748542345840383574084) (lf 51131384569877)) (node (lf 136901614297257) (lf 1008911876090232884) (lf 136901614297257) (lf 136901614297257)) (node (lf 843811) (lf 122606955397162) (lf 843811) (lf 843811)) (node (lf 3522847) (lf 9002839847275296391180) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 97859890708516) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 1116985074618007576) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 58829979639883) (lf 122604673597448) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194287) (lf 108858027065404) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946296333) (lf 117658683621400) (lf 801734196187250730) (lf 1946296333)) (node (lf 11068532865974057385996) (lf 7084333436405832597532) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 5704933445) (lf 105012756545548) (lf 5704933445) (lf 5704933445)) (node (lf 66528306077753) (lf 115461539561554) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 83418980732527781374738436) (lf 981886984287633466) (lf 7748524321546269409330) (lf 83418980732527781374738436)) (node (lf 64325524299813) (lf 8855401018067335692328) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357895706) (lf 122608700391460) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657969217) (lf 1098953083654569992) (lf 8657969217) (lf 8657969217))) (node (node (lf 990879889489084564) (lf 756683905725431824) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738222026805) (lf 1117012562409111604) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990851) (lf 1098983323848310826) (lf 1990851) (lf 1990851)) (node (lf 3162419) (lf 8707754992490189996044) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 97863514603556) (lf 4764803079)) (node (lf 31339370061861) (lf 136347495333912) (lf 31339370061861) (lf 31339370061861)) (node (lf 6241689613) (lf 1004410478170505224) (lf 6241689613) (lf 6241689613)) (node (lf 17248952557) (lf 1004411581708681284) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301723143) (lf 878307490923020316) (lf 990889780730806320) (lf 5301723143)) (node (lf 4362477615) (lf 8265069172313467502620) (lf 4362477615) (lf 4362477615)) (node (lf 64327672045589) (lf 1004396185324437524) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056379) (lf 129749620686943) (lf 2056379) (lf 2056379))) (node (node (lf 5838921751) (lf 1080971125838446656) (lf 990893079265771576) (lf 5838921751)) (node (lf 100617327796375) (lf 8264961095818015064110) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 129755190755364) (lf 6510321749) (lf 6510321749)) (node (lf 3285391) (lf 990868890009763852) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 9150368766067990708240) (lf 1269911) (lf 1269911)) (node (lf 1564855) (lf 8043735284817523802176) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 120959097602096) (lf 15906676933) (lf 15906676933)) (node (lf 3506497) (lf 6567788569145960087572) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13745036271621) (lf 3473791) (lf 945863679390810148) (lf 13745036271621)) (node (lf 1400875) (lf 954876376337989656) (lf 1400875) (lf 1400875)) (node (lf 1974479) (lf 1062924286098661384) (lf 1974479) (lf 1974479)) (node (lf 2007157) (lf 1098986074036666436) (lf 2007157) (lf 2007157))) (node (node (lf 10035244966473436872716) (lf 819750800632234030) (lf 6979813424) (lf 10035244966473436872716)) (node (lf 62126769446929) (lf 819747494782468136) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002017000365523092) (lf 1004411578487455764) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140754267504860) (lf 801715503818375176) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 3959660571) (lf 1117010366271782998) (lf 945863679390810172) (lf 3959660571)) (node (lf 31339772715033) (lf 8855446057362144362542) (lf 31339772715033) (lf 31339772715033)) (node (lf 794719) (lf 891817740720455718) (lf 794719) (lf 794719)) (node (lf 3522833) (lf 882782497342357516) (lf 3522833) (lf 3522833))) (node (node (lf 4362346513) (lf 7896161305839299887120) (lf 4362346513) (lf 4362346513)) (node (lf 680003) (lf 9150548944137946316878) (lf 680003) (lf 680003)) (node (lf 13282196222757368004648) (lf 1004410480989077554) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375437) (lf 828743699323617300) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1062940778772611108) (lf 1138823)) (node (lf 30239724216359) (lf 1080949679992307736) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023109831) (lf 9150593986731289870426) (lf 127008023109831) (lf 127008023109831)) (node (lf 925805) (lf 945860937456959544) (lf 925805) (lf 925805))) (node (node (lf 11476770955) (lf 107212852920344) (lf 909818389160394790) (lf 11476770955)) (node (lf 7315218445) (lf 6420223628153316507676) (lf 7315218445) (lf 7315218445)) (node (lf 133605092925651) (lf 882810539720867852) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130803) (lf 1004418179181199434) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013756563) (lf 136350381572148) (lf 1098999263142838320) (lf 12013756563)) (node (lf 33538661834773) (lf 7822347321140702724136) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120885273) (lf 12818186276) (lf 8120885273) (lf 8120885273)) (node (lf 2023663) (lf 7305712368694143107080) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280076) (lf 981863889643962384) (lf 9002956971651933814852) (lf 85837127663781805736280076)) (node (lf 136352328261814) (lf 981897974504865844) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892581) (lf 882810541734133802) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 945832893065166860) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 111055640854564) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 954858784151683096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 1004396184519131144) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911023) (lf 115455096930364) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720901) (lf 123158389325848) (lf 8707691958588081111082) (lf 86321394720901)) (node (lf 91277957943850287122169870) (lf 864776894657495068) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327672045651) (lf 1062926485121916940) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554745) (lf 1062964968028889170) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83418980840616371656237060) (lf 1080971125435793466) (lf 7748542335944778924082) (lf 83418980840616371656237060)) (node (lf 93091568025198314593222676) (lf 9150566937645734903848) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510733373595) (lf 111063492804644) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105569) (lf 7453151215494289850380) (lf 2105569) (lf 2105569))) (node (node (lf 270363) (lf 8043537100045640073232) (lf 270363) (lf 270363)) (node (lf 33539064504349) (lf 7822284278442500816950) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 122607894986800) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 8707809035685718540300) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597689991) (lf 3195253) (lf 101162049536036) (lf 9597689991)) (node (lf 57728185999397) (lf 1008906378532012056) (lf 57728185999397) (lf 57728185999397)) (node (lf 1495254456089477132) (lf 909832137216704520) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 7852679219) (lf 945863686705791044) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 1080971123422527516) (lf 882806686598234160) (lf 11745239183)) (node (lf 26941189333009) (lf 8855392004271011168284) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510330785941) (lf 860285395295158292) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846250171) (lf 1099008064269221996) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 1008919579315667022) (lf 7453367412465659838520) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 8265006131814288850990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890978005) (lf 134155384815652) (lf 123709890978005) (lf 123709890978005)) (node (lf 3482023) (lf 747674507178983436) (lf 3482023) (lf 3482023))) (node (node (lf 1237135) (lf 1080943082922737680) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288241712) (lf 8265105220901695832128) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047274567) (lf 6980100144) (lf 7047274567) (lf 7047274567)) (node (lf 3195205) (lf 81367887380500) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740061028098481635332) (lf 783715955024183312) (lf 1098986069003108388) (lf 9740061028098481635332)) (node (lf 129205167055019) (lf 1117005965339246616) (lf 129205167055019) (lf 129205167055019)) (node (lf 1974497) (lf 860268902083624972) (lf 1974497) (lf 1974497)) (node (lf 13724918087124272316500) (lf 1004413780866187334) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731956873) (lf 927837191689322542) (lf 945863679390810160) (lf 9731956873)) (node (lf 92487031301390908245950482) (lf 963862685005807656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839151127) (lf 945837291984273428) (lf 5839151127) (lf 5839151127)) (node (lf 1056887) (lf 74773770305544) (lf 1056887) (lf 1056887))) (node (node (lf 10537361547) (lf 1117012567442522202) (lf 909835981346619452) (lf 10537361547)) (node (lf 35737953542169) (lf 954863182198259764) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843423) (lf 945860936248999974) (lf 1843423) (lf 1843423)) (node (lf 3424537) (lf 990868890009862156) (lf 3424537) (lf 3424537))) (node (node (lf 12953329821) (lf 8265105194513416765456) (lf 12953329821) (lf 12953329821)) (node (lf 1728707) (lf 9150593980134220103758) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 945860937054306354) (lf 7315742795) (lf 7315742795)) (node (lf 3408207) (lf 945837291111677972) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 9002893894868871446548) (lf 155653)) (node (lf 1008911880453062800) (lf 9150593946049359642640) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1026937276495052932) (lf 8265123246295321624660) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726091) (lf 1062954527366152242) (lf 15906726091) (lf 15906726091))) (node (node (lf 11342520455) (lf 878307490117713936) (lf 111057654333476) (lf 11342520455)) (node (lf 1053944578863022218) (lf 1117009263874179096) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728595) (lf 860278797688422412) (lf 1728595) (lf 1728595)) (node (lf 136905641320661) (lf 990900776048754758) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 720655664502898824) (lf 1008901984982138926) (lf 990900775847247920) (lf 720655664502898824)) (node (lf 133603213598867) (lf 7822239234749645635624) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116066455) (lf 81370840555540) (lf 135804116066455) (lf 135804116066455)) (node (lf 909407) (lf 747672308961034248) (lf 909407) (lf 909407))) (node (node (lf 14698111115) (lf 1117024659922944112) (lf 1062964968028782652) (lf 14698111115)) (node (lf 35737953443865) (lf 954865381221548084) (lf 35737953443865) (lf 35737953443865)) (node (lf 12987084341976450695200) (lf 91266445205542) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490077) (lf 9002812825677532119052) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3539291) (lf 93462515236900) (lf 1335435)) (node (lf 96218610196615) (lf 864783491727163416) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613961) (lf 630578720997998600) (lf 1613961) (lf 1613961)) (node (lf 7584211047) (lf 122607895380024) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 107214061027352) (lf 91266444918822) (lf 13624369291)) (node (lf 7315365937) (lf 7822176177757792567324) (lf 7315365937) (lf 7315365937)) (node (lf 8929206034056162730178) (lf 1004411577950584844) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880247) (lf 1062960575552520266) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944596496403) (lf 954870335600754742) (lf 882803388063383602) (lf 15944596496403)) (node (lf 33538930286629) (lf 7896161319033439420456) (lf 33538930286629) (lf 33538930286629)) (node (lf 1549304248956272724) (lf 122607492284452) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1827007) (lf 9002812823478508863496) (lf 1827007) (lf 1827007))) (node (node (lf 121506572230797) (lf 6420169578360718196752) (lf 8707854105766852788298) (lf 121506572230797)) (node (lf 102816351084699) (lf 1080980466318344244) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 1004411579963850794) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 7305793435686459179020) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 828760191729549348) (lf 10000343173)) (node (lf 57727112241189) (lf 100059182432280) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241738821) (lf 801715506838388744) (lf 6241738821) (lf 6241738821)) (node (lf 62129722695729) (lf 14966128700) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 85771370446980) (lf 756694358065217564) (lf 1062942977796046890) (lf 85771370446980)) (node (lf 131403384938639) (lf 1116978477548339228) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852499029) (lf 81370236092436) (lf 7852499029) (lf 7852499029)) (node (lf 136905708437688) (lf 120953259155548) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 116558702747794) (lf 954870336271843392) (lf 945853785262669874) (lf 116558702747794)) (node (lf 93696104730988573316399126) (lf 837765192095268910) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956382669815962) (lf 122609640030244) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248952545) (lf 76969035464716) (lf 17248952545) (lf 17248952545))) (node (node (lf 778255) (lf 6715398548333900709904) (lf 778255) (lf 778255)) (node (lf 4094074909) (lf 9150666024534118629430) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 122608700391472) (lf 7852630117) (lf 7852630117)) (node (lf 3506487) (lf 801722100888141844) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 111055640952868) (lf 13355835527)) (node (lf 57728185999369) (lf 1116994970222805016) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893198023) (lf 990896930509520904) (lf 13893198023) (lf 13893198023)) (node (lf 16443662515) (lf 1004423676336767044) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706439) (lf 963877533915988008) (lf 101162049536048) (lf 13892706439)) (node (lf 3288670225) (lf 9150666010240467468316) (lf 3288670225) (lf 3288670225)) (node (lf 121510330671253) (lf 105013293056020) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248985325) (lf 630578718649188360) (lf 17248985325) (lf 17248985325))) (node (node (lf 1677893641) (lf 1008922877850550356) (lf 8117477220718175928376) (lf 1677893641)) (node (lf 35737953558581) (lf 9150512897748741242926) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853149) (lf 1004400584578973734) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 765688906493804556) (lf 3293449) (lf 3293449))) (node (node (lf 2214830105) (lf 7896071233846752313360) (lf 2214830105) (lf 2214830105)) (node (lf 140750441922744) (lf 8855446067257749012544) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577781959) (lf 134155384815664) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 81370840170516) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3342675) (lf 9003001981259928535060) (lf 155659)) (node (lf 417827) (lf 85765396856856) (lf 417827) (lf 417827)) (node (lf 12027736546106338197510) (lf 8265123247394833252438) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 1099000916571226162) (lf 16846250187) (lf 16846250187))) (node (node (lf 11342585993) (lf 981891930814890000) (lf 1062970465587003428) (lf 11342585993)) (node (lf 3288686605) (lf 1117010363385823256) (lf 3288686605) (lf 3288686605)) (node (lf 63227757748243) (lf 76972189679628) (lf 63227757748243) (lf 63227757748243)) (node (lf 136905641205973) (lf 122608834904134) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5570453523) (lf 1116999921649516590) (lf 111057654333488) (lf 5570453523)) (node (lf 1089973376418857106) (lf 8264979106917989695528) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1108007568553853078) (lf 1098983322371915796) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105583) (lf 828737101985349640) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569883) (lf 783705503086870544) (lf 1099008059235991612) (lf 51131384569883)) (node (lf 94298575369917379513745432) (lf 954868679756480564) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 942181) (lf 1098983323579875366) (lf 942181) (lf 942181)) (node (lf 3440927) (lf 8117396131735627300876) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3408225) (lf 93465468026916) (lf 1089541)) (node (lf 100617059360903) (lf 981877083783626776) (lf 100617059360903) (lf 100617059360903)) (node (lf 7181295691) (lf 1004384089891045384) (lf 7181295691) (lf 7181295691)) (node (lf 16175194347) (lf 107758515421244) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140957195) (lf 107215269134360) (lf 882798990016774186) (lf 1140957195)) (node (lf 7315169293) (lf 8855193845887406506012) (lf 7315169293) (lf 7315169293)) (node (lf 8929206034056095482002) (lf 945860934504169484) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 990907379560972370) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46732801155093) (lf 864793393975787578) (lf 1098976173398392882) (lf 46732801155093)) (node (lf 64325255864357) (lf 9150539916047970631720) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398278219) (lf 14965768228) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034785) (lf 74773770502152) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572181645) (lf 8264843985735028801552) (lf 121506572181645) (lf 121506572181645)) (node (lf 1126004372998078634) (lf 1080981565829988404) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990891) (lf 1004418177033715754) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 8707745985290935238668) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 909824986230177828) (lf 13221666949)) (node (lf 31338833174537) (lf 119852807651352) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241738765) (lf 74773166522376) (lf 6241738765) (lf 6241738765)) (node (lf 13577380161132323209264) (lf 134155384815676) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 3154255887) (lf 107212853116956) (lf 882803388063301680) (lf 3154255887)) (node (lf 1071961176664227982) (lf 8855301932278463594524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433429) (lf 1004393986301149204) (lf 7852433429) (lf 7852433429)) (node (lf 2056435) (lf 1062972122370768988) (lf 2056435) (lf 2056435))) (node (node (lf 1237015) (lf 1008911880586788928) (lf 1098976173398753330) (lf 1237015)) (node (lf 101717107859607) (lf 1008901980485484590) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 12818645028) (lf 53332555816989) (lf 53332555816989)) (node (lf 3187075) (lf 891789696731217932) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 8043564121643404345360) (lf 1319055) (lf 1319055)) (node (lf 516143) (lf 7822347334334842257472) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 122609103093808) (lf 7852564517) (lf 7852564517)) (node (lf 3375425) (lf 1062930883167944724) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 129749620326436) (lf 7305658333200028598407)) (node (lf 11342758024) (lf 1008911876090232856) (lf 11342758024) (lf 11342758024)) (node (lf 13893165199) (lf 74773770788872) (lf 13893165199) (lf 13893165199)) (node (lf 16846315699) (lf 1062957277017636932) (lf 16846315699) (lf 16846315699))) (node (node (lf 26939175854089) (lf 1116999921246863400) (lf 108856349261872) (lf 26939175854089)) (node (lf 7583703057) (lf 8264925063722461151272) (lf 7583703057) (lf 7583703057)) (node (lf 990909030104334484) (lf 1004410478975811604) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058959936815324) (lf 747672307484622856) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1269787) (lf 1008923975214694486) (lf 1062950674377801784) (lf 1269787)) (node (lf 35737953558569) (lf 8043744282121173909550) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832803997) (lf 122606687060006) (lf 14832803997) (lf 14832803997)) (node (lf 3440913) (lf 801717702841729036) (lf 3440913) (lf 3440913))) (node (node (lf 2214797329) (lf 7896134284241535614992) (lf 2214797329) (lf 2214797329)) (node (lf 565315) (lf 8265096221399022469198) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 122607492366386) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342663) (lf 7305712375291212873748) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 828753594659684388) (lf 1204357)) (node (lf 3557105701) (lf 963856087935844376) (lf 3557105701) (lf 3557105701)) (node (lf 13893165191) (lf 9150593984532266614870) (lf 13893165191) (lf 13893165191)) (node (lf 1941613) (lf 891817741928415288) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 1080971122617221136) (lf 765703200144965670) (lf 5033517067)) (node (lf 7315218469) (lf 1080987063388209176) (lf 7315218469) (lf 7315218469)) (node (lf 102158438020455122562727954) (lf 1004403881369075724) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 1098987173548294214) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 117660831105076) (lf 1098993765584617520) (lf 14161191059)) (node (lf 31339638579221) (lf 8265006128515753967656) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167513) (lf 122606686879780) (lf 5839167513) (lf 5839167513)) (node (lf 2056431) (lf 74773770403848) (lf 2056431) (lf 2056431))) (node (node (lf 85835946946058649289785356) (lf 927820693310210064) (lf 8117477227315245695044) (lf 85835946946058649289785356)) (node (lf 136902151184553) (lf 1080969471201902644) (lf 136902151184553) (lf 136902151184553)) (node (lf 942187) (lf 860285396771553322) (lf 942187) (lf 942187)) (node (lf 3178789) (lf 882782497342455820) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 101158828245028) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 95661001654296) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233317385788735498) (lf 860278797419986952) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 122608834625596) (lf 16040943823) (lf 16040943823))) (node (node (lf 139277) (lf 117660831105048) (lf 8117369126630537445418) (lf 139277)) (node (lf 11068532865974057336844) (lf 8264925057125391384604) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 7852433491) (lf 76972794044428) (lf 7852433491) (lf 7852433491)) (node (lf 8121131065) (lf 115455701016658) (lf 8121131065) (lf 8121131065))) (node (node (lf 83418980840616371656237074) (lf 1008908582051905594) (lf 8117459203021131530290) (lf 83418980840616371656237074)) (node (lf 64325524299797) (lf 9150548923247225389096) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 108864469516324) (lf 121510733439179) (lf 121510733439179)) (node (lf 8657838145) (lf 666609713080860684) (lf 8657838145) (lf 8657838145))) (node (node (lf 990879889489084556) (lf 7084306408210998558736) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362575931) (lf 1080987063388209204) (lf 4362575931) (lf 4362575931)) (node (lf 1990819) (lf 1099000916034355242) (lf 1990819) (lf 1990819)) (node (lf 3195187) (lf 7748542315054057996300) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4764852231) (lf 3506545) (lf 1062947375842476068) (lf 4764852231)) (node (lf 26940786647049) (lf 864791188308672536) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315431437) (lf 891817738707189768) (lf 7315431437) (lf 7315431437)) (node (lf 140753663541484) (lf 909834889686761540) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301985295) (lf 954870333855924252) (lf 1062947375842476080) (lf 5301985295)) (node (lf 3288719377) (lf 9150512887853136592924) (lf 3288719377) (lf 3288719377)) (node (lf 64327135043605) (lf 105013292957716) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315739) (lf 129757338239080) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 1116999922857476160) (lf 101162049568824) (lf 12282159251)) (node (lf 135801968418983) (lf 8264979110216524578862) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321693) (lf 129749620613156) (lf 6510321693) (lf 6510321693)) (node (lf 3293443) (lf 76972793561100) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 864770297587728400) (lf 1269903) (lf 1269903)) (node (lf 1564847) (lf 8265096213702441074752) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 120952655151152) (lf 16443547845) (lf 16443547845)) (node (lf 3522881) (lf 765693304540315668) (lf 3522881) (lf 3522881)))) (node (node (node (lf 22541666230281) (lf 89619861536784) (lf 990899676335603748) (lf 22541666230281)) (node (lf 3959808043) (lf 963883575726948376) (lf 3959808043) (lf 3959808043)) (node (lf 1695889) (lf 1062972116733624328) (lf 1695889) (lf 1695889)) (node (lf 66528306159701) (lf 1099000917779185732) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10035244966473436872712) (lf 837765199141748782) (lf 129749620326448) (lf 10035244966473436872712)) (node (lf 91882494649641645491159056) (lf 837761893560385576) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1098999269653250196) (lf 909808494965243924) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 137455329968348) (lf 828737101985251336) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 6107144219) (lf 1117010368419266646) (lf 107759119401020) (lf 6107144219)) (node (lf 66524279136297) (lf 9150593962542034059310) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 1004411579695415334) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 891789696731316236) (lf 3277077) (lf 3277077))) (node (node (lf 6509830161) (lf 8265096187314162008080) (lf 6509830161) (lf 6509830161)) (node (lf 1614019) (lf 8265123242996786741326) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044840) (lf 891817741525762098) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391821) (lf 8707691946493453205524) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1098969576328445988) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 1116978477548142616) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8486466157489704943750) (lf 9150666044325327929434) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177963) (lf 1004418177973239864) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624254603) (lf 107213658325016) (lf 91266444820518) (lf 13624254603)) (node (lf 4094042149) (lf 756690502795198492) (lf 4094042149) (lf 4094042149)) (node (lf 118211795902611) (lf 882782499154460684) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130791) (lf 990902975072010314) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 136347495456820) (lf 129749620686896) (lf 14161240211)) (node (lf 64325524299827) (lf 8043708250025619996712) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120967253) (lf 6375735332) (lf 8120967253) (lf 8120967253)) (node (lf 2023647) (lf 7453286321284087955464) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663780156267462668) (lf 1008885487810838544) (lf 8707854102468317904964) (lf 85837127663780156267462668)) (node (lf 136351858475176) (lf 1117005965339246644) (lf 136351858475176) (lf 136351858475176)) (node (lf 1925349) (lf 882798991828877354) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 990868890009960460) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3260771) (lf 120952453464100) (lf 2483200005)) (node (lf 1384489) (lf 963865983540641816) (lf 1384489) (lf 1384489)) (node (lf 981897982089117834) (lf 105012487651336) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040714415) (lf 120959097602108) (lf 16040714415) (lf 16040714415))) (node (node (lf 702640716170477700) (lf 131952334995480) (lf 882798990016872490) (lf 702640716170477700)) (node (lf 91277957943850287122137102) (lf 954848888547082268) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158341) (lf 1062972117002059788) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283577) (lf 1062972121699680338) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 117108525670547) (lf 1116999922454822970) (lf 8117477217419641045042) (lf 117108525670547)) (node (lf 1499191) (lf 8855446054063609479208) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 111057050353700) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105537) (lf 666609717644263436) (lf 2105537) (lf 2105537))) (node (node (lf 270351) (lf 8264898028930557345808) (lf 270351) (lf 270351)) (node (lf 4094124061) (lf 8265006136212335362102) (lf 4094124061) (lf 4094124061)) (node (lf 7315726437) (lf 12818284592) (lf 7315726437) (lf 7315726437)) (node (lf 3424565) (lf 8707854071681992327180) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134560903) (lf 3277173) (lf 1062950674377408548) (lf 10134560903)) (node (lf 57727112224777) (lf 1080963973643681816) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 1004413776705437704) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 945863680263340100) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892722831) (lf 1116999920441557020) (lf 891813885987192880) (lf 13892722831)) (node (lf 35737416622097) (lf 8043744272225569259548) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704470319301) (lf 801722103908155412) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846119099) (lf 5460866824533992112136) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 1080977173353726030) (lf 7748515317645549535288) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 8855301942174068244526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 1004396186532397094) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 747674507984289804) (lf 3383707) (lf 3383707))) (node (node (lf 1564823) (lf 1116971880478572560) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 8855401031261475225664) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 129755190755376) (lf 7047274535) (lf 7047274535)) (node (lf 3260741) (lf 882786895388868628) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740061028098951421958) (lf 878297594512916496) (lf 909835981346619428) (lf 9740061028098951421958)) (node (lf 129205167022219) (lf 963886874261880856) (lf 129205167022219) (lf 129205167022219)) (node (lf 1843345) (lf 1004384090159480844) (lf 1843345) (lf 1843345)) (node (lf 112434528969722038816768052) (lf 945864786217418822) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88520417976457) (lf 954870335063883822) (lf 990899676335603760) (lf 88520417976457)) (node (lf 92487031319405306755432466) (lf 1008898681950601256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5839052823) (lf 1004418175557320724) (lf 5839052823) (lf 5839052823)) (node (lf 1056879) (lf 1062924286098178056) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 1080987066810892384) (lf 1062958370958917692) (lf 12550643867)) (node (lf 66524816023605) (lf 963870381587218484) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 1004418176765280294) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 76972793659404) (lf 3375389) (lf 3375389))) (node (node (lf 15100813469) (lf 8855401004873196158992) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 8043744303011894837332) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 1004423675128807474) (lf 7315742763) (lf 7315742763)) (node (lf 3440975) (lf 1062930883168141332) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 286725) (lf 3195219) (lf 7748542319452104507412) (lf 286725)) (node (lf 303139) (lf 9150666003643397701648) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 8855446078252865290324) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 1062947375842844722) (lf 15906726059) (lf 15906726059))) (node (node (lf 92918464454789) (lf 927848735286345744) (lf 1062960569982205988) (lf 92918464454789)) (node (lf 8633913991695749628042) (lf 981902372551442456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618231379) (lf 1004393985764278284) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662549) (lf 1004423676470984774) (lf 16443662549) (lf 16443662549))) (node (node (lf 1204243) (lf 1008913530592428078) (lf 1062958370958917680) (lf 1204243)) (node (lf 837769598262853778) (lf 8264961092519480180776) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568553951430) (lf 122605479460884) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 115457138689183988937637950) (lf 747672311913824264) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 1117024662070427760) (lf 1098993765584617532) (lf 14698373275)) (node (lf 66524816023593) (lf 963872580610506804) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101304993) (lf 122606687420454) (lf 15101304993) (lf 15101304993)) (node (lf 3522845) (lf 828739301277106188) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3277149) (lf 882798990016725028) (lf 1597579)) (node (lf 127005338443943) (lf 927833887449874456) (lf 127005338443943) (lf 127005338443943)) (node (lf 13289160840) (lf 1004379691844468744) (lf 13289160840) (lf 13289160840)) (node (lf 7584211023) (lf 1062954527768805432) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 13086654488) (lf 1062940778772791334) (lf 13624500363)) (node (lf 7315267597) (lf 7895963154052764991516) (lf 7315267597) (lf 7315267597)) (node (lf 8043744303020015894674) (lf 909804095509356556) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 1062972121162809418) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465171) (lf 963877534855512118) (lf 909824986230259762) (lf 29139004465171)) (node (lf 33538930286613) (lf 8043735271623384268840) (lf 33538930286613) (lf 33538930286613)) (node (lf 1549291054145634328) (lf 105015708942372) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9445859000902036996286) (lf 828737102253850632) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88521223348365) (lf 702640710196887568) (lf 1099008059235991656) (lf 88521223348365)) (node (lf 138001260109995) (lf 1117009263874179124) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 909832139498405930) (lf 1990887) (lf 1990887)) (node (lf 3375405) (lf 7453367388276404027404) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 3260777) (lf 97860561813540) (lf 13221568645)) (node (lf 31339370061863) (lf 105557411659800) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315480645) (lf 1004400582565707784) (lf 7315480645) (lf 7315480645)) (node (lf 13577380161132323242088) (lf 129755190755388) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771571798148) (lf 878294296783290396) (lf 1098971775351881770) (lf 85771571798148)) (node (lf 855780147877691534) (lf 7084387479601361141788) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820693) (lf 122605478903828) (lf 6241820693) (lf 6241820693)) (node (lf 140754200477880) (lf 122610311299164) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 116558232961156) (lf 963877535526600768) (lf 9002956961756329164850) (lf 116558232961156)) (node (lf 101717107957927) (lf 864786790262145070) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 120959097602084) (lf 1810525) (lf 1810525)) (node (lf 17248952513) (lf 828739301008506892) (lf 17248952513) (lf 17248952513))) (node (node (lf 86441664369572614215221262) (lf 6862972500923845558288) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 532543) (lf 7822284280641524072506) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 108864469516336) (lf 7315693637) (lf 7315693637)) (node (lf 3522871) (lf 828743699055018004) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 115454224334884) (lf 11208417415)) (node (lf 101716168335497) (lf 927847081589604376) (lf 101716168335497) (lf 101716168335497)) (node (lf 16040714443) (lf 990866691188293640) (lf 16040714443) (lf 16040714443)) (node (lf 16577880275) (lf 107764958167108) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 1008898686447255592) (lf 1062950674377408560) (lf 13892968591)) (node (lf 7583703081) (lf 783718697629237288) (lf 7583703081) (lf 7583703081)) (node (lf 134705007206549) (lf 122605479100436) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248985309) (lf 630578721601978376) (lf 17248985309) (lf 17248985309))) (node (node (lf 3825410069) (lf 1080980471888609364) (lf 8707773031077955321912) (lf 3825410069)) (node (lf 31339772813353) (lf 8265096203806836424750) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305045) (lf 860288695038050342) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 7305676342096147333132) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 8265006115321614434320) (lf 2214830097) (lf 2214830097)) (node (lf 140750441922720) (lf 9150593972437638709312) (lf 140750441922720) (lf 140750441922720)) (node (lf 16577781927) (lf 860288695843356722) (lf 16577781927) (lf 16577781927)) (node (lf 3227975) (lf 1062930883168043028) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 765703198936973348) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 864776894657298456) (lf 1368227) (lf 1368227)) (node (lf 12027736550504384708614) (lf 8855419057754612645974) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 105015708975160) (lf 16846250155) (lf 16846250155))) (node (node (lf 756683911430455428) (lf 1008895936393117712) (lf 129749620686884) (lf 756683911430455428)) (node (lf 7315267627) (lf 1008926169741606936) (lf 7315267627) (lf 7315267627)) (node (lf 102158438020456222141603906) (lf 122604942131212) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443547861) (lf 1062958376529264710) (lf 16443547861) (lf 16443547861))) (node (node (lf 10134659219) (lf 102265520603188) (lf 1062960569982206000) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 7600923341861002149928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 1099000914557960212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105567) (lf 74770817613832) (lf 2105567) (lf 2105567))) (node (node (lf 33537050976269) (lf 79168327057424) (lf 7453376426261984362564) (lf 33537050976269)) (node (lf 106115288719529) (lf 963875879145439284) (lf 106115288719529) (lf 106115288719529)) (node (lf 942183) (lf 1099000915765919782) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 828739304229896204) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3440993) (lf 1062942977795899428) (lf 872488965)) (node (lf 127005875364007) (lf 1008898681950502936) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214667) (lf 105012487553032) (lf 5302214667) (lf 5302214667)) (node (lf 16175194343) (lf 122608700391484) (lf 16175194343) (lf 16175194343))) (node (node (lf 1946263563) (lf 113262784528408) (lf 990885382684278826) (lf 1946263563)) (node (lf 7315365901) (lf 9150341751067296202780) (lf 7315365901) (lf 7315365901)) (node (lf 1744981) (lf 1004418175020449804) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 990907373118521426) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465157) (lf 878307492936286266) (lf 9002893911361545863218) (lf 29139004465157)) (node (lf 64325255864341) (lf 8043744278822639026216) (lf 64325255864341) (lf 64325255864341)) (node (lf 67626206978075) (lf 107764957872164) (lf 67626206978075) (lf 67626206978075)) (node (lf 8658034753) (lf 1062924286098374664) (lf 8658034753) (lf 8658034753))) (node (node (lf 720662262378037388) (lf 9150287701274697891856) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1126004372998078618) (lf 1117010363385823284) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925315) (lf 122606955855914) (lf 1925315) (lf 1925315)) (node (lf 3309873) (lf 7453376395475658784780) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3375473) (lf 945853783786012708) (lf 1105927)) (node (lf 57728185999399) (lf 123151745187864) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315480589) (lf 122604673794056) (lf 7315480589) (lf 7315480589)) (node (lf 13577380161132188991536) (lf 891820491177246788) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 5301739535) (lf 878301993364799516) (lf 909824986230177840) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 9150449837458353291292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045637) (lf 860280997248581652) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056427) (lf 1099000919389798492) (lf 2056427) (lf 2056427))) (node (node (lf 3691192343) (lf 1008913531800387648) (lf 882806686598266936) (lf 3691192343)) (node (lf 135802102669479) (lf 1080959575597154350) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869909) (lf 6980100132) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 909804095509135372) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 8264925050528321617936) (lf 1564833) (lf 1564833)) (node (lf 1581247) (lf 9150512907644345892928) (lf 1581247) (lf 1581247)) (node (lf 6778560549) (lf 115455096930352) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 1098959680723779604) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 3408255) (lf 134148203708452) (lf 1122313)) (node (lf 101166412513416) (lf 1080969471201902616) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092016033906830) (lf 122604674154504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 1062957271447494724) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175837705) (lf 95668450787374) (lf 111055640952880) (lf 26939175837705)) (node (lf 35737416572945) (lf 8855220874082240544808) (lf 35737416572945) (lf 35737416572945)) (node (lf 1098999269653364884) (lf 891817739512496148) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140754267570412) (lf 765686706262540296) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1946378259) (lf 1008923977362178134) (lf 9003074058645175894072) (lf 1946378259)) (node (lf 35737953558553) (lf 8265105211006091182126) (lf 35737953558553) (lf 35737953558553)) (node (lf 1008927827197329564) (lf 882810541465698342) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3457297) (lf 828739301008605196) (lf 3457297) (lf 3457297))) (node (node (lf 4362346521) (lf 8265069165716397735952) (lf 4362346521) (lf 4362346521)) (node (lf 581699) (lf 8043744299713359953998) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 882810542271004722) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162443) (lf 7748434233061047418900) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 91263491948580) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 981870486713761816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503909063) (lf 9150666042126304673878) (lf 15503909063) (lf 15503909063)) (node (lf 7584194667) (lf 1004411580903374904) (lf 7584194667) (lf 7584194667))) (node (node (lf 9597722763) (lf 1116982327450206224) (lf 828753594659766310) (lf 9597722763)) (node (lf 4093992973) (lf 1117015860944044056) (lf 4093992973) (lf 4093992973)) (node (lf 102158438020456222074355730) (lf 105012756185100) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986798647) (lf 1099000917913403462) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 123158389325876) (lf 120953259130928) (lf 12013723795)) (node (lf 64325255864371) (lf 8855301938875533361192) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120967255) (lf 105014769303588) (lf 8120967255) (lf 8120967255)) (node (lf 2056415) (lf 1062924286098276360) (lf 2056415) (lf 2056415))) (node (node (lf 85837127537679366701088780) (lf 954842291477086224) (lf 8707773037675025088580) (lf 85837127537679366701088780)) (node (lf 105565532897448) (lf 1116998268757737524) (lf 105565532897448) (lf 105565532897448)) (node (lf 942115) (lf 860288695306485802) (lf 942115) (lf 942115)) (node (lf 3195173) (lf 891789696731414540) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 4026925092) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 864786790262095896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314800843) (lf 1004393985495842824) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 111057050353724) (lf 16040943791) (lf 16040943791))) (node (node (lf 237581) (lf 119859854393368) (lf 8707664936990316838954) (lf 237581)) (node (lf 1433647) (lf 9150368772665060474908) (lf 1433647) (lf 1433647)) (node (lf 5704933397) (lf 122604942589964) (lf 5704933397) (lf 5704933397)) (node (lf 8658034793) (lf 122609640210514) (lf 8658034793) (lf 8658034793))) (node (node (lf 83418980840614172431630340) (lf 1008913531397734458) (lf 891810589734125618) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 8265123222106065813544) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003542139091) (lf 108858027065380) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105593) (lf 666609713886167052) (lf 2105593) (lf 2105593))) (node (node (lf 990878240020267148) (lf 7600815242275805528080) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738222026781) (lf 1117015860944044084) (lf 35738222026781) (lf 35738222026781)) (node (lf 1597603) (lf 105015306240048) (lf 1597603) (lf 1597603)) (node (lf 3309875) (lf 8117477196528920117260) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764917767) (lf 3539313) (lf 1098976173398310948) (lf 4764917767)) (node (lf 57727649128485) (lf 954863182198259736) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315628045) (lf 891787499385962504) (lf 7315628045) (lf 7315628045)) (node (lf 1990771) (lf 909834883244310596) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 963877533110681628) (lf 1098976173398310960) (lf 9731956875)) (node (lf 7583703087) (lf 7896161312436369653788) (lf 7583703087) (lf 7583703087)) (node (lf 121510330785989) (lf 81370236190740) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315707) (lf 134153237332072) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 954876383787122766) (lf 1062950674377441336) (lf 14429642899)) (node (lf 135801968320663) (lf 7822284274044454305838) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 129757338239012) (lf 6241820701) (lf 6241820701)) (node (lf 3326211) (lf 1062926485121433612) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 954842291477315600) (lf 1564827) (lf 1564827)) (node (lf 1581121) (lf 8855392024062220468288) (lf 1581121) (lf 1581121)) (node (lf 134156258156740) (lf 122610311200816) (lf 134156258156740) (lf 134156258156740)) (node (lf 3547567) (lf 801722100888240148) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9739988966106397196292) (lf 107212047581200) (lf 107759119400996) (lf 9739988966106397196292)) (node (lf 32438747488267) (lf 1008919572671741976) (lf 32438747488267) (lf 32438747488267)) (node (lf 16175079631) (lf 1098983321566609416) (lf 16175079631) (lf 16175079631)) (node (lf 64329148440629) (lf 909835989198389318) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10035244966473436856328) (lf 864786796906020910) (lf 134148203708464) (lf 10035244966473436856328)) (node (lf 1466419) (lf 864783491727261736) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1004413777510744084) (lf 1761367) (lf 1761367)) (node (lf 140753864851676) (lf 74770817515528) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 6107389979) (lf 1008926176385433690) (lf 1062957271447273532) (lf 6107389979)) (node (lf 66524279136281) (lf 9150666020136072118318) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 909832139229970470) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 909804095509233676) (lf 3293461) (lf 3293461))) (node (node (lf 6510092321) (lf 8855391997673941401616) (lf 6510092321) (lf 6510092321)) (node (lf 1630403) (lf 9150566958536455831630) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860028456) (lf 1004411580500721714) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3457357) (lf 9002839851673342902292) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 93461709930532) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 783718697226534936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630405) (lf 9150666047623862812768) (lf 1630405) (lf 1630405)) (node (lf 16175177957) (lf 1004423675531460664) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476787339) (lf 95660598911000) (lf 1098969576328527910) (lf 11476787339)) (node (lf 3288637453) (lf 6715371533333206204444) (lf 3288637453) (lf 3288637453)) (node (lf 133605361361107) (lf 1004410478438940684) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130775) (lf 1004423676739420234) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 136352529055796) (lf 134148204068912) (lf 14161436819)) (node (lf 29140480991253) (lf 8265069178910537269288) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510256153) (lf 14965669924) (lf 6510256153) (lf 6510256153)) (node (lf 2023615) (lf 7748434226463977652232) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736230924) (lf 1080943082922508304) (lf 1062957271447568452) (lf 85837127663781805736230924)) (node (lf 1116998273120780456) (lf 963886874261880884) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1990885) (lf 1004410480452206634) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 76972793757708) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 6979715108) (lf 4630683653)) (node (lf 26940786663461) (lf 1008901980485435416) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576127045770) (lf 74773166424072) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8855513644349823500462) (lf 122610311200828) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 131954482479128) (lf 891806189405831210) (lf 702640716170477700)) (node (lf 96218744414351) (lf 981870486713958428) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 1098983321835044876) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477940) (lf 1098993770618060882) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 117108525670533) (lf 927847087293972544) (lf 909824988243640370) (lf 117108525670533)) (node (lf 31339772796967) (lf 9150593959243499175976) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 122609103093796) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018097) (lf 8707529812508821061644) (lf 17249018097) (lf 17249018097))) (node (node (lf 778273) (lf 8855193839290336739344) (lf 778273) (lf 778273)) (node (lf 4362575925) (lf 9150449851752004452406) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 14965768240) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 1062926485121990668) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3309941) (lf 1098979471933243428) (lf 11208302727)) (node (lf 31339370061833) (lf 1116992771199516696) (lf 31339370061833) (lf 31339370061833)) (node (lf 12322920488879339946054) (lf 945860934235734024) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577896691) (lf 1004418178778546244) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 107213658423336) (lf 909828284765110320) (lf 11745222795)) (node (lf 62126769446959) (lf 8265105201110486532124) (lf 62126769446959) (lf 62126769446959)) (node (lf 117112149942421) (lf 1004400583371014164) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846332141) (lf 630578717038575624) (lf 16846332141) (lf 16846332141))) (node (node (lf 963870385950048390) (lf 1117005970372755534) (lf 8117450199120411656248) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 9150449847353957941294) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890977949) (lf 105014500917286) (lf 123709890977949) (lf 123709890977949)) (node (lf 3178761) (lf 747674510937079820) (lf 3178761) (lf 3178761))) (node (node (lf 1826967) (lf 8264961079325340647440) (lf 1826967) (lf 1826967)) (node (lf 96718788228421268288176160) (lf 9150548936441364922432) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6912794663) (lf 129757338239024) (lf 6912794663) (lf 6912794663)) (node (lf 3293509) (lf 891794094777827348) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740061028098951421956) (lf 107212047810576) (lf 1062958370958917668) (lf 9740061028098951421956)) (node (lf 837765199679471754) (lf 981901273039798296) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1974417) (lf 105012755988492) (lf 1974417) (lf 1974417)) (node (lf 13724904574675183108148) (lf 945864779774967878) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9731940489) (lf 963865988708352046) (lf 107759119401008) (lf 9731940489)) (node (lf 102816619585683) (lf 1080956277062271016) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038389123694614) (lf 990873288258060308) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1056863) (lf 1098953083654012936) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 1080987068958376032) (lf 945866977925742652) (lf 14698127515)) (node (lf 31339638497305) (lf 1008906378532012084) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827031) (lf 990896932522786854) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 1062926485121531916) (lf 3391773) (lf 3391773))) (node (node (lf 12953329809) (lf 9150548910053085855760) (lf 12953329809) (lf 12953329809)) (node (lf 11953940565910645915652) (lf 8265105231896812109908) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 105015306682418) (lf 7181262891) (lf 7181262891)) (node (lf 3457359) (lf 1098959680723976212) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 548869) (lf 3277139) (lf 8117513229723985657876) (lf 548869)) (node (lf 319523) (lf 756690501989793816) (lf 319523) (lf 319523)) (node (lf 12027736550504854511682) (lf 9150593983432754987092) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 1062972119552196658) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731907717) (lf 954870333050617872) (lf 1098989367538040868) (lf 9731907717)) (node (lf 3288686629) (lf 1008923970718318616) (lf 3288686629) (lf 3288686629)) (node (lf 47834460741651) (lf 860280996711710732) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712114405) (lf 108864469794886) (lf 16712114405) (lf 16712114405))) (node (node (lf 3422724115) (lf 1080971124630487086) (lf 1098987168514752560) (lf 3422724115)) (node (lf 1089973376620322978) (lf 9150404808059149271080) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 999917328870719638) (lf 1062930883168428052) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105595) (lf 6567806576947399835656) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 702640708586242064) (lf 129749620686908) (lf 8043618171440365453450)) (node (lf 66524816023577) (lf 1116994970222805044) (lf 66524816023577) (lf 66524816023577)) (node (lf 1153045214564941984) (lf 1062954526560845862) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359007) (lf 7231952416195958210572) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3318163) (lf 891806189405683748) (lf 1597587)) (node (lf 100616656707719) (lf 954855485616750616) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 860268901815189512) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 1098983324787834936) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 107214597963800) (lf 828755793683021866) (lf 1155085)) (node (lf 4093943821) (lf 8043537106642709839900) (lf 4093943821) (lf 4093943821)) (node (lf 8929188018558074372242) (lf 909832137485139980) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 1098989372571549770) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 1008913531129298998) (lf 97863514685490) (lf 29139004497941)) (node (lf 64325524332597) (lf 8265096200508301541416) (lf 64325524332597) (lf 64325524332597)) (node (lf 1549304248285167640) (lf 101161445556260) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2105473) (lf 828737105206640648) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682645) (lf 7600761199080276983824) (lf 121506840682645) (lf 121506840682645)) (node (lf 138001260109979) (lf 981902372551442484) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 1004413778987139114) (lf 1892547) (lf 1892547)) (node (lf 3391789) (lf 7748515293456293724172) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 882803388063301668) (lf 10000375941)) (node (lf 26940786663433) (lf 116553870114840) (lf 26940786663433) (lf 26940786663433)) (node (lf 5033730061) (lf 860288693024784392) (lf 5033730061) (lf 5033730061)) (node (lf 13577312605488510992432) (lf 129757338239036) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1171471) (lf 783715955829489692) (lf 828760191729549360) (lf 1171471)) (node (lf 1071961176664260774) (lf 7822284264148849655836) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852433477) (lf 860278798225293332) (lf 7852433477) (lf 7852433477)) (node (lf 140754200461496) (lf 1062970471157170268) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 954848892909928580) (lf 981890282822516800) (lf 990889781536456754) (lf 954848892909928580)) (node (lf 101717107957911) (lf 954858784151732270) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817045) (lf 120952655151140) (lf 53332555817045) (lf 53332555817045)) (node (lf 17248821441) (lf 76969840771084) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319067) (lf 7084333429808762830864) (lf 1319067) (lf 1319067)) (node (lf 516155) (lf 8855446063959214129210) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 108858027065392) (lf 7315693605) (lf 7315693605)) (node (lf 3309881) (lf 81367887282196) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 120952453562404) (lf 13355901063)) (node (lf 101166412513416) (lf 954868679756480536) (lf 101166412513416) (lf 101166412513416)) (node (lf 13893197967) (lf 1004423672310235144) (lf 13893197967) (lf 13893197967)) (node (lf 16577880243) (lf 107759119622212) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 1008913530189774888) (lf 1098979471933243440) (lf 1187857)) (node (lf 4362477585) (lf 7084333443002902364200) (lf 4362477585) (lf 4362477585)) (node (lf 134704470204565) (lf 882810540257738772) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248919773) (lf 666607514057605128) (lf 17248919773) (lf 17248919773))) (node (node (lf 3825410057) (lf 1117009268907638868) (lf 9002956965054864048184) (lf 3825410057)) (node (lf 31339772813337) (lf 8855392014166615818286) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890928797) (lf 1004403883113906214) (lf 123709890928797) (lf 123709890928797)) (node (lf 3375377) (lf 7748398199865981878284) (lf 3375377) (lf 3375377))) (node (node (lf 4362346525) (lf 8855301925681393827856) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231119008) (lf 9150666030031676768320) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15503777959) (lf 105015306321970) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 1098959680723877908) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3178841) (lf 91262686642212) (lf 1106053)) (node (lf 1400995) (lf 927827290380009496) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768159698950) (lf 9150566962934502342742) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 882810542673657912) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 1008913528579162128) (lf 134148204068900) (lf 2885787659)) (node (lf 4093992997) (lf 1080983764853276696) (lf 4093992997) (lf 4093992997)) (node (lf 102157552558725185994768402) (lf 860285394758287372) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1117027414004498644) (lf 1062958370959122502) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10403094675) (lf 105564055535668) (lf 1098989367538040880) (lf 10403094675)) (node (lf 33538930286643) (lf 7822284270745919422504) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510272597) (lf 105014500835364) (lf 6510272597) (lf 6510272597)) (node (lf 2105535) (lf 882780298319101960) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 819734300642705424) (lf 8707755023276515573828) (lf 51129237020685)) (node (lf 136902151184567) (lf 981890277923356724) (lf 136902151184567) (lf 136902151184567)) (node (lf 843843) (lf 105014769352746) (lf 843843) (lf 843843)) (node (lf 3490079) (lf 8707691942095406694412) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1098971775351734308) (lf 1409359877)) (node (lf 127005875298439) (lf 1080956277062172696) (lf 127005875298439) (lf 127005875298439)) (node (lf 7181393995) (lf 74773166325768) (lf 7181393995) (lf 7181393995)) (node (lf 16175194319) (lf 108864469516348) (lf 16175194319) (lf 16175194319))) (node (node (lf 1946296333) (lf 116561319460888) (lf 1062942977795948586) (lf 1946296333)) (node (lf 11068532859376584917004) (lf 783712100559470620) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 6241820755) (lf 1004423672578670604) (lf 6241820755) (lf 6241820755)) (node (lf 8121131113) (lf 1004423677276291154) (lf 8121131113) (lf 8121131113))) (node (node (lf 46732801187861) (lf 927848738104918074) (lf 7453376416366379712562) (lf 46732801187861)) (node (lf 33538661720085) (lf 8265105207707556298792) (lf 33538661720085) (lf 33538661720085)) (node (lf 104575551798932480008470554) (lf 107758515421220) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8657969249) (lf 1062924286098735112) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117288054694580748428) (lf 6420223621556246741008) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1126004372998013082) (lf 1008926169741606964) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925283) (lf 1062972119015325738) (lf 1925283) (lf 1925283)) (node (lf 3326257) (lf 7748524300655548481548) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 990889780730806308) (lf 2617319431)) (node (lf 57727112241161) (lf 131948911951896) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315628101) (lf 882780300131205128) (lf 7315628101) (lf 7315628101)) (node (lf 16175194349) (lf 891820484734795844) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301723147) (lf 837759151358033948) (lf 945853783786012720) (lf 5301723147)) (node (lf 3288719401) (lf 7896134290838605381660) (lf 3288719401) (lf 3288719401)) (node (lf 51132995510293) (lf 765693306889125908) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056411) (lf 129755190755432) (lf 2056411) (lf 2056411))) (node (node (lf 5838675991) (lf 1080969474624847936) (lf 909828284765143096) (lf 5838675991)) (node (lf 135802102669463) (lf 1116988373152989230) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869853) (lf 14966128676) (lf 6241869853) (lf 6241869853)) (node (lf 3260675) (lf 945832893064970252) (lf 3260675) (lf 3260675))) (node (node (lf 1826977) (lf 8855220860888101011472) (lf 1826977) (lf 1826977)) (node (lf 1564859) (lf 7896161332227578953792) (lf 1564859) (lf 1564859)) (node (lf 16443613413) (lf 122609640030256) (lf 16443613413) (lf 16443613413)) (node (lf 3473729) (lf 747678905225494548) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13745036271623) (lf 3441023) (lf 909834881834975268) (lf 13745036271623)) (node (lf 12349415560) (lf 1116998268757737496) (lf 12349415560) (lf 12349415560)) (node (lf 1843407) (lf 1062954524547579912) (lf 1843407) (lf 1843407)) (node (lf 9224480056519836713138) (lf 1062972120760156228) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035172900632860393480) (lf 107214061076526) (lf 120952453562416) (lf 10035172900632860393480)) (node (lf 62125695639569) (lf 9150368779262130241576) (lf 62125695639569) (lf 62125695639569)) (node (lf 1098995421161226388) (lf 891794096455729172) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140754267570396) (lf 74770012209160) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 1946378251) (lf 1080981571400237142) (lf 891820483057057852) (lf 1946378251)) (node (lf 66524816023607) (lf 9150548926545760272430) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 1004410480183771174) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 76969840869388) (lf 3490065) (lf 3490065))) (node (node (lf 6509830169) (lf 9150512881256066826256) (lf 6509830169) (lf 6509830169)) (node (lf 614467) (lf 8265105228598277226574) (lf 614467) (lf 614467)) (node (lf 13282160193960349040680) (lf 882803389875388466) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3244363) (lf 9002812830075578630164) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 91266444738596) (lf 1597573)) (node (lf 1368103) (lf 1008892084880637976) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 8855446081551400173658) (lf 14430036103) (lf 14430036103)) (node (lf 7584194661) (lf 1004413779926663224) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403029131) (lf 1116999919636250640) (lf 882796790993518630) (lf 10403029131)) (node (lf 7315365931) (lf 1117024657037197336) (lf 7315365931) (lf 7315365931)) (node (lf 120410953392339) (lf 122604942229516) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986667575) (lf 945866985240674378) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 136347495333923) (lf 1062970465587003440) (lf 14161207443)) (node (lf 33538661834789) (lf 9150449844055423057960) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510272537) (lf 122606955348004) (lf 6510272537) (lf 6510272537)) (node (lf 2056383) (lf 1098953083654111240) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280084) (lf 963849490866044944) (lf 8707809066472044118084) (lf 85837127663781805736280084)) (node (lf 1116998273120780456) (lf 963883575726948404) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 106994141370981130044981282) (lf 105014769451050) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 909804095509331980) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 107756703318052) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 927837185984806936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314768011) (lf 860280996443275272) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911055) (lf 122609103093820) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720907) (lf 123156241842200) (lf 828755793951522858) (lf 86321394720907)) (node (lf 26941189349415) (lf 837755296490618908) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995625029) (lf 1062954524816015372) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121032761) (lf 1062964973599031378) (lf 8121032761) (lf 8121032761))) (node (node (lf 83418980840616371454885892) (lf 1080966176089964602) (lf 9002902918560800620594) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337364) (lf 8855419032465845207080) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733439131) (lf 122608834625572) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105585) (lf 666609714691473420) (lf 2105585) (lf 2105585))) (node (node (lf 990879889489035404) (lf 7822176171160722800656) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4094124085) (lf 1117024657037197364) (lf 4094124085) (lf 4094124085)) (node (lf 8929278100447367282850) (lf 105015708942384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326259) (lf 8707773006888699510796) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4765048839) (lf 3178869) (lf 101159096746020) (lf 4765048839)) (node (lf 31338833158153) (lf 963870381587218456) (lf 31338833158153) (lf 31338833158153)) (node (lf 1495254456089526284) (lf 1004411577682149384) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7852679251) (lf 1004413780731969604) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 1008913529384468508) (lf 101159096746032) (lf 9731956871)) (node (lf 35737416622121) (lf 8265096193911231774748) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206611) (lf 122605479002132) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846250203) (lf 134155384815720) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 963883583041880142) (lf 1098979471933276216) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 8043645202929371578414) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839366271999406669852) (lf 134153237332004) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3350935) (lf 1098955282677268492) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 1008885487811067920) (lf 1826971) (lf 1826971)) (node (lf 35738222010417) (lf 9150539929242110165056) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892455) (lf 12818645040) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 828743699055116308) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740061023700435124228) (lf 878287698908119056) (lf 1062957271447273508) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 1080977167783411736) (lf 102816082649227) (lf 102816082649227)) (node (lf 16174932113) (lf 1099000913752653832) (lf 16174932113) (lf 16174932113)) (node (lf 66528305913909) (lf 909835982755938374) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956877) (lf 878307492130979886) (lf 909834881834975280) (lf 9731956877)) (node (lf 32439284441139) (lf 954855485616848936) (lf 32439284441139) (lf 32439284441139)) (node (lf 5839151175) (lf 945860935041040404) (lf 5839151175) (lf 5839151175)) (node (lf 1056891) (lf 909801896485879816) (lf 1056891) (lf 1056891))) (node (node (lf 10537361555) (lf 1080983770423492698) (lf 1098986069003108412) (lf 10537361555)) (node (lf 35737953542185) (lf 864791188308672564) (lf 35737953542185) (lf 35737953542185)) (node (lf 778319) (lf 1004413778718703654) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 945832893065068556) (lf 3326229) (lf 3326229))) (node (node (lf 10805813393) (lf 9150539902853831098384) (lf 10805813393) (lf 10805813393)) (node (lf 1663171) (lf 8855446074954330406990) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 1004413779524010034) (lf 1925227) (lf 1925227)) (node (lf 3359055) (lf 882786895388966932) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 801734195516096548) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 92362466721816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13356277897) (lf 122607895044152) (lf 13356277897) (lf 13356277897)) (node (lf 131957302051044) (lf 105015709335608) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624270987) (lf 95668450738200) (lf 828753597881057318) (lf 13624270987)) (node (lf 7315267621) (lf 7084306414808068325404) (lf 7315267621) (lf 7315267621)) (node (lf 133605361377491) (lf 891817738975625228) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 111057654505546) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 878304194132918326) (lf 828760191998033970) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 8855364989270316662824) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120868889) (lf 105015306240036) (lf 8120868889) (lf 8120868889)) (node (lf 1958111) (lf 8117369107938839773192) (lf 1958111) (lf 1958111))) (node (node (lf 86322065875085) (lf 1116971880478343184) (lf 8707773038774536716358) (lf 86322065875085)) (node (lf 136352328261800) (lf 981901273039798324) (lf 136352328261800) (lf 136352328261800)) (node (lf 1876163) (lf 891817740988891178) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 1062926485121630220) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 129749620228132) (lf 4630814725)) (node (lf 31338833174565) (lf 1080959575597105176) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173196812426) (lf 122604673695752) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 12818645052) (lf 1974385) (lf 1974385))) (node (node (lf 79174300680324) (lf 136350381572120) (lf 945849385739583530) (lf 79174300680324)) (node (lf 131403384971431) (lf 1008892084880834588) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 1099000914021089292) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284664) (lf 1099000918718709842) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85771907383428) (lf 927848738507571264) (lf 9002920932959310135346) (lf 85771907383428)) (node (lf 93696104730989123407855638) (lf 9150666016837537234984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 115461539381284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018081) (lf 747674506507878412) (lf 17249018081) (lf 17249018081))) (node (node (lf 221199) (lf 9150341744470226436112) (lf 221199) (lf 221199)) (node (lf 35738221977629) (lf 8855392018564662329398) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047258181) (lf 107764957872176) (lf 7047258181) (lf 7047258181)) (node (lf 3408183) (lf 765693303332306964) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355786375) (lf 3342709) (lf 107756703416356) (lf 13355786375)) (node (lf 57728186064937) (lf 954865381221548056) (lf 57728186064937) (lf 57728186064937)) (node (lf 12322920488879339945998) (lf 945830694914506760) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846332147) (lf 990899682979577924) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706443) (lf 878304193193394216) (lf 945857082320945200) (lf 13892706443)) (node (lf 62125695688721) (lf 8265123215508996046876) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470319253) (lf 860288693830090772) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846332125) (lf 6124949611188743929864) (lf 16846332125) (lf 16846332125))) (node (node (lf 2214797333) (lf 963886881576763476) (lf 8707746009480191049784) (lf 2214797333)) (node (lf 9076653868811560468630) (lf 7822347324439237607470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 122606686961702) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 765688905688498188) (lf 3211529) (lf 3211529))) (node (node (lf 1826959) (lf 8264979093723850162192) (lf 1826959) (lf 1826959)) (node (lf 96718788228421268019740704) (lf 8265123235300205346880) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911047) (lf 134153237332016) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 909808493555744788) (lf 3342661) (lf 3342661)))) (node (node (node (lf 92918464454791) (lf 878304191582781456) (lf 945866977925742628) (lf 92918464454791)) (node (lf 1053944579064422562) (lf 1008922871206674456) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16175079569) (lf 76972189581324) (lf 16175079569) (lf 16175079569)) (node (lf 13724918087123332661300) (lf 1004418178912763974) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10805715085) (lf 963877534318641198) (lf 1062957271447273520) (lf 10805715085)) (node (lf 133603213631667) (lf 1116985074618105896) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 1004423673115541524) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007727) (lf 747672308155727880) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 1117015863829921888) (lf 1062960569982206012) (lf 12550627475)) (node (lf 66524279119913) (lf 1116992771199516724) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827023) (lf 1004423674323501094) (lf 1827023) (lf 1827023)) (node (lf 3440925) (lf 1098955282677366796) (lf 3440925) (lf 3440925))) (node (node (lf 15100813457) (lf 8265123208911926280208) (lf 15100813457) (lf 15100813457)) (node (lf 15369674949) (lf 8855401042256591503444) (lf 15369674949) (lf 15369674949)) (node (lf 16040960235) (lf 97863514972210) (lf 16040960235) (lf 16040960235)) (node (lf 3490127) (lf 7748515297854340235284) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p33609 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49aa2dac5b525254b4e0fc9254a3fb15f48fe521d84224872902c3d12409477602591dca5a3010c943813e8ef3218c3bc52cfa39a1092966c113028d1e263c481c4a597145c5d652c9807a0ff2963d25b07f94b16025813e8f83218c3e052c380c20782960c6310ca54afe33d92bd87fa4aee3ee885ca57307e41f252b78eea217295ac5d108054ace30d861d0b6d060e0c18148a5630174034842485871c9416181e0a55f01a42f3841a81c3038406e802887fb0fac1fe52ad8aca161a955c2e305ca279a954c4b30996131c7ff52a78d9e158c37744a787f2129a952c3d301b247d2951c18301aa07823c2c1e9106a065c3ea8784a5431b441d5529f8a3e146c2888a86a53b18b431585b6a5374a6c94e8a2306de288294ec38706ea2c0294dc38906e60e14529529980ba010c0465199a00612d48cc529187d600f409a925b07f9129e33684a6977b2ef4948529787f20fcc27752958afa1a9420a850aa30b3ff48c284bd22ed444e8808fe7097a444a253c11d094d4a4e2d3801f046d0eb61e783ac977b2ef41c1836d160d2ef658b837117794a4652e8a3106d629ba947c11309514a3600b801f01194a2e93f9282a513010c0a0928780360232942c30d005209dc0c083aea507017411b52818af615f4251527f8bca178439242f984160be293ec2a3055a3d0a93dc3f90226129a93cc6d10759489e39b9226a4ef0fe425352758bb20144939c5f100f249c64238763904e1d8a15dc0cb05750ebe1e783aea4df0f3c36883aea4db05ec0d9526b8c1e029414142cb87a60b2a934c3cd03f20f82933c5bf0be1498e16392618c7218d42db4fbb89ee149a7d4d26124c63ea42228fbaa4c7498493184431f5549962df83fca4c71124930cfb71f6a113c7d2525fa392497c9308b77070e2dfa930c36d06ea2e5292fd1c914a2290c1b78a44a4bb1c4438386c4a337112c223919a8fbb209c3ee4775904e1dd292dc7df0eef1f243bb51cd8bce47323a3c3cd0e8e487a92cc74704020f9292bc62707960b7c06582b8a4ab1cec1f252538ae21cbc2c1525183fa0f92927c0c50e6a1c92926c3f50afe15f420d524b82c6132c09a47b190ca1ec2924c6810b6d491e08e84aa867f0f2419f475f8ebe1f62915c3c5245549161fa806301ca106a921c09b087549062be91d1005205dc0f0523f8f961eae43587aaa47b15c42c18195247720ac3bec8690ef91fb639785710c4a118432587ed0fed031636686cb0b6d03060608011018908d61068234a473026c21e51cd841a47321f3c3cd0e820e3c1f35237879a0f9a91ac6cf0ac61bc2919c1730a6148c604d843ea45f1b4c24e853ea45b15c40fa922b0b061f44418c833106148ae0fa83dea453011c8f68028a44f18ac39252258af2159c2c352238af60f3c36d8724a4431a24377521f84020f9a90ec66d023a0c2290dc0d9036f07f408141b5836a071c0db52198642134c0838136a42f170410a52158bba015c206521380ee48463ca875f90ce1d7a907c047027d19de10287930fae210410a83fd0cee17c2363c6d10e491b0e36387090d85483639b86eaa417039c05f52098e961f5a903c0bb033e06940f052058d52056c1ad520383560502900c66b0db60c2a8ffc4bf021204da8fec6a902b614228fdc13723f31e5c3b9c84b0ee547de0e581c905961c641ae51f58c620b2a0a4c6cf0a7d050e0a48013028547ce04c80baa3df0fdc8f751f1a3da04fa8f7c60f014a10f28f6c10f021a07828f2c1ab0de51e768f2879c85930f4c16446f58afe18ec23646f38de61c1c37a51bf842246fa8f5c8410be11e8e87d844921ed1d5e3ab87a28fd3209c3f447ed90d621323f0c8650fd91d2e3a587e0a3d31abc2f851e78fc2479643288408feb21443fa51dd87e647728f1c44921f5201e420885723c11d463a88806800f001c00088438bb2102a3a6c74d108547862f8858d0cf11f8e3a687e28f671abc7ab479f8f3e219c3d951df90ce1e7a8eec5d309ce100a162c3d30589476e432879ca3b3176c2f851d783de15c4039858323ab03d48e9c82f0edb21443b651d182aa0564014415782ae054c01443e5879a0f928e7c6cf02fa14fa8e6c069046d1d6e0fc83e487bb0f141ee47598c4e1cbc2b980cb03e6160c414882f0eb61d6440c876d109e14c4078844d0c91472e0888308810b01fc0428028a39347248e5838106d2294a8e5d1c9177a0d9c53751c986f60d8c1bc8a5ca38f3da47af82ab215d3da614f829d050e3da28e2cf43207e0a6480e51c38a3a146c2878a8aa3830edc5e251bf8222198c18451bd839207440d951bba37645742239162a377112c2289158a37346e48b2845322b146e6226844722bd46de387870d0342069c0f051b18396074c0d9511f868a0e62821d0432362447a7c0cf811e8e0c7c7d051b1a36241b4188912aa087410c193830f064641528d9d1b3064e0c8c82051b58e1e1c1c0bd83aca3630c541959044920f241c4a8888305be23da483d1b1120e0b6c4495121a06a0c7c864511fa23e410e890831b0662410a890d05d062e44828d9d0330662439a88fd057223e0c7c8ab51b185ba0bc443d51af80c201940f051ad8092100a8d5c047028d3b9e25884c1200d3b6e8d58edb005a00c47994edba3563b9c01b8edaa35700bc01a803b1db946a614b82a3055240728d3c1f507b5) (ReplayFast.packedGroup 6 0x7941e6874507ca0f8c0e381c90396073c528839b01ea2d3c31891f5045a0d34392891d12321b2c95992c081eb01cc16c80cb23ae03d437d87670f560ae415d8271042e147428b926f174a489c5d6407180de2bfc5618bb50aa6276c0588bb705de1cbc8eb8a5080df2b0c5da855313b601bc0388b9505ce06fe0f2812387824a6a064c0cb05b603c2038c9db123a24641e6874507ca29440e581cf00e20b4c5a7863123ea0894960861d2566031439286a1259501c63a28a5107c60e345bf814d06c20f940e38ac30aa6276c05892f9079215c40f280f10ed61d9c3b687c10eaa20bc0b88583170e1be493c82f5067d01be5618bb50aa6276c0f28bb7090201bc5ca83c1263501be11d873b07ca0f8c52881cb06c20e345bf82eb029a154c957882f10961db441687c10e5e02c40f2891b122e4754078807100de06fc06480cb23362d3c091863b0e920b2c420821706821c0434a86490c96185c2f853318e260eba997c60504fd4cb61738b94a6570ba45ca5329858a0b2c31a8282a64f1ce41008586a64b1e6c3ef53238f561d9a990c55b0b0d4c7e36484290a614c760698460a6170bc439881e701624bec066930a832f1b6c2a1416d82da065a976c1e905d602bc95792ed105e06fc3b680f0a6370bc494d531985b6032c97d5317808e02f297dc3dd25f603c298ad2e50c914c4e0ba8530a623017411a530f82fa1502986c62508bd4c2e2378b9aa613033431280f304b6192a983c49702914bb60f492ec8c9b061436d85408c8f193437d8646a60b07a42c1530383ce4bf2980d1cf092e2eb428b8a50a5ff07bc52852fd8e620f7297dc76f0fa14be6066847117354bde2be8497239d4bd606c82c8a5e715a497142b387ba0acc3d487cea5e31ccc1ee52ef8d1a1baa976d2af24760662975c0d925b94a6e399929b07b94ba60b88198a5cf1b3c2a052e58fa62152971c1fb0b0d4b862c1883110a54b7e3fb8766a5bb18c416452db8c760b22889d2a922254b663b68780a5af1d443ed52ad815e03047a152ab849e40f2951c3db25371f444188582a5171f743c75285a1ca43642298f6ca4fb05f45d8526580b2016c0f051d5a3aa4aba931c0f10c921dc442a524b8176492600c808ca47b172495f52338822142a916c0cd01e5489e35491fd09320d7c08e830aa44318c4163521f823a19b4185521984224a1233bc5c90ced0b0e1e982c2a40f011c90352178b9e49228f0c5bd23c11d662a48758a3ef0f4c93151a7841a4a2a8cdc1e92479201e2de8806a3334aa48cc4bbd805e492a438c3c5245921be2bc92ac90db0b84955486b8af64a8a434c44d2335219e019926490cb1b349134863855249f215dc3cb0575218694d8bbc90b715cc9194851839a47da3a1c743243d210e1f68842909f081490b4833807a4862413c69b0d79208639a922087bf0f141ef42b987960ae2219c3ef0865160e2b88582880f0fb4203440d87da10321a0c3c90681087e103821e8437081c10d421d840e08721a1c3c906850856102821485f7082c17d47d5878a469a1edc3c507b50f661e283d889230fc4248440987da1022205c3ed0815103e1f6840e891b0fc4246449587e21252247c3f1091d14be2b9852e8a6315cc298445f8aee117a3c5c7d50f151f4e3ea87d28f8b1f543e247718faa1dc20e2c83303891e0e41987828fff20cc3ff47c9906620823b7c8330edd00363e4800c8f5f1f243d7479b8f921e6a3b2c7c90ec91ede3e487b68ea7209c3a94815904e2052404c8271011212e428884e8ffb21443fe47a990a21ea23ddc8630f75206e434881a8fe721a43f947b990d21ee23d3c8690f4d1d564358754903321ac40c47f790d61fda3dec86b0f7920fe425885a904b212c41248139096204a3f7c8610fdd20464338810906f219441b474990ca1d22401c86510051c164388704907b21b4382483b90de1c122cbc83b0b2d20e641c8596906f20dc2cb4791907e165a3c7c83d0b2d07163c781c48f1b1e340e2478b8f2207123c3c78b03891d563c381c4801b1d5400647538ea600323a7c74f00191d263a4800ca5ab012c271840289fb15d427e445d8aee1172230c57708c1124e1f884929dcf132477352b587e64ad20c1c57b03054a861e792a0829315ec0a45283841a4a0a8d6c3f3235949e61e79278a51f0fe494752af83e6494a915c7332455490e1fb9242a48f19b4923523187ee48c2912c1fb244948061089200a4730fdc91c521587da4852917c57b245d47d61e991f4a39f158c8e742c787a60b1a166c3d3059911b62bf846c84fb083c13e4281841e0a0213fc20f04fd14ee2bd853a88070fcc201444187ee110221dc3f7087510e61fb8438a39708448e5435987a20d621aec3d106b90d7e1e8835e89470fe425143ab879e0eaa1d4c3cf075108de1068236846708341194239841a08e2141c20f05050c1610883048613084418444ab87f212aa252c3f9094908c610682308a1b15f4286450b8afa142a284c57d0a110d5e1e8835686b70f441ad475b879e1d6a186c21106190c1e1088306861708441854285841e0a1220dc3f5083510f61fb843c887f0fdc21f44a987f212a2282c57d0a09141e2be850687c70f341f143e1879a0f822c3c5790b0d150e2bd85428a7f15ec29f453d8af614f22a0c57b0a814a4e1fa92aea5030fe4940526b841e)) (q (ReplayFast.packedGroup 6 0xec2e582150f2e20fc9c286ad0732497c6b242d7a6ea35849b982d6a6ef20fc3cb53759a1e0f441e6937505af0f449bb83cd16ee2bc41e982d696834dec1cb42d785ae2d029bbc3d1079a0e549bb5387808a100a9c2c3cf07a20c1c32a86630cf6362a9c1c3cf07a2041408383051ac14e06330928ea6ef4ddc1e68d6526ff4dfc1b5837114894dfe50f836d15e94df61e883cd07294dee387871d0d794dde9bb8d0ea6f31af41cb5377a6e635841e883cd26eb0c441ca8d6485af0b5c6ae5373879e0f4418393190cc6331c6c583351a1d4dc61e883d326df017411852fb8e6207c417892faa6db083c10682c68a1b128428647a78e7a194a335c66b0f4d1d6616f8758a6d71a14346926095ff034c57f45978ea2165a9b4c7090e32194a9b3c079242208529b2c1850db614fa9b1c7350d121b029b0c0d501ae00a29afc56702df1cfc97140ad815a05bc0cc535d8d4e0d7a561c1f315854d6e34b815106814d660fe935387264d4a797d11b1e5e094c846535784ae40f29aac5cd07f94d4e3a09236a6a34d4412f825121194d4681f825922353c9e793935120b2094c871535184c2096c8194f279e163c9c12a8ef2a69f474428552298132083c914534d8132030a9a5c375029a1a4c1a05349a6920aac152903ca6933dec14f8f52a34b46947b6829f1e89469615582a5206545b67c7829d20b53ef6846911b053a3ef28b5d16d22d61acc8d2516d8d5e1adc8b65347816a3df28d1c5190a3e2ff28c9c15b0a19046e7d488692326114c8d141178236045c0f05345892e14129a1c00f0032030a3a1c3d1071a1d0a9a0c3cf02f6078299fc17b075d4cf61488d18a67740d47b7829121514ce604c87a58c0a0a0215cc627076609cc15887a50f521eac3e782b903764bf2989c6c926254cde0bd9278a66b198c34753338ad207ec936532d85c602bc7a1491da3a603c23c6c72f03e624723bcc78d01e10f1e02080ba82d3125c28440e982e20f1c0f2932d032603a407687870ef205a2996c77f0ef61de43aa80eb02d14cae1a2826a843f013c10f52f98c764be2992c2c503b20d7a98dc7fd105d4c660888304a617056c2855301819a032c5b152ff81c20b2a29ec3f907ee14f297cc0e505954bc64148582a5bf006c09f52db8f162002965c38d246e4a6e384870b24a949f63a68838a4ab088416581d906b9490624b91fc82db039496d4125824a05b291fc74d0fb148d602492b492370f3c48d4bb7808649940144bb5a4ca02325d8c77d03312e960fa929a973704440a24b958b3616ac34740f581ea117a5c3c129032903262c191d301912d3e40d882a87bb0f740cc87830fa12b0e06680f094a34c941fe491d8c4a0334931412383960f92037c06f08fa048a48cc22b05fa00a242ac74524a1048e037847b0245214e0bb81790109048e5db8123169e4caa16cc0b92481048e5da92ff00de2edc5da812315862d3c5ca872f0c32294403781f7123a2464429885510621f4c2c192f10a920b641d98bb1016e02e407b8b870af605f48e786cf079e07841d6815724392dfe0bb81790051048e5a78b950aa6048a16cc5450a920b625a7c9db00dd2946324862508e62e6a4edc1fd24a91e363b6878c8df3206c3fc466782f649ba24ec177027606c2063c7090e221bc2037c0c713b601bc24e87012659127606389db05d62eda063c0c700de07060fd856903810bb67bc8f7108863dd214bc7670c4a10a43fb845e83831ce42c340c793b60bb4037891d12322ed414b8701172a1ccc37c81c10cce1cdc52883d3018e15442a48ba5176215ec8e7817d0d9e48d42a0849d0c3648e495980e524fe47d2063c3d30e6e1c045ca873305da247448c8dd521de160c1d9882f170e1db40bd86d124f203c437886ef018e198c8fa927f2565294639b8b4f26320ecc5c3817b0da249bc37880990c360a02333c9db03821c045ca873305da15140d18583253620bc1d9876d170e03c406483cf0da249e439b926f018e03345a7809923ea2e6c31880bf0afe1c9400983530cce0c220e0c701172a1ccc1768c8d19123dbc1d98b870e6e05ec368927905ea29442a28583105a20bc3e0876d01e2032406381c1169e47d431882170e4a1a441a9834316fd489e22390fea3af1a843924bad88522bfe314845e92371b541d687a78cce1c92380c1f90c471d141f242af8c520ae214bcbb513b60bb40378bb7052e1be4240857f0c760394164827115fe026405f802b1236186439792af23aa20ac41787a70fe6212c15784590c92191c12d85cd0c460854380926695ff2edc39782ed25a629445ca854523aa21c47bd8f4300da096c1b0826f15fd29467bc891b8aa215245d293011761245e2f887018e9a1e52176c1f103e62e5492c8bb4852f276c5a780cb176e0bb492c8b950e620a5c37cc0b313b51a5634a8451089643da34ad0fb088e442230bc6d9075d0bb65db89db019601bc5da872f25a62e54176829781e201c498c87670f560a5c92b42eda5a62e54397862705da192442688550f561f4c92b829525e10bb6156829925e248fc92b42d9a4fa06ca0dfc6cf0ab61bc2038c0cb0c4e498a037c9db158601bc0388479176d01c6038925907822e5207ad2df01e101c692c930b172901be5618bb50aa6276c0378aff00e22e5417681be80e301c40378aff15862ed42a989db0162) (ReplayFast.packedGroup 6 0x384c70f8c470d2e38649d8865b04e91a5e26e84db19be389c083832101564adc5de427587da12b420687eb0fce1d4413a8cdf09ba4e2470c427584120f3c1e9802f020e058c0068a6104ea28ea0a8c2d7008a108c38e93a703b6142c25683cf0e1e07341e8823b1d82054434b8c2718d217643b08c7509b613849d48c5d0b0e13dc08489170d5a1a0c1838c41185a196c2e084910be21d344024917984e042427b8c630bb21dcc620865b092220143f1840708b64e8462c852b150a303c42ec52118151dce1e783d11a1d1d862ec85bd0d5e17c44208845100620fc0558c411afa317427b81090cae1242055c5bd064202aa34bc0451d8208ec25680510d2e21743b08d011a1617642de86af0be221043a5840d09ee33dc6be8cd90cb24eca3b0c051047612b41e883cd005e058c03c87610ee6204c48b83991daa058c1e883cd2746387c7dd91c91d622ef46be81071bf9245e11d802f02c647e49dc8d7d1c121d4c6ab485d8d2e08ec256870f039a136c27093a90b0e2174017805102c601e43ae874b1006245c75884f702122976206858d0921245e2ec8843081a116c27b93a11d563a5c27e84290a2a2a3242ec05104761c749d381db0a160f441e68d0119ee176427b840d0e9621049d786b70732337a34bc051047612b41e7870f07a21c7435686bd0d06136c18386971a0233dc66c85d909ee042c32d880d881a1244403c7510fcd1f162e08917109d1a5e017805102c601e43b088131f763ac46fc87531a7d054611d84ad05ae4e9c38781cd1d0e314c676802f02a213842c386970d0630846994697a74e138474093a902c60f441e684fd0d6e0e6470944fd9522152454a415185ae4e9c6768163005e3a1c38e81db0a1612b438783d1079a1af474985bd0d5e2a2c52e8a6f0d2e054440384831afa13f46f9880d06421f146b4935a900f33b40b18e930d5e0f3c53183d3148216f401784ad1cf613b408486570cf2201c42e8859100615943b1874d152a01f42fa84930eb305d436487589d83011421184ad274e477496a84dd276e3b047438e931cf616f435786570cf208ec9d3885f0f3634cc1e783d10062213c18f93191be54ece2de85f1108a4eb641f86789d830734387858703aa1c5c29f871d0d7a4e9c0ed850b277e3b0475884f727661c3c38e86bd07a20f349d653bf80a21c3c38e86bd04764e9c0ed850b07a20f342ec93bf1d7a13dc206874b10824eb49d7c3d3079a17cc5b78bdd05ba4eba9dfc5d90b7a1abc2f888410e96210c206845b09ee4e8474b8429277b2a449ddc51718314ede0e6870f0b0e075438b853f0e3a1af40ed850b276d4ee602880790eba1d2c2ec91f9081a13dc75e53b798a631a463a8c6318ba1abc9dac4f72767304c2a48c0ea763384c27b8e18a75f2a2c6098bdd181e059c399854910e14eb61cc93a2a757146429089f893fb27f44cf8517140547e62de86af24e936962bb80d3038932c613e8d9299570e5470f4c9f84fe364a63cc16300f1308612d83cf07a2058c3a983071be51d4e083831d23f102ae32c8d86808b4e9c0ed83cf07a21c741e98403001e0044009802b009601140248231047208ec2d185a50bae0a143a9843d08e6142c93b80ab18f232ac64f8c2102c613dc25a8a7a81571c740ed850b275a36941f680ab011e32c41488c2c81570fb493b8c371b5232c427b84b5015627c2647c8090f311d4e1e783d1061a1d4c64783ef012236949d58cb1275b367c1488d32a75730b41488c369b4b33041488ccc996301441e783d1061a32c468a8d1f0412041c3a481630eba01e2658c051079e0f44186820519621d2c3a4840d0212041c27a92771bf132c63ae80b300ed323e6d282911a711d4e6588c79193e323c6538c2118fa321c1f6820b063a041c0288093109e1d4c3cc53a98e2e075426d84e10a7d4e9e1e883d3274b179c0348238a7474e8c35b86b31da94e8e70f86af1c4d4e861e883d3087210ec9cfc5a3003208e29cec60324614e56357867aa70f006405e538388c647ba9b9c5d9080d362e29992309b0f1abc265867a9b03174c27091ac9afb0f3c1e8811d0cda0c326bcc9e905a62d726bac3cf07a64e5a6b8c3cf07a64cba6b4c659020e35a417c87b50f621dd442b8135070e19ea6b4c36f06da35a26b6d2b7026935a609a92b70cf535965c982db1699343e331830685af0b5c6874d6189ca06ac0a14cc78042051216bcd651ac20b5c18b8d689907183c1424c3387a20f341cc42d785ae08ec6c085c1186635b401f884f0f321f741fe84ad099212c426084c7198e35e46be8d8b0226198494785331aea111c6418d5d835646aa619cd8126e60b5c39083d107a60f349c18d871ae230cc04583991aba1e9c3218b93169a0b6c4ec4d719b0217049b982d704760f441e68031109e1e543a693950be2176420e8d70a7074e0c16b826b0ba24e1a9c1cd810b824dcc16b823b07a20f34256939d198e4e0c01d884f0f321e543ba874d026a0e6435685f10bb2058c6b8841f18654e766c0870f0e3a139c6c5939b8d7a4e66357806ea72f026413e51f9826a47e442753958d5a0e629c9c5d900a210329c8c13523f208529c7c70f0e3a1b129c6c5d924cd4e2e32d9389821612429c2c4df26eb044c0a2537384d20b5a6b2c2d704760f3c1e883cd060e487498c86631af2331c6c584bf066a))) (q (q (ReplayFast.packedGroup 6 0x14fc026801900ba102c21f842b18b10c56714829b1b7d054664181511a5a1a5c6f641519906054468f83151aae0c6c694431582a2320c68f83151a4a298c66083191a51298e9d38d330ce630b402880331a9617640ed871d0a161ba46a284c107fa1f5c3a5840d09ee34fc33086418226137c93b4315861e34a20a8c31502a20c5c18886150c823922530c4ad07f9210e007801b0289190601f93a70dd238fc7178e0d1c7613041fe8641189219ce13293708c2b08ec9b8823b07a20f34655825504b630ea0a8cc8302a10c56641831f02a336d41438d711b2503d607a81511906185418a8d4b063e37f218acc830ce24e9c1e883cd14c234cc6a88d1f0cb20c543398d25185a210c11d8b4094c3320c18f8e03053e36d230acd2d063e37b20a8c1510c233104696415181ea4e9c0a88c6314c218446a8803f0c2a31bc9b882650476389410a86b1122f1e543a6938c8c2b00fc2ec865904160fac028825b18ba19043a5883707fa102c26684bb08b610ac7638eb71d4614cc9d0461194c2176432c820b07d60f3c1e883d30c2a19cc6168051108608ec11882330032168c1428d150bf611143c78d390fd2184421e48438bb2082c1f584451a72311c68a85fb122e1e3a339c6710e421c3c38e83d3079a4dc413286531a32349435f86430d622dd45f3808b05b6281230ac659079e0f441e986150476096c118823326e2210c00c85a30bf60a1461b415181ea19cc6a58dfd007e35f40a88a631d6119ce9d386731a6637cc01f8d7d02a239ec531c23b14c519ce64f8d7d02a208ec3398d511d6e00fc531c4bb0cef294410a467382a208ec6be85d907d60f3c1e883d30c2a34fc32b84bb0ce608e42d185a5061a008408882851982345401e82090bf64a2c1fe467387d60f3c1e883d3009a006400d805d061a30b42d58867050a1f5c68a820914c505461e783d107a608c4119801b02a1185601f82050bb20fac10a86770f321e543ee874d07fa4e342f786730c2a20da07ac0f5191d327e9d383d107a637b46f98d1f1c0600fc6538231047632c44274c8f879e0f4c6418d1f1c06323c2d18293193d32c611d85d90f2a1d342f786431b69329e64785a3079e0f4c00c82850526364a647c3cf07a20f4c11c8019052632c2641c3cf07a20f4c18383050b4a006c11c4c75879e0f447388d0f1bd903d607a8a6098a702641424a619a963b3c14f8dd68c23116c20540f581ea29843088c419cd60a7c6df4611a74e00fc3088c6f1d1a4dc4132823b1c4a0c4442787950e9a1adc9c646118c22311c6208293186d31061e883d300ba08e42d18c409087111401f83eb18d2082c1e788390f221f8c3cd88430476213c18882930c2249ac6ca8265186d210e9d383d107a608c41199371009a00642d18c5318b210f422d884298d34e9c1e883d30bae176411c805d18a5184638b83cf0e420f441e98c410b46184411c801904f931061e783d3053e0a4c13f8d8e94c303d49d383d107a634b46168d331aae35449b8805d0bb208ec68c82390c8616942f7884114c2111469c4a6187d6082c6238d150bf6310441b40f584164e9c1e783d107a603d411d825b046208cc6968d331aae354402680190b4616942eb83eb050a34542fd84451a7210f422d88430fc6310441c40f5a74e298407a8e4d18c734cc7468c63088a39d2631d3a7188e0a4c6cf40f581ea34b46a884451a7217641f6820b188e34542fd89170f1e1954620c65b1a7e0f441e9844f08a6351463e84d70a66026c254843f0036168c11c49178066176402887e90ec61f7420680790a260ff207ac5d900a200c407a8917109e1a5e18b8e288c8300c42ec805107a20f343ef87d90eca1e6c3a68077109e17bc2f8831105d61ab41cc8db681eb00c42ec805107da03d443387d70fbe1f643a587650d2d03d60188c4118c6114c22280f5109e0c5c1498d9681eb176402887930f321e543a587630e9a210c03c80770bde07ac06686430c8203d2631c0310bb2014463187990f2a1d8c3a680790a3e17c2631c84f062e391262ec0310bb201441e883cd0eba1e4c4208079109e17c41c086ad07323892620cc41188e3a8c2238d75196d311e1e783d30c1e02941424c4188a611146208099014a329a620c3cf07a609f2613c6430bdd29861e783d31ce2355c76c82931b62114c2228cbd1d4e026c64149178f261e643ca874b0ec61a5e3a6840d00f214642f8404585ae4e9c1e783d107a601142cc85b90b3616742e985d1046608e411d804d0032006c02e8285061a29841ff86971aae3b641498db08d2f0f3c1e8830d07a60a1434b8d1f1b260a4c7014697879e0f4418681db0e1e1c7410586590a161af493b8c270d2e245c2598e7a8d2f1abc1e783d3050a176434b85f11a2a298c4204c278cb23a1c6a58eb100620c7c27b84b3021608546478490984300c418f884e94c717641f6874b106e210c2fe85fb08b610f47514a6198ea31bc6298c69185a30dc62085fb07da176435782050cb249f42f846978bb217c4424879b07a20f340189275109e059c18f8696922f3a1c6998df31d2600c432c831f0d5e19ec9bb884e8ec3004c20146978732379213ac1630ea505462d2830c808b0b5c9d381db079e1c3c1e8871d07a60f3402284230a160544118823326fa013400c801b0b4616942eb86c5050a0c344308d951bca) (ReplayFast.packedGroup 6 0x33643748cae9aaf12b42588d2d1959337e65a8cbf098e1abc66f4d0f8afa15ec32a8657195a33b608984aa99bf16fc6878cdf108e1f7467683fc9a970d141ca4d458a322ea269fc57d0af604140848107195a324433684aa9a5b15f42bd8d2c9a7319849404d33835a15b2696c1130949347e1fc92469a1f320412a8c8c9a170cec17c4d01866a08523dbc5ef0f6e01da67bcca325263212676c03f1901339e2bd857f19c7180c21c4cdf8b7e15f42bf938d19464a4c8ec8c8499b3110c2288ca88db71b6c0c283ae8d2b16241fe42ed8d2a0bb2669cf351fbe111c7ed4ccd841a09a2660c73d0d891b1e39b86c6984f09846134cb7a75627f2658c057043932661a28238992b00242064c8f8d5e148a643c6cf0a75320e302861e98fb180c21e4c758c1e10fa629c2612081311e2ec805108152d0e1a28236955f1b44376421f8bb6087a528c5d90be11e7e1a283088f23028c05283ae89e31aa48c943b5808e051c19ec02101850c3e8ef879485af14cc9474285807e4d5209bc30f050a13c409b82d7076a0cf418b831d19c50cf62e6803f095a0cf45288b42867b173401f84ad06790ed62e6803f095a33646f3832f067b29443c842d7955e325209bc4f1061e0a1464c8ded008a339c1da833d1c1e0c7401d8e29026e1e442e38e6b18a60a3c6cc41379c5237b46738107063a00ec25683d1079a1e4c3cc87970f2a200c3ba883f0e9a04dc09a81911cbe4df416b8e710732172c32c8c4685af08ec08384ad008a135c72c865b0922146416b91d91cc90ed60228ced00760c74083804518ea0ed43c982150b16162417c879f04350ed68ed87b1076931d66ba8c8e87bb079c1ee44f1861e0a142788de71c52338c01f85cd063a2d0c3cc87dd07fa13246714b43808a085411e8dba89e30c3c2788aaf851e0aa46438d71196d13c6187828509e20a146f68317008a0f3c1e98aaf1b320e846418b42955f314c1548e6a8f6f0b7c10e4791808a085411e828f1aea363a278c3cf0f221edc66c831717060e8427847b7879e0f341978b8307662e2a3c8c28f099213c66ba8ccc861f0a1468f8c7d061e33046948319008a0f3c1e98d751a2a0e84278430f850a34b463e830f1a52349468f87170e1e0f441e687910636355c3db8aaf07420bdc1d88d151772314c27286f0955f34b4694831b1aae1edc55783d1079a2f163448398955f34a41e783cd077a2f123dbc047095a12c42608d3f1a8a044c9014791879e34a41428d1f18fa35d468a83a1008a0f4c278c4f116850bee17d87b70f2119de32c83210b9219f2187cd1f1a520c3c022833d07a20f345bb83d71a310ed610d858d05f10a1633b8d7d079e0f441829319060e008433183cf0b560f4c1428d151aae34fc6968cc1097a01146948333076a13c615b8d18876b0f3c1e983cd168e2d0c5a284f1076a15ac557467785ea19dc2e685cb18e932ae0098021017d327e00c80be98b3004c01080bc98670ff496b84908cef32c401f8cab1afa011464f8361047e19dc67b87731a16316425d8657042a1e5c41f8c328cef327c65884c9008a00fc11f83290ced30ce33d86ad1865327e6588cab193e334c680803f1afa1dcc7588ed5066a337c10a4cd3808a08f411d83d1079a0e546db4cb1995635f417a80451cb2339c01d8cd31962337c10a8ced847a36fa66fc657097e04243c987990f2e200c3ba883f092204d428c867a99a70cd463a4cbd8cae19f2658c2f518e932ae1e783d12631327e1e783d12632327a653c6b10cf5327e64f83cf07a20f4c1828307004216ac1428ccd050e334a427ca51109d327e64f803f008a090c655884f0f321f7462083cf07a2329c6878cbc994f00fc0228243109e1e643ee8ca719620f3c1e883d301320a142d58306996335f46d484bd07f9329e01f80450486213c6be83cf07a2329c6878ebc994f01142ed83cf07a2042425e83070caa198c6534cab879e0f441e98335060a0c1c01085ab0cc60a146d882871bbd329e1f58045040e1e4c4018837092617ec2fe85291db24e747534c9f85ea0f3c1e88c9f263231d419a8ce6993f35f472c83f1193201142ed824305ea081c1e783d107a60c1498c830718ea04140108ce70caa16ac01d84bf050a213c6cc8793100620dc24985fb0bfa14a4735939d1ca5323e6cc8c83856e36fa629c3cf07a618146294c6f908217ba634c2d305ce2d6a631c5d90bdd3176330927698b30cac19a8cde9893139c0a24c2d807e00cc6164c478d5a19ea620c4d307f930ee01983fd0ebe01da61bc03f0ced1e3e3f4878e8d2f00b434b4c3387a20f3492f4af1879e0f441e9827f273e09f207ac7631681011602280f505af0b5c2e085bf1a590b5e73285cd1a9503d602280f505ad1e1e3e0878694c70f3c1e88111061919ce31f85ee82a3180c91c40f5a74e03d4339842481eb03d49c78150862b4dfc578415187a20f3492f83991a4903d607a8151062a1c3c38e8a630d7a30ca48bc03f122e08525a0c05100f1298e387871d0d7e4e8c03746158076058412b9366862b03d40a8861506291a5e07680768c2b01b49d38424862b4e9c30a83151b8a0a6c71746159bae0a6c71f4315862a1a5c12c86148d2f31a401f83eb0b9e081438b81d507a20f4c10a87930f321e543a587dd0e9a0ff49c684ad0d5a1a3c37485a50caa16ac3308239106e)) (q (ReplayFast.packedGroup 6 0x37943ec4e6b80864a1c0a24e698bb6013c127821c9ccb15f42bf8051009e397e74892931b11396630282829ca713646964e018bb617646d4cd13252634da665c43119ea36a466580a703221c3438d8ad51a1a389c35e86af09aa386427b8cfa95ab138456a4da999e236a420e8cea9b53111c67a4ccb888e33aa218c4311c0112262be857f0bb61764665929319e110c62448da90862112c0c88ea91cb21abc7294e598e1a1c6c35e4e539c463a642bc857d0af610749da8e789c9b15f42bf85db0bb235dc9498e789c934b6c22f4e438afa15fc2ed85d91be335bc9498e509b6309546e14431891236a40c8870d0e361af46d88e571ce61abc6f88d6f1c86176c10386af0b7a0fbc2958e5d19da10c432a88390e9a17c41218d309be339cc35784c30b7a0fbc2be857b0afe4a4c72885d91c8614ac72e83f9248e33b46f884310caa082c41b88570cf60c7c6984e438af215f42bd93bd181d383e94984249b6311442444bf188fa187a320c57d0afe36349498e94886315e42be857f08622fe45f885170c8133b62be857b19d9203626685bf0afa15ec08984ab0caa19e2244cda903223a7476680911c1e20346d881911d9a16f4386871b1c463abc35e86af1c0e0fbc2bc857d0af615fc70c84f71d0a4a4c20f8d7f18ce081c027824f0be2210442387490ec612249dd80789c3315f42bd857f181e10a45f8480d895a381c0008003007200b47318c671c46107c7578e850cae13dc4064e0f9d3a383c6d88e1780964ad2707c44d1d95381e2be857f0bb617646bf92931d0936a670091dd1b5236c42258da99b523a72700ccff089633d26f9c25519ad37963a685ec9b63111c7314da988a2395a6cfc6631afb04441854d6984aa372a6a7d1bf1c0d34ce71b83171aee385c6fb8345237d20ce2bd857f248519f63a588030922123c2c68429080d06464198ec5032239a433e86e91c1e3b4a419c1911cd2110c6f24191906619f40c884e71cbd341665a85790afa300428b8c06996b15e42be8c6d8a42468a56acd810af2073c0eb857b23ba34ca419c67d106639a456a91dd1a092b564198e691cb20642419c67d1a723ad42588ad5106600fc6a74ad58b9a353a419c3fd106615e433e8d391d6a15ec6018ad5196a3b1256ac52b1bc920ce3eb81910e1a15f438d85170a42300436281910a2e15f42908c01100619f469c8eb5173a31b4248865b1c0220cc682812715aa19f40e781d7036232d63748e18906719f42be91bf022220ca636c67d1a723ad42be81050212042c6828e01237e20ce0a283450722010c6c28b231b6231b233ec5790afa15ec76b8e431cd2367c2e48e0f1d423b4c22184471d8a32d46be8d690ada06240d58d05007a20cc6d48eb507f2491c9408e010caa19f26d4c6571be647fa6bec1911b5231b47248e431cd236a46368033095a367c7508447196a110c7628ed70b92064426c8eb50cae0ff43ed883f0cf214642908d7c9b53390c7348d9f1d42111c65a84431d8a03f46d48e431cd212b476b85c90afa15ec68284ef252e00f492383fd1c021f6c41f86769c8738ec2bf857b1ca632d49218ea1246a108c6368e431c9a3b12729c1911ca63a84226844b1da63b147178e5f9a0a3966211816318d9394e7098ce71da611542118ec51c9a31b23a7c7510e9d390e0c88e4302c614ac6828e231d6939360c884e31c93058c6824e4383221c342bc857d0e3615ec35e885d2776303a42ec5790afa15ec28c885c9c7f017c9264d6989a612ec6b48d049c771c5438686ec9c4b136c69c4833866a353a33ec3210af215ec91a8e250ada39a40c485c90cfa4adc4194e2f8ba24b52713c579039e075c2bd8d329c4b15f42bd84ad09a612fc7348eb5256a004c2524e2389ba34b270fc57d0af615fc21d8439004216ac2554e0989c615b2220c57b0afe029430784409bdb198c1854d699a5a3ad253cc5790af619042148e088c8315e42bf8a78832306446b48ded1da6387c7078e6909aa190475a4e1f9bda064470cced30e2a1c347078e691c263a842268cb51b021bb2709c57b0afe10ec21c80110b36100a707cd9f088a3a826fec6fb0b0537b66738ea103221ba46b4870d0af21c6c2bf86bd1bda10a453cca750a2a29e26f6c5790af62a346b4870d0e361af46fe4a158af615fc50a8429141d379e2bc857b1bd9292e2be857b1a3d190627b841d1d1506467628d690e2a1c342bc857d039e075c2bd8e430dde1bc452581911bce06cc023939d1a9e3a8418b8e010cc6044432081451d6a1a242958e09951a37f628a8a909bcf064438a870d0dde379c7628d6903ba15f40e7871b0afe050c34484df09ce3ad473484f71d164a4c6fe811106be380e1f283989bfb04fc0238451196906467218ec50af2073c0eb857b1a0a06c40c88df9942e152450a4df3a56e19f26f3cde7149537b653e8a7f0a962842525cec50af215ec52685491495379e7118e430646353a6f2cd9f1d410abe06982ae9afb15f42bd8579181615fc6be8bee9bbf496c0984dc58a4a20443ec4db18482353a6d6c71f0e1a194a6d4c1ab0181367e2bd857f2486339c65a84531da5364e39883d89ad315fc2be8a730af62a146c98d69085232d47698ea1053247bc6d64d698afe15f4539857b150a339c6b44d938afe15f4539857b150a35f69218d6988523a8266fccdf19ce) (q (ReplayFast.packedGroup 6 0x213c72188331c9a332c3208ca710ae217c401879b042a000c249852b1c0e06ac7044ccb89ce332a427c03f109d35b65458d1705f6176c2ec8a610d6e16242c68cf51c4634b43208e43095a00fc95f4a8b8bb6176453086b70e361c34362857d0af615fc0b288c1151604240838e37248e2a466fa92931ac52a2e2ec85db14c2059438d870d0d8a1adc2bc8a950afa2a2c287857b152216242c6857f2522390c53c85491c9a381c9218ad519a2190401a8d6d1b0d38de2be857f1af64a4c73f4ca78b1216346534e1d8afa15fc62b9293186938562bd857f088a490c7264d6b8ce21c3438d939a9acf3724699c57d0afe33de9498d6a94c315f42bf8e152526359a2c8c25b1841163e41c821b05f610c40c8857b0bae16442c785890bb6176468b864119a24e747268cf71ae6358c926804d0032017c6878c35006230843c987990fba34cc6ad80930e92042c6bd8e231a5a29847214d338e2a075c3028d3299ef064438a857d03ae15fc9498cf70c0a0264699c3ad050533de2ec8da30bb20a1c6e44cd18afa15fc67b4839886206442be857f1072176c2ec8cf7032220e42ed821b19a20bec699871503ae0ebc98c83451ab60a3c6b54d33808e06442ed85d90c82175c2e08d33013235cc926804d00be35ac6878c35066200c410a87990ec6337e90580769073334417d821b08621c7c0ef8839197e337c70e82cb26713876725828f1b65337e38a81d7068a34cc1d793189073086c66f88389c0309949414cdf85f60d1498c871503ae0ebc17d81110862073c0eb8d331d26337c64e81b3258934ce69993389bf708746fbd1db0eb9343e121825b186920e66688a4b05f620e410d8df690730bec2188191195a20e46878c850972090c35793b29bef044438a870d008e04fc0d586ee99a30bec10d84310e3e077c6408cd126720b2c699c099008e0444108870d039e1c6c1a291cb07ca16c4014822326f1345e2be857f1c01334668b8d2b0512347210dc2fb086215ec10d8c81273a47743748d3d1a62110c6a44b9981320a0210dc2fb03222e6410d88390dd2334470e83231c7933468ee86e91cc600fc67a8eaf0b8212c41fe87d723b61ba4703871503ae38f418b8dfb1b3e46fc1d7833b068a181404c82811cea35fa41cc2fb08623a4c657421b973206442e082fb086215ec66b8cf1273a334441c8e4d1cae00fc25b83fd0fae476c74b8d331c6e090c18b8df7051e46fc6d3833b0c0a026410d82809d2f0c8c71b4cd18af64e742a28cf519a2397273ac24304370ad410d4c9584aa096c61f48398862335c678852b0322170417d85790afe39d403680fd0842120431f8e97192a08ec12a8838992b12bc0c884431c8639442f784f7108219f633e874b19293a5e2e08ea70886390c6b78e511d2e17ba73ac1910af215f42bd857f084a4a4c1358ea7165a110c59a85150a2e39d2753c2550486357a73ac5c11c86370c6288d6f04aa00c402792729be71d943f54b9985f62e648ee8dc31b5f0a6c7164b9997321ab417d8431032215ec66f939d1b5e08ec12a824304b620e46af4daf807e170410a87950e9a17c472686e90886381a6a2c5790afa33fe67f8d45149933fe28a85211491303e27b8c0e99a33abc2218e98973333440c885c105f633d42e784310af601bc66b8cf1273a33fc1f5803f042a1e4c3cc87dd07fa12b4374868f0caa2e6422184b71d312e662e082051c0e3a745cc883699ff15ec9ce8cf50af215f472b8e5d0dd2398c2958baf0a2a2e9a67ac4df1a5933c666f8c9c99af477417d4cd185f610c40c882550486096c6d78d5f047620e661f867381fa4a6217dc431032231ec6628cd71a120bec3398ceb0af64e7467a84430dd233fa339c57b273a33d42e084890afa48d46c084db19fe33ec2958423083a30ac678825b00a213dc2068a850e9621748f542fb9a1a10c463d8cd71a12064466285c11be633ac01f82fb0b3a19cc1fe87df0f3639d2339c4ad09764a0467d42fb998a00fc6868ea70af64e7467a83ef0b820814244857d19a20ff425684bb19f60fe492384a519ca33740828331173220e417d874d074219ca5ccc57b0afe10bc2158b9899a315ec9ce8cf507de170410284890fae1f6441b874d0bfa19ce3398cd09be710c463d8cd71a1234347538cc50322122491a8423095a30ac357825b276519ce2e084890c0a37cc339861e9ceb37cc10a833119c9335e2188c7b0af615fc7588cc5040a3aac73a8d0d1d4e064424485c107de20e43a6843118f6335c0c88cc50b8212242bc857f09021abc31f85ec9d5717e42fd8cf50882334266bc48901fa30ac6138cd69ceb10c463d8eab19d6360467f88331ce93aae2bd857f1d553ac69218cf49d57490c2228cf49d4f15f42bd86570cb233ec68f8cdc9d471abc33c4ea190ae19e274bc4f710821d2c90a4e9583e64752749ccdf1c5e3272746cea50a563aea73ac44919e936be66f91dd193910c62188ce71b5e39d46624e8789ae34e273ace871b5e10c473a84551a9139d673a84531a613a2e91f92669d0f36bc6aa4e718042051a6d7c4311ce236ba740c57d0afe176c2ec8e5e9b5f11046d74e7b804204fa73ac4e31c2536be15582911b5d39c6673843188620a741538dbc9a0b044409f4ccb9a0a2a0a218ce711aaa10c46658e75088e34f273ace2f1a6139c62268d3c9bcb) (ReplayFast.packedGroup 6 0x1d54978441f8afa15ec2fd8d770ce635bc2df8797095a107c1fc92471ac628541fe87db107e190417d80ab1b1a3a1c40446419ca6137c6bf8d8d0c82203250ac03f1a2519f600083fc883f35ec33e841f190919f60ee84f70f2e12b43398d6f0b7e101421285fb1aee04d42bc857f01fa11142408d890c7e19f43eb884107fa17b401e821b0c811e5e3398d6f0bf635dc20f8c850f2e20262218d7e883f19cc6b785fb083d1e5e3398d6f0b7e07742028425026a15e42bd857f01fa12042b6863f031206ac17d8275007a0ff43ef87d90eee1d342f68641196a3a1c09881091af519ce2fd8d7703ba1c3438d8797190a20246bf8d810d7a19043398839a46a38ea404c797190a17ec6bb8809246a11246c448098bf635dc0ee870d0e36108c4048e2309ce35ec35e864109ee3862404cc3503ba15f42bd82fb02c6202426d8d7b09ee14ac54248098e1a15e438d857b0d7a190427e47978bf635dc0e781d7014e10c409087971afe06bc211818f186a058c50a47978862048405385fb1aee0774386871b15aa389c35e86410ce713543398e188bf707741f681350882356c1048833190a10c413a879719ce36242dd85fb1012384c27084d51b1a35ec08484f70cae165e2cb84909013339c6c48833190a114c6b74797906632142188d7f0f2e35bc419845119091e5e0908d7f0af2073c0eb857b106632140d7818f084630d43b0c1631bf119ce27b8d7a8c831abc6c643978e1a073c132834507ca0e5a244c32f084638b213ac275091213242658e72891312d413a84ad1a72132472e427584ea174c2e88e3a84eb108c25681dd0afa15ec13a91ad09121d8425244898912318425f8ad518ed12260908edb091212d46a1448980a204d42e0825b02c62d0493a875d0e9614442064275895a09d469c84c509963b3213ac4c5096a3aba0eec1dd04e9107e2238d7684eb15f42bf8da883bb07743208797083e387401885c1053e09d4244884f0b220cd41958a9110722982244c1dd0c82107c70e825b0b8204d43ca874d23d109d62be857f1cbd07763cb82751c6e0fc420f8e1d0062096c2e0813503ba0bec339821b0912139c40488670fbe1f643b2874d0bde309c1758e6500ed1e5e2be857f1b924a4c6af448983ba107c70e825b05f619cc10d857d0afe122494991dd0849122638f870d0ca609ac6c4864316510776244841f1c3a096c0ee80310b82058c9c8832f19ad09d620f8e1d0062096c2be857b07f2491c54887970c8234e467a84ad04ea0bea3cbc57d0af60fe49238a91083e387412d8c210f2e20fc055841f1c3a096c2be857b07f2491c5488c210f2e20fc18f86590b8219cc9ca48098afa15fc6f846738862334417d85790afa15ec2bf84ad1a5a38dc33992931012394425b8ca71d09202617d84ad1a5a38dc8ee88088ce70bec2568d2d1c6e19cc404c4b30c8119ce17d84ad1a5a38dc2188cd10af215ec3398d6f096e329c6bf4673895a163e2e991ac83bb042408381dd1c6e19b45484489895a132c25a8808883f108471984211a6e0a6c6e441dd8afa15ec0828109095638da09ac5d70bb617640ee8e1d1c7e35cc09a843105f6334420f8a910b1e29841328672883f175c2ed85d903ba387471f841f1996298220fce3f091104d62ed85d903ba387409a85d71ae6345c18e83291522107c53041dd8bb617645458d7303ba2a4409a8d17062e34ca545c5db0bb2077454881350afa15fc9498d17062e38ca2c7c1350622345a0eeca8b00da17642ed85d70e1a15e42be871b0af615fc2c78a610d8a059c62b86b71506190433181dd2526109427084fd1c0d07760ee871b1ae60d74926801b0611163e2c7813519ee0cbc68b4cf78bb6176466bc57d0afe33da2c7c5d90bb60bec2c78d171d02335c32091bf068a35cc1548d3299af345c74085db0bb204d4198829f1acd2a462be857f1521332e09a85d91a2e0c8c7194c57826a0cac68b484f84b60852404c6411a7238da3dad377042912266b9841f84ca01745a141358bb6176409a8d6b0c8104d6545884f0bb2176c2c4858d0bae15f42bd81351c6e0fe49238cf51a72136c33084891c8612ac01e810500360ff4948924d0fae058c6b98c571bea1ec468541359516213c2ec85db0b1a175c2bc857d199604d420f82fb09ce2e8428b8b9c883f351403785790212058c70e841f1ae6380419d83451bea0be43da88090922145c3448ba0826b332c5458cd71a2e176c2ec8e1d15161624018825b042a1e643ba876300f2002409a4cd7909e17642ed858d0bae107c6b98e0104ca01745a1833b1bea345c08582f90f6a1dd409accd7007604d2685cd0b1c01332e54585890b1a390c6658d6d09ca1224084803d25220ff43eb8803092214646c34cf799ee38ca6c3c68900dd35b66658e430906213c2ec85db09d604846b64ccb9c862a2c42785d90bb6332c6b6c4310b1e334470a8e80999716242c68579021200f494883fd0fae200c24885171741329e0d5856c951717642ed84ad194e190469c8a8b1c6e12c47214ca78bb2176c25984c3099638dc7038e5305f52a2e25685d90bb634e471b84b5095e10c47038d8119a1213e2ec85db151610c46688d6d1c6e213c25784b10966381c7218d810c81213e2ed85d91ada38dc5308a8b1a2e096417d843119a21adc38d870d0d8a16242c685790af6))))) (q (q (q (ReplayFast.packedGroup 6 0x71c0e981029adb49642404c6f875e4cfc0c080c28f231e446374d6b8e261c2c37647918b361c4c38586ed1a8a0a8c14685d320be408c22286730f22418a637cc6f20d6092480c8d33051240b2637d06b0b3616e4389870b1a8a0a248168d330132406414085db056a1bb42e990771ac63bec7348d6723b60bac6374d678066013c7348df700ed358e07e8d5f808202fa3c8c71308ca1e4421e4d5b83ee06b26abc465247135166a282a305423d526a2cf47054a41aa699c59b0b3234ca69cc1f702051ede02787d70fbe1f648ed87650e9a1eda699c2bf046a0064140491984222462038c2df00e1315e3508c568ea700ec3a949178b7e245a30ac3290c2934b69a48fbc85730b7415c4d17a6e2469a689c4c71925285694f8a1490e307cc438484f8b82213a685c5bf25911b1e1e786c699ef0f2c6d24bad81a62eb267ac175263d33663a292368f2f0f043cb4527895a149a10fc24f043d1436350850c99af1ce4437486787d6219a3eac7330fa9334626f9380999715ec8e7441f883e361265acf2704a2097c77c4caf89920ff2649c5c907f93216299843e98cf4ca413e4c578b6616c48e88029082e142a61ac6a9261530ce349833e984f026404a82c89843160c98d8460983f008400980ff035202f2606c17d0a7d2fee0e881c9035d2b6e39087190afa05642858a9180c60782543c06d1e4e29e612e826326ad08762ed821c94e715fc06d81e0916708341fa85e7018922c645888b30b6d25fe0f381f103da261a4b8c9710a2e25fa530ca6114e62e2c0938a6694e704bc0948a4494c3283455c812b158d28568e18a952386144c6094a1385ee0cda48ec60f014a158c21f46338c6616da438c2df01962474957485d8e6621c23cbc2e926051d86066862508c119ce04c82828bf71c2c38986ea8adf1cd435e4527896a132c2648e731a7239720ccc1e9033112263a588370856311a0afcea9088236ca02ac3350642348a029c0531c4a057c02a8ad51d5d01560af81dd00aa014c09a84f70afa073c0eb8ad523ba0bec0d784890846319c0b18a12891332bc01a80b10912108c633448980a2058c2068df300e90e5e0b18a8682bf077402a80530af215f40e781d70af615140af84f723ba06bc13a85530a9e302a13ac5790afa15ec56d854915b9057e2a2805500a638940e781d7195a10c409081af031e15e42bd84230ec2318202ac0530846014c0ee8e251b02477417d815f18c200bc0b1805504ea20cc74c8a790d5a350c33985c124e909d617d85790afa15ec211827518c1057e2e98e251b02477402a82fb0092100c41984f7084615e42be857b02be316c13ac163150a1524543415f8afa15ec2958a8510ba1a2470c405585f620cc2be857b0afe3abc74e84f70846319c0b18a85085229ca029c15f00a60bec67a8431091216fc0ee8055192232b46408d570cb6042c27b803f1865057e02982fb0862122420f91bf068a01542df81351902324c6ab803f04b21adc74583fc80ab077420280530436109407e871f0e1a15e42bf86530901014e3cb8a610a8a122413a81dd0b7e00f41fe87db1026057c29385250fbe1ddc09a87d70e96103400492910d6e1ab402980551d0e285420f857d0ade15ec1cb8e1b183e17ec5424397872e1902530c7971d0e057c50a848904ea07742df803d07fa1f643a6841f026a15e427b867324ce1adc28a8e1b04ca28b23cbc15f091209d40ee85bf007a0ff43ec874d024215e42be8797152213ac53d8a7f09ee14545304a918afa15ec545c66109551e5e0af848904ea07742df803d07fa1f7c3bb81210afa041494881310312190452584eb14f6379c27b8eae82bf107c50a848904ea16fc01e83fd0fb21d342be857b02be3a1c33084ab00260594545879701fa387c1764a8b80ba16fc09a808d0476499c2f785210a322a2a3cbc48904ea15f42df803d07fa1f643a681350af21e5c2f685210a3211f46084797942a03f4244815f1d0e190c3cb829d1c3e33646a4415f891209d40ee85bf007a0ff43ec874d02be146427b8a618ce64e320afca6102ca107c50a805d091209d40ee85bf007a0ff43ec874d0fb6204c3eb874b026a15e42be857b0afe101c0af8c0b0a462a2c60885ef08fa08ec04684290022010421d8ca91a7a0a746e54a8b8e1a15e42be81cf0bd62cbc132808b1b7248dc9d582f117b1057e2df803d07fa1f643a6815f0fae1d2c09a8407081a014c00485210bda1894397858310521fdc22f863f10062a2c07e8429091e111c6564a8b8af215fc2404a61891209d40ee85bf007a0ff43ec874d0fb6204c090857d0af615142758cb5271a2984291854917f529860ee84f70ce528560ee840508492036331879e891307742028425101a15f42bd8a611cba3a1c33084ab1a6204140098e6304ea170401d8489142a12242e0841f00ba09d40b28e1104ca023407e8dc3193a09540c7880894c3203413a81dd083e15f427b8d31091229840b28e1104ca36c457c4a618b82042401d8a159b624e42406c1dd0e3e1c342be857b08620bec10d8c9d19ea39bc72e84f7101a139473188331cae14ac6e186530c863032406ce6f0e3e1c342bc857d1b86194c3218c11151214745ff4809807647ec10a479799e232ea339cd4304aa373a320c6411a460cbc6f54641863a0c6469545fb82623eec35a817303d2) (ReplayFast.packedGroup 6 0x49f44f192751c8549f64f1870b24a20bac16a89e30456262c93ac63b1ad949ce6f89328a4cf0b941758988a433499c90c8ac0a4cf049c0948ba2a43304ac56c422b93c6496490c89e30456173c93989cf1d56499a8f4c52123d149ce31d921909011e163c28582a4cf499c8f485211d79499e5ed852113f5496e1718a00a48f07bc0f589ba9d6f0b9475b52198e1649444f14b338a2e2cca905c051272637ce6f98076a3ff2cfc1718a049ec347fc7a282871ec147fe14e828b204147a650082d316e13aae385871907261afa5edc2d505d627424fdc2eb05aa27323f4c7e91961278e75589fb17b6278c1708a2e9d572f6c4f18a6c97b727ec6c6847b0456173c38587190d7a2f6c4fd89e305c235fc6b9c52116752f6e4fd8d8d13c608ac23d85cf0e161c6435e8be30a4235fa4fdc9e31ae6022c8e7822b0b9e1c2c38c86bd1ae6022c4f187191d3a2f6c1738eab0a3e27d466b81c90842146428589fa9d57022c1738eaa97b7278c6b9808b1d3a1c648ff85190a3e2f6c8f48bd4a407071c29f51ff9d3a47ee2908be2a39f29b4173899c9d630e1c1b68bc293c70ba44f14e1b8aca13ca4f1c9e31b1a08ac2e7870b0e3211ec35e82e5239e2c4a4f1c2e90456173c38587190d7a3ac46b982eb1322097c70d87190a32147c4f191e91d8947ae1cc8268a3d3335c0e48e18a3ab008499451d382aa12a270dc22b0b9e1c2c38c8eb11c361af412f4e1b85d60ba470d51938a422642758c08b1ae735cc6c6847b1ae608ac2e7870b0e3247547588d7323a60b8459d8521145d3ac6115919323a635cc58a8d7f1d620e7c79351d385d2474a8efc14d1865474e6b98d8d08f6474a8eac6bd1afd474e1728d730456173c385871916261af48e7cb170a42288a8e1c1e907764ba28dcc3c11581469e2a992a2a327173c6c44bdf8a9a2f7a76ac26b04423b526b9cd73045609ac11085cf0e161c6435e8ed5873209ba6b9cd7313cd3b36093819a8f231e4416a82e914691e4653682d1147d08ae2d08791050e0a7c14d8ecd0456022c1358ed52325468e2ec87c4a32716847668d738b3616646b94bff8a2e2ffa77ccef918c5422e02890839b72318a7efd1ed02b93ef6390871f0e320d7c7ddc3a303c13d561ea83989e7b46e47c78f87088a3e2279dc221073117762ee840e9d9f06140bf84a89d9b1e447668ece9df321048ed8cb09dd7056c1ae4ed98fba0ff428992149d9b3b3476bd2d301813b363c8829b053e0a1c76689e70f220a1c14f829b045609ac76ac2bf21853b3602080bf0132430a6d2c0c103821202699d1d301dd32c62ee8cb08c8b0c241d6422b84563b3c3c8422b845606e4766422b9d9a11ec115461582c63fea115c7911d9a08ac57682b5050e0a7c14d85b9218634cc04c90a5047a19140618041008e3cb47fd8da5009e1852322c0e70c420ba45898a9f0e5e07a407e8f2d1bf615142c180c3105e012442591751ace19126fdc7130e161bc2115cecd15da03643c88287053e0a6c2cf81f7016e02e411580b903ee036415a80e70b3e16742cd87130e3e430c6998673214a4d040bd823d075a045490c804d00ce016c8bd8f2d0bba00c46fd41b98e1649420cdc19b03720672115c7210e3e055c9a081e1265205dc11580289d9b1e447668ece9da73cec3218f3c9d9f0a6c14f829d1f3d3b366c6870b25720302765cc1d152e3b1e28b8c149d8b0ba417589e09d833a7412fc2e905d627a2042c17f0109091612f8245202d3af65ba82d314093ade4df82eb167d3ad617582e5136d279e4f382e905d60b544e34eb19d620b841c48a6c9d6328bc1c38b149cc7019411b425d84ba09147754d7f9afe0b841728be69ca339447314eafa5c61202755c52114013a9e04d80be9d3b28141738be69d2f487c1af49cf939e0bac16a82e5135d36366c6886d05d20bac4d94aed95da0ba416a82e515cd3a4e7268a971d17302428e8c1c9d0b29bc5f2851d17ad3a062908b3e9b4b1c4c3858b1516761f5439981f50fa220c42c185450aa24bbc5944b5b9b4a421483b844321152bb65ad8b1505a22bb273ac0690469399677582491df137e60328df89cc740b41458f549be303746f84e5f96520b8c4fa479d8bb639a43ce85ee9ca30a941468f409b671c4c3858db29c9b3934549851b15013936290851f1809273e72689bd059e273a726c2d305c62bb2721c99d05a628fa634cbe305a22dc25a6cb9305a22d324f3cc6913ce0b444e74e3f8a4226725adc2e1059e2d6a6c6cd8d10da26f271dc98d13ae38de290806e9c6728d4713c52116b1386e4c8852113c937ee6fd8076996b1c2c38c86c4950f2a1c65a4e198842142a70ac05d00b60d7a708c00f270d382695882369c0f1a1c35e47e98f421fa490a4df9869608da6fbc44d08bd37d638587190d7a0e626f8c0990589379e0ec81029b7349c403b4db38aca1baa6d8c1fd246d36a631d84808acf159c2404d898e161c6435e4d57849203b46b347918f2236246b585d320ea166c6d48d57088a420a6d4c4531ea536966d29073089241ba6d2c445089e42026c6c2e705c62c526c4c7912119361e06c82c49b0b0e1c5274d7f967e0ba458b47918b361e446c282a3051a35146bf90229b0b1e442cd906b1a8a0a248168d7f81320a0415f826b0082022c05f4d7b813202fa6bbc42304d535ce239863c9adf)) (q (ReplayFast.packedGroup 6 0x466a296c4990a5a148431b839905ca0ba480b8a228c6f06e424c452d85d20b9424c88730c6a18e407587190a4214b45118fd10a2a29a2296c70b0c6e146c28a8a271c6628a224cc6310e161264296870507c63a72382c52d093221cc318870b0e3214844ce82e714da48dc0e485810a2a393496d8a888a5b1264439870b0e320bac296825f246e07244cf85810a3a27dc96d89fc8a5b0bac17484990e1614841f18990893321cc2b8863101d61c2c1b08921113a126474e8a0517862a5c0a6806f25a62b8c1e1812701d22f241f281c724f2198c9454499913a18c471f872b113a248443985810ae218c431d86210e3207cc2908a5b14ee0f2434980cd0a2a39345448ecd0932101428484611842052c0e888010ffa15143c58705245e14b4547489d90e61604385871905d6227412f899f13fa14744fb8983893214240e483e4913b0bac17491930e5e0bac490836110e61c64290898f0a3614544ca8997093214240a581d1130626640f4889c9333160c2a2922f1332152c44e49838e261c6441687c118660bd4342866e9243248431888511d8224844288631130614848e7498385d20bac8c949218c6224844c1899d05c628ba4c1c6310a423ada490c6311d6e1484933489b91560dd44904873913621cc0758f0524c20fcc1fa808b0849253e29088aa90e718c4075887324c2260c318894e930726141758896929f253c29088bc929f0bac45dc52110e921ce43988ba9123260c44882e7129d260e17482eb110122ee4c182eb112921ce4398521117521ce175852110e523ae475895105ce224a475c2e905d6220a44dc63101d63ad478292611136261417288ea91c323844a882e111d1238617282e911c1226e318889a9d6b03ac3188eb71d6a47fc930889b8a42226a8ffc6311b1a1c2c107820d058a072c1cd92369d6b18c438c8eb523fe498444d851711120bac4b751ff841e08341089324913722f4172889a9d6f3adc8ff4eb58e32056c75a84f107ea4984106821106bd3ad631a86390e320fe47b49261041a0d7a72fceb51cbd4c0e36d856ca603049c03752f18b4a16ac31e4db38d0a193c6d9483d8aee33d4364883c893f127c66552ef83020a02252c56b09494ba61dc80e8a5b7126428452d9a63a101476652cb838e0f92964c5530b054b16344856e90df1c4c385856b0d0a1baa0ffc1ff10dd4afe045826ca56f08341088358a54718245cc528b8e261c2c93e528187f6109241ec81b107949f637692758bfe187a31bc38d1b6118ce31b8632a3a7005c01280c2a34f4dac6d94fd184423f4285ac3f907ea141280bc08b04dd3f460ad835f23fa3da610883f90cda16da428c38d259608844284f05841e08346c34ecd89321412755c0eb0c3d39462db8e33893247f2703c33905a62d625b1cb4505a6274a577c1f5077e469a573c4291c912b961bc806e956b142c8e98504946f02741404a1d99ea1be45d64a0984323f424e2c5cf0d79270e05a8ecc8457095411e8f0481d703ac23e822a914309841238253202d04b628f89e081d703ac23c822a81d704b4075822b0c620ce40ce870b0e32228416885211c0e2742450c70b0e32148470389e88673279416889cc833b262c1688990825b03ac11586310e161c6409682e705a6381c5ae412d81d608ac31882e705a638ca092c563261d03ae19c8a1d024a01bc1158479024a03ac4c6852113ad04961158339143a03ac09292d3133e030409689ac824b08ac23c812501d608ac3178713033a264c4cd8427113b4b4c4c344278e5607a405a83c30aa6160c414882b0fee1df457f8bad033606642138999025e05ac2a0855f1329067696980eb033a08aa3a1c38d07c506760608521135604b605a819c824b4b4c115833901d618c44c581250e8622742c089c1018204b244ec22b0c62270c4e0859d0b361c2c152828b016a268c3ad827f138a0c1c17b864f2169049631889cd0a4228744e840eb85a608ac19c863101d6049450e8a40824b0b4c115863101d628cc19c823b015a03be23c8a3c815b18bc3188a37113a2284310872b25a628240f980cd01660f0c2a98c210b0620ac417877d0eda02b409280ee81d703ac169822b0c622ad423c8b4a956b4b4c07582d3018202cc096c22b0c6204b4115819d8c3a0f0c093819c93673da4728419d8e261c2c79b86f10dda13940a1412d88f22aca075c2d3067208ac29092d3025a03ac50e806e81d707ac169862f0c620f0c09380eb015e26cc980855301de4b640cd40eb824e18bc318862100da03ac07689b316c6154c0cd877b0fee1184202851d084a0ffc5b4412d8c62287455a412580a20674092812d0e921d745a04a1d8e161c641c986c493671a1c7554339845618c419c89af943a26bc17082cf138d26be50e89af05a226ca50ec2e305ce0b4c57349b182b60d7a19cc22b0c6211e44d88631143a0b8c10982cf131627341be833925a6268a19cc1ef0e161c641e18127016a154c0ce877f0efa1eec41583390b0619c43959274943b18c4969870b0e3228744c489a11376491c2a983c3024e02d40ce877d1056160c3958e07137d2876385871905a6287454c8aeb248e02cc2a983c3024e06743be882b0b061cac7038aee936326c417182cf138126c64d882d315c949d635e89d0a4b702cc4d04e43a4b62cea4f1c08b04d508ae4f181b90456) (ReplayFast.packedGroup 6 0x4a849779278940b0fd41f9842483cf264c0f681e7142d280608e84ee93fb0fe400b83f3004e224609f84ea90d32244460411b9f52046c434845508a246524fdd16909ca3fca4fbc5650ddd27be137834b04d527a62b286f0825b1c8438f812d258608e24f2c73315dd277e699858293bb316490749d3882230d24e8c11d095126464e889d313d20e044c849d386f20dec4cf49d180de274c1c3898c8bbb015c2ee49c193a227024eccd6505e20b7c5a249d193b20b744e949cd895613ba4e5c9c916e6145c5b749c98a4214645b649c7822613a24d6c015004602f24c1c57715cd25ee44d836f114d22464a9836d125102160c0808490f30d6c132835e87b71cb41ed47d59d9621e43ea8a9290f3148428c8c108ef7224443c877b0faa25ea43cc89110f23b1c4c1489191221dec4bd851514d20b7451d477b8a4214643bd489190f2260c28b88909347177c20d499d8cc60c224ccc72b0e5a2f8a035c0d700d504b6032812c932707d40f481ef1419262e0e48de69307260c54b401d803a0064007822702ae01aa4c1ca6f05ba29024bdca9314d60b7451e48eba16a4d3a44aca6b03c62b22448cb6f05ba2f723bdc77b16d904b639087130e3e1c2c096488d8c0e10f243ccc1d17ca0b745b9477b98220b745ec449f812e02540f044278c120a0219cc0a103c104b693f823881df0a7c86140e9833e030a056c70b015a04b407480ef24a21e42170c51514f507fe28a88b08373285c0978a4c825b03bc09682d105c207fc24f81b9015907fe19c80ad0e1607fa19cc0ef025a0b441708339084e127e8fd8be6884f0ce407782e111223a2a19cc47b01590b3e1c08af4838b14844bd412d85c203a40778b75015a04b4167886f03890b3e385852103fe31a2096c0ef05c203a45ba851f16cd03be23e80ad81d204b40ce80ad05a60b544cf899d131a127c96989870c5e264c3898426815b03a40968a4113160bac51f80ef1316067417182eb147e02b4519419d833a0b4c1738a34825b03a407582cf13ce0c0c096833905ce1dec2908e068ef72d1447a88f7253a1dec0e08ab08ef702cc0c483c3024e03046d981431e6d0ce609680e9059e0c0c4f380eb138e1dec29083388ef70e1c0f6872d10f221ec94e89c1077a0f6c3e887830ef607044d1477b824e02d44e181930a8a153c2aa816b139648bc4e4412d81d20b3c18189e701d60b4c168852113ca2204441929d1b6604b2181c30313a20b9c5ae430385a60b444f442cf85c203a41678ebd060601bc3bd8b730e1603ac484890b253a1c4c28e8b690d0a193c376477b81d60b3c169889501d20b8475e8897253a0c0c96989ad078618bc4f78a030c421c6428e89f70aa6270c3bd89fd0fee4b62181c0e905c20b3c23c8ebc859f49640e2c1c508fa22420e2c8910c5e18ac18182d301d214844f6857701a6275c16982cf13764b4c4d583c3024e0f2c389870b07c60f941c681c713ba071444689df04e60bdc7e99319216107164ee814d0702078c1d792790502029417a921d0a86477c4ff87c302e60712448c2e101d2276c8f4430385c203a4075852116e2240c4828b4b0c5618bc31685b707022d842bb889116a2053447592d315662d2c09383c30e261c2c05792e916a60f940e39279075e0c0c1408099002204fc79b489181d21484385889111d7276c4e6489185c61d0c57542e181d20b8423d82e905aa03a44488e2716b9224607489db05c12236304827e85c30bac16a863f13ce2f6c29089fb0a3e4c9c2b289c881d318c417080e9111a22445368a9305ce11ec4ce4891911a03a417082e905d629ac23d8990911b224423d8891111a0b840758631183a3c14318897d140a18c472648918c6222340748e9d05c22804318889111d603ac4cc863113060b9c28f89f4930718c44c14a0197c60b9c50049838a3e2f52446c88d08f6223478282e901d20b8431880eb129a260c502d36b2515260e17480e905c2260a446c2eb05d203a4170863101d623ac44889e5111a266693a91a6931f03ac93a498397ca25ee28f8bd2911b03a417482eb025a097a074c1b901d20b84318888d24b22a4a446c0e905c20bac24fd259133503a631882e101d2127c92c8c1c90e7016c0ae449f83720bac07482e124b2280a074d2d30e16494424f82e10c6203a45d9820119ae147c5d140e9893e0b84439885124b20e04318863b01d61c4c385897d15c225ec5fb8a011782498409383c30aee05340748bc707ca071c93c866324f921ce24f82e10c62390c1008cd70a3e397a437c565264d127e3859251093d18de28c8b2e893f0bac1708637093e4964446463785c24964175870b0e32147c9d5898313e5127e31880eb24c24b4c00b80eb05d621f4013802510ee02ec09f812724ea02d47694499a5a62262170c63101d621cc24c849f152e18dc53682e1145e18c431a86390e3249d44c78a5b06de293c395858115de39344378a18931f3f443eac5151511127e24c88730c6218d431c80eb0e3218dc2908be71afe263c758806f0e660ef43ea87d1106207bc2c185170aa6152460a8ae3093e306a4c7cfd11d8d248649082a3051242e2490d0b7051a455244ec28d204514b68d2916c8933126438582e90a5a22749288a6e913b0ba431b852d0e3203ac31c8635093218c46bf889d0732405c6bf489d9fa2145c5ee47058aa6))) (q (q (ReplayFast.packedGroup 6 0x4b4c508925914fe154c97683c3148d0b8623c89db132a4b4c50881e5015e29fc94e882f0eda4b2451c86310aa620ac3be91c314be1fcc395874505c24b04309847108ae1164538919307f6033421489df14fa01b40cb922309fe1092964c2d3019603c294ec72b259142563a283e286730c8482042ef84fa027419c42bb85de0864065862705764c8c079423f847e0904785425784ae42527efc38f0d3e1b1217cc10b05f13926301843e9c533f7c0f042cd841e0b32636cc3518da39226dfc73d07221b126ccd29d0ca518463088dbf1c5235c41448d98a703118c21e537fa3da375602181449a9337546a4537981da3b4a9bbc5790afe03f4240537389ee4e4a71ec0991ac51ed62e587b51979375671e829b1ba93e6e3748f9aa6cf1d14329535b82fa07ec2ae81b0a4db4cdc0bd926d0362011c5cd5357839248da9a7c68b0d0616da9a4c3d30c721c9293ec04124f94d163a086c48da71b4c96d8540a64b1d2c203531f83fa0f8298ec1271741197e32f866118194c6e75c84bd1cd94b6e1fb85cf25b54c5685c86610cba076c284530f8996340a985c04b08054b8626192e09cf7004473d4437892e39d49a285070e221a940e891d10b6e10dc2a153098d9e150a0cbc185032d1b4e36986d70b6d4bf64038408a52317249484e71802239c2977d1e918a947fe8f491ff191d4ba630086030a7548be917928aa5cb132c61452e1899633f296dc6030b6d4b662bb8573012617f421952c38aee15cc2ba8571181610445f952bd8b46187a855c73d21554aae5b48d06991f15d42b88c8ea5530cd4427528f89b24a3a948c4bb25214a7e96b83fca5230ff496b928b8ae615d432b848ca4fb026c0145267813200a2928d2d7091948c62ba857102c612d429291cf245f200c4075213900e473a8ffc8130fcd47ee0b18524a3d315dc2ba9372a3bf204c29251cf8ae615d4084848ea38f014420442f98cb60be28e2c73b07c547063a588410c32318a8d7c6810d0e18ca8d4c3d10d3e1c921a0c6910e320d0410b82ca98eb029463a4015802a008c05f51a7a35e08e24d2c0b3016a26928cec6a50a15466631891f52217442c16351958cd60c1a8b6d1ef22da10f2332c6690cca1c928c9cc7d23de45b606e82c8a217037414150b98cbe197439246d9a4621b6430783aea15f1a6c34c85b68c9318943244e978d523a5a855c69d0d792a5e1788a96a1471d046d8509f8d9e1b2c388856f0d121a1c55a84150189426e39a86ea9ba336fc6e88dbb09823f424b8c6810add25ae0d780a7026d01f634e850a80f701f4000807a849b25ac4b88259049a403a841c625027127662f18724938327644e05007a6da00a4070805d05953ea611e8251213d0b3610682cc9d8b49ac1664a8b89e62a2c27549e193c20b9c76249e19f5227827e8cfd1077a0ecc5c14fd1a3822e2a7d4c2e913e93b167628bd49eb3134487d911909a63f824b5d0e312d640ca789d0fb222212f47f04f038ad61bca77fc7130e0e194a74bc15b186a47f46368e969dd71c1c38886bc9dcb1c4436f856e9dbf014c0c841398e624c541ec41338272000c0994ed380a2190c2dd826121053b360e591f49d970e0c1b58a589bcf43f47bd8447221532be0178cae936726cc6f34ec78c9e306a5e4c5cd17912da60d58b6893331ca44cc4ec186ea477a73ac6a11d99344e0198d12909f00c442748399b0220e2092c6cf024939263548eea98db179c73a450d82aa1432603c2ef2611296e2bb8e4892e3426c11f903c92d7090c84a48bf8d661adc88e48b794b6301a0ffc1ff12e222fa0ffc1ff116e14644b541ff8a4207fa170cc6d05c1379e8e28de7238e0a447be4b6d96da131c2648fe69d6f2cf4597851914593ad68cc92a9099212c48044bff97fe3012758c05d17853a760e8853e9d1735947a34e858b9200f426992bd0cfd39967bd82431eb113462688fe7099a3f6a268c4d1099e440272fc0d9020539362f0823297ff2ffc5408a898a1e2a225ffc51d17fd390e5a88a7b94f62f925a8c72f25c21922115c22b16a12cce5998a310a2a28a2599c5211665359e6b38a969c7f145c5984e278a262cba6f3d1c50526471a6d9cf1504b640fa6bfd2fd1acf4b945474d65a0be111c8314d33830631f2634cf5304823d7260dc5d124e9305676f82431dc922867a9824f1e7d08ae450822b1cc9095e12b8efe9803042425e929097ef00bc0b191f8979317142df908c978f17042e385cd23392f0e2f082349783176c5bac2430f892dc61278d6696df157c4e64b6da202132c7ed4b69808e13649664b5196d23c4c5a88eee96d32da4955900e96d3096c120909a96a73c4c12c8eee867b004c19e4b5184b6090c77f4aef95de3cac77a82431e052bbe5779069049e4052577c24104b6428a573c2bf084d2ace01892130429274601e84d32479247e33689d086df24ec49a891f06de21724bdcd6f0a85225644a897a932742ac1499036912b46a4857828f207d079e0f3889492f742a487982932069071674281c512f522564c988948573186415c489b802a008c0614869913621a2558d00709764002349c92712b2235c49a89750d26153c41e4a978e620f7a53dcbd90a3229aa4bdca7b14d5226e4bd838711352a3e398864894f7146c5334a7782c63fc252dcc010a2e2a0a51fcc6d253e0b861708a7e942f) (ReplayFast.packedGroup 6 0x23ea933c5210a2e499c4b3869d12bd499e28b90b512bd1bd607286f4a3bf46d495c51c1804a005c05f48fb92aa1bd447d41499bda487c08c8148a2c316642d28d98a2b70f5c7a251499ff641ac19a918aa0ab3f0c1988fee9f8741547e6831b1f85415618c833320a9451e37386e10e4945162e78fbaa28707f41f35141a0d2092480a4f5d88c631f278cc66509513c1e39f86c4806f00dc7a6803920dd00de01b803f1f49091678382451e313c767ae823d1e393d767ae82551e7d2c061bc8367160144f62ff86010e493c6e78d83e4934712844d14fbba4c216dc30282c886a30d447dd51338a3644ca097d219143204bc527513b8dba1b8427951398faa0b9459951378bfe181497a5135945a2cf428f8b26a267289c2908b2aa25f4be4446912ea26304748fe512fa3de0b1a893c51d1821435619490cf899226c283ac7350d892f2633084a8978f2f1c5e490770b7641d2865c6810d0e16da7efc7411fbd42ce8598ff7098e3ff2859c4c9099645da82cd2f923dd3ade5548aad0a42281a599cb331d6d413e39d8aae9f53456c25991609e4312c47dc4f1f8bc61a7420d405f841e017c1fa804124cd37560898dd4986f181461b4f1d84923d4a728c3f5082a394278dc1cb059512861fa841502aa142425085b69e333c1c809824920b13c1e12a8fa89d43309c0614a6785c2299a61bce5904fe027416549b18b9a30da431c7351dd61bb23bbc1e90a96160a2fbc6190aa62d422cbc6050ce504ce96381328b2b165414d8d448b2b218c81f82a71ef9122e35489b087e3435418e8fe6854b01441f8874b0e92122c9c940a9896a02a201ac03508a60a94865449389ae4e52233d2710be10b5e8ef87e6811f027c233843a806b113401a82ab209500d6047803505563f0a047c423011e1014226845523ba012c16b91491e3e451c2e181312282137408984030b3a44ba16bd1dd25aa138c2dc859d05ae124c82882a7224d124e211808f227204c482a8f2304b647049b9413189ee176435784b30cae1ddc004840d275a1f9a047c41d0556412201ac035011e107489a408f88aa124c01a808f090612b4211841d27523c62047c59709aa4e8201ac493095a00d404784d50b2a17dc750842302623c72750c1090eef195c2e184f70d5e12444018ea08bef450c05484231e411656249808f09aa138425691450152108c791408f88aa023c226913b014a1652047c493089a1154827808f09aa44ec3078595853242ca047c08f0b2a165e20e91308b2b023c2cb8035228604c69bc90ce811f165c2498455011e04c2054c16302120fc401a80a88263058c08483f1095a00d420e8f070153014427b85f70b2a163420687eb0eee1d940068131015201d2783d13309c244da047c5970212413c24984ad006a113432b82ab083a023a2fbc163021200d402884f709224e8c405408fa0964124307901f0412023c1f8805109ee003440584908b2f124c22a904f227a135427085f7095a11342118f1d1e363c8c1f881090c1e170c32b841d1e0e3c641048f2109ee17642cb513d88463c7a827d13d0926413c26a8455089a4e6c14e90cea09f1154155904ea27b124c256844d08aa042489e913b087e10f4211852908b6118c78f913300a213dc97e513d8212124c256844d09c24e04211841d1e463c6c7908f190cae10f42ec84f708b644f42485381892612b4155844d273e412c9c09048a73f042422680510556412c21f843d09ee14a422d92fda5fa123a9cdd39b209944f69cf88048927113422a849300260084201859b227a0aac9cdd04f190a412a89ed39b083a4eac25a9138892744f4249939b083a4eae9d482ab20a14ea601a816305564124826805109ee4e4c08487eb27471ddc3b281310b8f02c403a4493a746124c9cd844d24ee44ac27a85c6a747124c9cd84552746450493b84f527514e8e9d484f727431074899512f8b7649dc27a912f22564e8c827512f8b7644bc825513d89264e6c2268455096a44e493b84f5275244ac2e3d04b0b8e107489e912fa74244ba9d4d04f0b8e10748a393a3a2664e8612d91c1272544e6155904c81eb03d43cc4493a736113422a85ab0b3a100c0088493099612d420e9139087e4e848a38533228544e689c8661227d4e862d5843d087e116c9d086610a6645229d0c5bb209a44c412d91c1188d201e22d8c468927167420180110b5619549cd844d08aa201c20e9147227a44d4642843d087e01448a1845b0a52042427b92fd0925201e9cd859d080600442d58655089a1154155904f209610fc20e85292092201c642904c900f0424249880726e54e6e211939aa73f1f8c203539b85563bc29cac661225714cc2544fe9863e0cc419a8fe89fdf3fbc18e832f22553fbe7fe83171fdd4e4611082ca8f0f05343c38ec0a71f07940588070a7130db416e8d66a70f06c46c081aca5f714cc66851d78afa475a67ac5cf0c3d0f7605a83dc837710a4364817519ea14c440f81bb0ffa117a956c3bf00dd4a762798c8509dd478e0ad86a9240a0d7c110839ea32713845a7c5d308052a3e281841a8743429c86383a121ad29f630c8a8e94bf07dc0d849df819a4bea3f9c549085214c62c18b4f0a611fb622291e285c3276c4ca82e1144e291c10982e325a64ab450842e185c22a0c3a0839307c5116606687ec85c3276c4ca82e11502)) (q (ReplayFast.packedGroup 6 0x152450e40f381e611cc161894908be07449d0855f128609c44a683f507f2143c14b42c384e224fc4a6807311ee00942d6854908522eb450e87f90fee24b440d8829055e23441408666855f216c37b877684e311ec079c0f3129a09c40128017038202f2079c0f32742252413880a700e60abc4a888f71106152443840f384e2029c1578951110601cc47b854501e621c44a64271910609c44a682c3093215a41a0449980e60abc48383f307ee0bb2161c271129a05344a48073055e241c1fb83f905863dd42958f76858709c44a680f300e60abc4838f7881e705344a48073055e241c47b8883019615142b4856511a2250c0f2817301e21da43be80f284e30abc4a8888300e623dc161854510e2220c1fc82711292332c1a0427191061264294807311ee0abc4a888830a8a4abc41487ab24ae09c42c0856d0eb2199c49644998ad60d0605888d085870abc4a883f307f24e8496389490c260b0c2a3894f128613a43448952855f0abc1a0445f87ee0fe498442af88f2253444181f300e623dc1fb83f9264602cc96482af0ece09cc3fb892d175a4e7a1a0c471127d0b0e03988f70c4e18fc4418907093102ee00b8027027e4a5a039c07313b602ec039859f0b5a2fc205dc07308f602ea0a6c55b274102ee05d88d1273624fc03980d9004a005c1fb83f9129a07a40618553016a11f44a886250c323edc5a8842911c2252422f808b12f503ce5c388aa817701cc23e92d3273624fc2cf85ad12a2187c30c83f7024a2524214910d22fe0fdc14d908480e74e6c07982c3017601cc43f814d0ad212020cccfe91fdd053619d801f0b4e053411b8877118905360a6839311b62264290851f11ae1594469414d833221fc46c88cb0a8a1d1c46b92af105a1f043a388d7029a4d4c46d8521113105363a388d7039622640a683670a420d049a288da90ff0cec23c887f25a6235c46288990a42236c1c9909490ff007c2d3823b046e21de946822a80e702ec0798073058520ae1a68236893307cc5a84073893206644158877251a2214039838f10fd01ce00b802724d2232c09f88c500e60df47748ef3065e3c92442d2d311b520ae1fa83f910fe13c4969882a90ff4b4c466487790a2233449481f926a520ae28c88d48b6b148428b895d2702255a1f3c577115906ee38c82c68177062407982c30332009400b81bb01760f9c0578877251a16d44be88b911ce0bac0398ee08b6b06640c481bb004a005c05d91c510ee4a349cd83e710ee02bc0f28545003e169c43f838f0fea160c415882f0efa1db442591c3110a05c42da8b43078608ac46e488583ca237c49c892f180e4cb243fc73b0b62009c00f80250b4e0c2411b817102464ca243bc3e70b62009c2cf80250b5a214418481710506187c4d9475b9142096c63445b5815e4bb477188bd00e623a21f3d0950e7616c401380250b5a16d4428830902e20f9a2dac73b07ca18c41e981cb039e117c8fa8725069a16d20ddc18903324e6c012801708f202f42cf85ad0c3e15942ad83f307ee0fe405781bb12ee256c4b284291f4906ee05785650ab618641f98fab07ee3edc1fc8f2112c210a44aa41998332496444741998332224c3a280250b5a06ec1f3c28302464b720ddc1991126007c2d38623212a072c8fa81bb168605c20ddd0950726251444b4199833221fc3978545037621dc0f4858310561df405a91c2833306ec43b83f907ee065c44581730e5e15140f4858310561df443e8545078602d40cc41bb837622ec44b41bb87ce07e42d6874126a616d40dd875b233106ee2a283e70b62009c184939b110a0fdc44986250e5e4cdc092887f0376222a1f3c1f9130a0f9c44b498587ea0fe427885151111251623c88bb111d0b0e07992d305851fd63fa89810e5e26123fac7290e5625f2161c0f3004a005c05e82c28fe31c1c1f247278a2e226237cd0d122320c7c81d445f804a16b438986d105060b22161d2c70df2167c2d693a10c3e1cec00f85a708be0b0c0b890950c462d0c76642c3804e007c01285ad0b4e46641418187046e4b740e581df03b248dc1a682c288bf00942d686d10506117c31146f987e60fdc08d88510b62009c2cf80250b5a187c18481710506466496e81cb19b20994502445f83964b720b8c73b259649e2079c1710c6203ca22bd30d0df2216a0b8c171129a11e4079417187f20fdc22b8949032e24b42bd8fb50a8a220c07983d30e6e332c367855f11a21c944a180b102e2117c4a9872b233604a4455445f8d3a143c4a244579f6a151444181f3273624fc06684290e4e184c22f80b308ad117e3f887f50fee20bc6fe845e8e4f4e6c49f84291f6a151444181f301e60fdc8e087270b0620bc3b680b31f6e3a547cb47278e4e4b027dac883004a005c05f939b127e0fdc9d089490a9210a40598fb4a7430fdc1fc8c869d2b0ab41518ac281e7254444182eb01e50a5e283894481e74e849cd893f12a2220c06681c1140a234403681e51d2a03cc14b8948a7434e6c2404fa59f6612c47d24e9587ee0fe409286cf11a214ec2a2855b129a02c474a539b8c764e6a9cfc19712914e6e1fa83f701ca11b29cac1d1039206c29c0c69d21694de61fa83f70c5e11b2991c88305a623da97ec3f507ee1884312846d12a94b1e1f983f7023549c616e8ba4855f2b0c99182ae91f70fd41fb80cb019a) (q (ReplayFast.packedGroup 6 0x42c9c58a5b1016033c068800c87cf082c1f483f307ee22e446088b5115a0f9c39581e902e610a43bb8037105220643aa852f019e0344085874f271511769c0847901a60b7e25688cb1172065628d88c081a7034c44c856b115d034e069852111ae15ac4b140d3a702259c2b588da8193034c4b680c903822352064c0d312da11ec444847908de25bc4ab80c903ca02c40ca40c985e20b7c0644195819a03c43b3814d0fee25a4214930c81a7034c4af85b10b3e16b42d383ca828f111c8c040d381a625cc2d8859f0b5a169c2b2814681a7126446a85450d5a117407985650abe25b44b480d303291176356849911aa0f542a285650abe25b44b480d30a8d0abe3a083e4803f0abc00f845d11aa12662d8859f0b5a169c2b581c10931117600f845d0a6215ac3c245318e4e235a27cc62716a111762b2834303822262065c3f507ee0fe406543438a26070446940cba34213dc8cf401f8686007c06585190a2215944574343803e032c28a82db8a3222e2065c01f055e16c42cf85ad0b4e032c0a3c96d0a4222c2065c5b10b3e16b42d3856512be147c45840c980e623fa00fc2af0192032c4b9801f0aca257a00fc1890b62009c00f859f0b5a169c00b84ad028e0f0403980f311fe1d1c1c9838f1162050447182371226249418488ba828f12b401383f3002e0b6c29881471fed032e06480cb08ba0d0c1e080f2868706242d88027002e1d1c1a1814709f20c241c788c10a26259a27cc893065e22821a1c34300dd11762b280c8868706242d88027002e0e3c09f8309112606341a140cb88ba032c27c4531804e005c1fc84ad0f55032615780c90f0a14c23d5c2db0962051c7fc47858f0a258c3c3d267115d1e162878513117114c62d8859f0b5a169c24cc95f12da0f2e28e88b085b70fcc1fc84b5099245c2064c2af01920b6c2af896885b70b6c27c8343804a16b41fc834309ee3d3c1e0828f00e60a047b34343804a16b41fa8f4b051e0f0424c8f6485b70b6c1a182a7079513ee8c884f723190f2e1fa83f707f241ec27b907e868706341fa834309ee0f2c27282a71f910f2e1f983f909de06243ac434387e60fe422382a720e10b6e22e80cb888e0fcc1fa83f922e213dc8b740c9855e15cc0b98343019225b44ac939b120a0f2c45c814f03c611cc44780cb08e21d544be876701620b7c07840c986860abc2a28531019206564ab83c1273623fc0ca888908ee49c44b74195a73623fc16d8ba481930abc1a185310a2e03240ca84fb09f222b49cd8473016221ea27dc3bf0f5506562a282b5032a13ec1df89110f0a036c43e478587aa0fd41fb937908da1c649b1836110ba11cc48344fb8e6607a40b985450f0a0484344929689f30fd41fc8f9509ee3e620cac0cb078a07a40b985730a8a0fcc1fc868909de048427c87890efa02c40ca44f989f213ec44240c98e6607a42a2895d08e64e6c44b890b01620322298c54500e6151c28b88a3115a11cc43a84710a6222f22a3c07311fe255c239888908e225bc298c0b110e10d0e0c482af0a8a009c1f9801707f2034c1a1898088bb0fd41fb83f922f213dc8be40d382e607a42a385b10b3e16b42d388b10852034c45180730e66160c29888290dfe1fdc40c845d09ee14ba069c42907962eb431480d30ff2296c40d84f90a5d151e0c4802707e6005c1fc851712e60d0e3448546855f15141fa83f707f213c485a850727021a4438487110e32052c0e881c903b2150c236837307b60cfc3e1834312f225743de88db0f0e260421482ae8f7b4e0446087bd0f0e26023dec51d0ad6499a1a1c3f507f213c485a8507039207641fb871908da074438885430b62009c3c387c90a42146c45a88ad115e0d0c44c81ad09ca0c243de88a4868715140c483428f931e1c85a83f507f213c428381c903b20fdc38c846d03a21c442a18545117225d44ac851f12c60d0c2d8802707ee06b42728309122a1ef6214913f224a0cc482547878aca23121edc3f507f24e0427888a71252147c29089230aca249a1b9c36110d10abe41887c9055d0d0e1a183f507f2141c0ec83f7216a1c6423681d10e22150c278852111ae249c4ba895903c605cc1e48ec106ea15cc3c387bd01a61f2c482807307820f6a1a1c3f507f2141c0ec83f7216a1c6423681d10e22150c0a58691270213c427a88b5114e23044568899117207a40b9872b0852160c3f9882d10521bfc3e087f718660d0c5d6845d06e61fa2462c3f507f2141c0ec83f7216a1c6423681d10e22150c0a5938109e2231446588b5114e230445683c90a3622e423c81c108f622f444c88750c4a05cc21481e5019a296a465c3f507f2141c0ec83f7216a1c6423681d10e22150c9c08027002e147c28e897912ba26040e0847b0282236c44b8129016210a479c48c587ea0fe428381d107ee42d4388854303b24e04278892312ce22bc4b083c924ce15cc4b181c108f6234c44381e302e623ec3c348bb824e2822455d13f1f06111c89648a187ea0fe482684f72091224e1fa83f91fda13dc7f5488b8d3e3c1a442c3f507f202bc7d748838a32259a43fc1d70e4921de2728144892b15d42b9849490d348dc43447ab92224e6c4774759804e005c09f4547827e13ba24cc0730501117e3a083e286831a7c6df42c3a4120ff214bc59f0b5a187a126c7110dd90916122824c84e3) (ReplayFast.packedGroup 6 0x24ac1db890e80e31cbc03843f58d3a4b120dfc739037d0b36108820f25420b3444d83da87e7430c14f889482eb12b44d840ef81de08341078d8702e90b3616683b70786233a166c90d077623220bac0ef059a05d4240820d041e48821f4c75b182a3b72166c0e50c760b320bac0ef1e0a0834107922126da05d44d689b30b4216bc30f43578852115a0bac70b25e503be1ab820f07b605d444a83e9050e03ba1f4c20f113a41aa1edc20f07b60f741f3cf470516408a1eec287053a3d8a1edc20f267505d62d085af02ea187a1abc35711ea0ef4476417586ae23d410880230b5e0f6c4638015142e11fc23b88f3120623e421e873303ea049448081750d921fca1edc18911350f2e36786ee86b3154c5d2435786ae23c41ed83cb11e6084410788ed05ee4114858828721910d5e44f8211041a122c47e8357071e14644844357842208341ac83570e124d5a1edc3cb11e623b41dc92d3118d0ea61d481c70fe20eaa1e5c211041e4a821e4c0d10d860ec634f839486e741646c3436f8c7622321a1c6891dd50cfe1d683a90c1a2e6216fc64f0ca242e216dc5db0b82090c2f842978b9a16fc81e4195807a0652148c69b0bd1095e01e8109032b377c1fe411ba3ba046a0a5d12121e903ce7ba90f708a64432038c1f300e1034e2a8885c81a31cf435e40cf847e095a065c7130ddd03268dd8f8a8177445c3f6910880e71c44377403782e6153c1e083dc804f0f0c4e1401f9ec2007a012c37d071201ba00fd0a720660a447b6401781b24e42006c02707e6005c1fc800d003e00dc3c384eb024204fc1fc800d07e6007c01b8787004a13aa01bc01f006e4e0405d4025806e4e041fa83f909e200342d8802707e6005c0a2830909d24cdc338802506c249a492f4025803e0fd41fc80370a0e072400690b50e12161c38c83f703b211b401287110a76052c348938109e20324460892912f201bc49d81ef02ea0bdc19f87c30f7e33dc3dc890b14260ec403940c9803e0fd41fc80370a0e072400690b50e12161c38c83f703b211b401285770e2214ec0a5869109e2148439588a7116a229445483c90d920bdc61987bf0f821ee441d8a130c520ec4067401f87ea0fe401b85070392003485a87090b0e052c9c084f1004e0fcc00b88b91302249c28f8375003e13a42758671024246fc09f8915266e24d417b8c330f7e1ee450983b125a603ca01bc037019225b40e0800d004e0fcc00b83f9112200dc06488d50b5a169c2cf85b11162003401383f3002e0fe44af814102523b9c80084af1ffd03260068027002e032406589fd0f0a0504993873f08f611e423780f30b0e25fc1e281c7039614f40688513029e234c4b28961110e255497e88fb02e6260a068c8b5115e034c45640cb819200341f983f901a2230428880cb115d034600683f307f20344065c75909d5032606481c1019503462898882819300341f983f902de1e1434484e8806f00341f983f9006e13a406886890191034600683f907e600dc27485b10b3e16b42d388b10a421a244b940c98a2a0342012c9590b6a22b2006c297019206543c2800d004a0fcc00b83f5084a03f42b580bc81a70fdc1fc84850852034c2649004852f0b6c0e083f507f2141c27890b5001a1c6438881d10b62009c01285ad002e02fc14b92f50c8a0a0a14bd0b50e12003416d83f507f2141c0e484f127021c4438c81d907ee07442a183e501e6009400b80bf08fa0a5c1b9846d0a8a16b4140933f05be0e6449042df90ba0dbc4828975143a256216dd1d3001906560068025002e070423d80bc829b3ea426384b122cd034628b88c0817714740ca40378b0216c42cf85ad0b4e1e141e5895e801b003401b80bb0f09032e16d89808177032c2b580ba8197003437480ca819f01cc4514037806e0032065c3f307ea0fe406580d101a611340a68fa681970fd41fc80cf0196111c7dc84f71f61053627b8fa281a70fcc1fa83f707f213ea068c453088a0342067c3f307ea0fe48cb84f7231d00de23c847b08de00dc2b280ce81a30fd41fb83f91f5a13dc7d940cf829e144c1fb89650686221c4aa81e50162033431280cf029a2582067c1730852329452d403788f611bc1fb83f910ea22b42b288af0382053444c88b5016212142148fb2803f499c4b1400d87ea032485a871907ee0fe428381d908da0744388854307b60f240a5938109e2007c2a283e907e6033c06887f505be034c1f381e308ba26044bc895d0eee10a441480371032003222ec18907ee0fe42a182f50a4225644be8625075a1a4a16fd38105bd034606480d10382159444c845d11a5034606490b507ea0fe428380cf0e320fdc0ec846d03a21c442a183db0792052c00f82f501a2078c22e856512c225544b2817308524bf452d847b019a221a22ec4ad119503461fa90b50e320fdc1fc850703b211b40e887110a860f6c1e486912702151446088b5115a22f43948625107a0eb445440cf88f2007c064845d03120fd485a871907ee0fe428381d908da0744388854307b60f240a593810a8a0fa41f9856d095a0f9c0f180cf130225e44ae8429006e003440f88190ffa20a457f858312161ccc03940cf82960fcc1fb852112ea2564214803702e615cc0f183c907d2003440e881f10461f043fe878b26962bfc0668217120a4a94447400d82e6082c42d852f0dfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9427b88491d7e09d63578a50820f04c40c7815f005e04840c8805107de151438685790afa1c6c2bd81630d7a206c3ea84fd09da1abc2f58a4b0f16382c3ae820b020e1d2c3a4842d188d06be098818f088611240af85450e2a1c3413a8e6f26ee107474881af0dd50e5e3b1878a835f31cc2be857b23ba389417d8ebb1d1a058c27b8a84826315ec2bf8ce7026210e20c7c19102be15e42bf818f10ea395c75284510b7e32a4240937701ce316c6e58261072e369c3029339056a187c5b885cf03ba3aa402884cd1875063e0d7818f0c0a369c6e58397850e34f20c7c19102be09d47529377083a316c73c8dcb0c8609840c741af8322057c0d781cf1d4a190c6e541af835e108c62d41af8322057c69e825b035e073e2e8861e835f063c20e8e78831f064475285bb031d057e38f870d02be194a0c7c051032204d42f78841108e1d2c3b193730f1621fc74c415f891215fc2bd8397087215140e781d71b96057c72b847d0846316c2d78ca9086203b4090818f02c606bc4c345af8afe15ec21c80491af634f41438da682bf12241cb815e899f013c02881dc82bf06442df857f0af610e46e581350c7e34f412a803f0bde211c3ee83fd050e133c266821b02bd12266d6847d0886112c31f85af0912108c43e8c9c891306444408489192a34741308c308913064409a87230e3e1c54386871b1106370c61f8d1d0092107410285c1006235ec2f48dc90bde36443f68489108221240498de3054a1e6c954887f1b9d220e0c8871f03be1c6c44181dd042e17a4165841d267231446988d9d0b820adc3ce48838b4a1c8c38f87150e1a1c6c20285e90fda220c6288c31009235ec1438c389107064409a88770bde211c3b188410e96220c6d78d30910701246bd805103224dcc3c582fb19da350c1438daa9103064409a87230e3e1c54386871b191a33c4612841d04c217a465187ed00a232fc2de85ef1082211c3a5876326e61e2c656887f9c460bea2d7c191026a005422583970c7e16bc6468cf10ba2108c20e8547184a328c32a8261190212261f782050b8217bc24488408b5f110c2d7842310fb01046e18d311af60a1c6ce45af832200542d781dd042e0e5c2bc857d045609ac43e85cf0a8e0b34599487d8af215f438d80d1166516be00a83970a8a1c543868405084a174491a85470d0a1bba1cbc3970b4616ac2d785b090f7003c64f485380a2214a43bc5bd0b8235621cbc70d072d21d622784491cad0e5e2cd85af0b561d3a13ac2751976112c752427588aa112465441318b4615ec2bf8e1f248610ec43b80191c26493413a839708aa328c65f8cad0b8604c40c843978a8a32ec218812109d909d643b8545039e075c27381af072e342475d8cbb1d2213dc0c78274872f15140eb81cf035e15e42be8455194631ec656842309ee309443a839690ef21dc7378455193921de2278451197521d62a9827490e312a433086cb0ddd21a62a4925290b7004492444bf897a12fc8ba8d812315215689a913316561474518485389ee058c0848525101e1d2c4018a5c907b137470b47bf8f7e0554283483b8fb61f6441f874d23c120b622a90fe90473d0c7b5831f1efd207e7f38fd5063e3f0240ec1d5039a25aa40dca3f142a22da405c06715211ff639793048ff30ba46bf460f814a183c14047f582f6297a3f9d39d087e182c37847f1945215a4597856b0a3a2c8a27dc62505d213ea3f6c2171dbe49fa3e5d06d064241123e4c0e300511f0e9a181028f7f141461a86a1061111de04d8049017e174430184770c3d1e3e3c7840a81d3025c07445f783d217da35fc7190e161afa26cc4d924f51ef62ac8587039205a23dcc04b022613740a247ab8cc2136c93b45f580664e4c02887eb0e961d9442080790a3e4e322f9c5f50b1217ca3c5c02f18f1177e2ef89d8801b00347dd4787801a45123c2c00d21951dde00691608eb7003497f4759801a4d3a369c00d0da51d56006927c886f003421b474f801a3662393c00d200d0b6600682d88dff00345bf46c9801a427a349c00d215d1a4600691ae810b00340424669801a214a00ec00d003918ce00686328c8b00349b54629801a4d822f1c00d245116de00692608b6b003448c45b3801a2eda2d8c00d256516b600691f68b53003492745a7801a485a062c00d0189055e00681568b3f00348e84029801a00a22a3c00d0b6d150e5ed8ebc8a7b084c298ccff00dd14be334853509550ce619c903083ff16cc2d085af0b5207fa24cc1d510fd11760218876847f08f411f43f78afa4c521f9c5e3151d0f6e0f88a96859b1a644b840e1801a0ad407780e0825b1784096424b819e403c819824b1ddd0056077820f07ee005413990a901de00541ed82cd004616bc16982d125a6220422e894b08ee10f449e812504e2251a1edc3f7041e03bc00a8273204616842d7861f07e5005624c83f7002a0f6a24cc211041e4a8424c847b126512660778211041e4a8424c893713b624ac16e862707ee07d427dc6191afd1266108820f25420fdc16680ef004616bc23f847710aa24cc21e892b024a0b444988549174911d62a48b5088bb1cdc16680ef004616bc23a843d127a04944a38a1d0a9a48944a044579ebe0a3c7a143f7859a4b4c1fb43f98166186493143f787ee084410792a107f20ef448643f987660fde108820f2542) (ReplayFast.packedGroup 6 0x4d41fd81071a92057c258810883af0e5c12081d70af204d42be83fb0e1a1c6c0c881df1066082c70f8bfd04921af42778c1302421abc2188cbe8493064409a81071a923b7c272921505f61d2c3eb8d0a83bf064409a81071a9215e42be81df1d0e3b7c74c92150e961f5c2588d0b17fa139417d41df83221c342bc857d0e361af475486af1825075e1cb82410af215f40eb8a150322077c1248b331ad234f2124c13500aa08ec4d88d3c83bf15f42bc81d703fe014c386857b0afe339c21c859b0b56077c045874f0901077e2bf857b026a15f42bc81d70872168c21d80191066339c22081910e3e077c59982c9046a107c1248ddd08a632320ebc70d0e361b141cb824100aa15f40eb8b8d07260e3c57c8b7b075a015438f81df0afa0b2c5a48219083d0eb6386871b042e3b7c35e41d780aa15f452481ef0af62e9c02981070e3e1c540ef81d707aa1ccc2c188290fee206457f931316922e1416583ad04ca352a1cbc0550afa15fc5cb420b826a0fec0838d4902be12c42938e870415090602a857d0af610a45d34135826a108c0294135826a1c3438d86bd026a39cc02a9399032104d62be857910ea34c40838d49048232746b08ceb00aa064476f8135085909060838d4910ea0e5c2728ceb0482119a216ccff035d0e5e21885790afa206c120c875032204d476f80550d5a06bc6984215885a2742084ce871cfd014e029821518ee04242338c3100aa1ab40c88edf0c8604d43e281af007e30ac2488c50842b042461885790afa1c6c33883971856132c01d881b147e03445ff82150cb2195c12042159862172c02a867b10be1e6c10a82e5187d0e5e3388109020e35247298c610cae12cc1cb845d092330c40838d49107238bc61282ab18e511766188c51007e11721cbc1071a92394c63084b30b8904266188055020e352425687b70ce20424628803f13620e5c7298c610cae11743568c310af215f429e4397986212b4338810918a200fc9aa87db107e30ac27784830cee0902084cc310b9612b402a81071a92138c26a8c2b18c200ec32b810910ae124427b8e1d032204d435783970f89215e25680551006215c65e47b7895a041c6a48c7709c231446188c7700aa26c4321c191072e3b7a320c51b0a222ea2029c05308cd171602a85790afa16ee5d085151739057e0838d490a4e057c7398d0d0962394c75f415f8a4e041c6a484c7096633ac7298e5c80a71ab402a81071a921c3438d81910d7a04d40298e87072e16ec6a1864102c612d40af45bb80621f120afc1071a923a1c0c88055148e057c2708d311a8619042df8c0082bf01540c88edf02be213a295c50f1491133e3b2878a840f081c734446780aa15e42be853088bb0154628923d18ed10be12487b6848315f42bd8c451a3e318210dc4ef1035057e908824080ab057c0838d490a56086c02a842f065e0bec21884e508ba04440a181ab192110be21780551c8e0a7c6de442f8a56041c3748d4880ab14ac10d864100aa3b7c0838d490dd221d46a184b50842350c69b8d551a6210bc2e2803d0585086e295815f020e352410d8c4d186231141978c2b09ca04446ae84311849086e0c8852b1dbe093c0838d4910ee086c32081210dd2119c2dd8d54843721dc0c8852b1dbe093c09a815f0b82119c09086430436133c2f8884123b6087c19d82a91a9d133e2bc857d147d119e0c884cf026a15e42be82fb0f1628fc2334877832214ac76f824f099e041c6a484ad09ca138417d878b0eca1f7c4338d31065e38b2295c8771ab2392c197815f1c1634340838d49086214ac65f487790fa21da120c031009e090403c487782be37ac695833519ca04440838d49086221dc64b487d82be041c6a483310666348c66281110862320443bc1ab241d01560838d4909063a1c72980548f6f1edc433415f82be0c6c18c83171ab219060838d490af215ec17d843109ca329c640415f85ea19040af4875820e2b546a447ed9336265c28a899e82bf0bd40af4723801e4b7a0afc64302be34aa321cce5020e352427285790af610c46538c968b5f010c682452b808e06ac68244fd86ce2eea244c043027d057e0af8e4b062e382a099c03d026510be27b921482bf0c7c1988dea80ab15ec2be80551a3e057c67d442d8cae19646a18a4b1a450e5e10b8d0f049e30c2105c431195906be01d8b74831f173c347415f9d7e0cd46a1405580aa3434662831f19b9015602a8e0b063a3562098c5ab0b3a187a083c13102be063c2258443035e041c67893771b861c7c0ef857d0afe109494982cb267236741438d30820f06bc098818f0896041c0c881dd042e1c7c0ef841d19460b2c6e493391b460a1c69b4207872e1e82083c1af0262063c225871f03be15f42bd81070846309461f82071dbe389410b8c61059614ac27b933916d60adc61c420787de064409a870d0e3615ec2bf8c770d7a16f4357820718c2388c52582fb188a082c32c80ab10ae20dc215842f17e9081e2be857b09f9041e0d78131031e112c0c8815f020e3b7c10d8e25005e093c103805107de15e42bf848101ce01dc3ae874b23b6311c10e842d056a1d2469f81092672373c15b8daa820f06bc098818f0322057c38685790e3615fc08382fb107a21dc35e848101ce12242be857b1ab2350c35784fd8a56303a244c05100da325401880772416)) (q (ReplayFast.packedGroup 6 0x99c9d2929307220d2c1a68509033a058c1818fd30d5e011c0a284df21890f1e133823b050e0a6c02080fd0842108c13289e7033a18fc6bd90c1212642f485d85c118c600fc1e3432d84ce0a7414f829b00fe0f747cf8f9d0f4a181400c80a104fe0f5c13583f108fa0cb42cc8c9924f10fc614d829d1f3a0f5c771803104ce09ac2e0823b13ce18fc23c83f11f2a150e02885d918c62104423874b0ec6103403b82e71c0e145c5a043f185360f7414f829d1f3e1e94050860504fe279c3278651075a099c03f80150bce4e942a383910b9e0c0c3578fa087af1704133823b053a0a6c03f84210846022c1328f951f26279c7ad819d0bb200fc31f85ef078f2104423874b1db1099e13389ae87170d149d2433f9906351203fc07f263e09ec137833e865b320c7cf427b8116099a03fc80b00fe09ba042c32d20d901fe8e2838b078e202c044808304d202146a2860500fe41a41f8827b13cd0f1e405826f1016020c044838b04d202148e283c6810b2e6404c85a3010a09f21e3c9e707160a7414f807f07e23e747cf860504f720a413d438b867e405c1c5807f067e0fc4834826f04d2020c1e386b7212a0f8c3a08542878f279c03f838b1a520f1c19f438b80fe0f7419f826f01160e2c19f826f0116279c143807f04d201748608d97078f0fc41a0827b8d6e0c0a03fc27b202e01fa13dc27b00ff0a2414d807f1a2a202c1e383d704de09a402e83418e7a49741a08857848208e21ebc3f107ae0f1c84a8d7905120a6c03f86b7205520e624f80be878f0a84144829b00fe3d044f3838ba4d2030203fc3c708fa0f1c98f807f0c0a09fc3d2801915da0e2c36887350c3e1664075826908ba08e21c5c3c7263e01fc99c860505420fc41eb829b10720e2c30f483996ba0b545f343c780fe181413f87a5014235c400a880b078e20a405687370da2187413483ad106709042a34829802a1f1e66086c30b9e1a4a1e3d1c513cd0e2e2e78f530d623d5a03fc07f067f202c13dd31f04cf11f4576407f8b2a026413e8b990b464a8c1f8829b05464d441eb8829078e039c98f807f04ce3bec13d800f008e08e47e5833b064a05841c587c70ec601ea13dc595010a035c03280ff0862030a042c015005208e40bf82fd067d01fe04c827d17320054020807f010a09ec19f43c78b2a02646af83c684f709ec92f43c7878e165404c827d1732168c151829b1aa20fc400a82671df620cc0ce81611f964c5c023819f067e1c5413d84669067165404c82a3053635441eb81c903960bec7e5832516c50f1e2ca809905460a6c1f89269262e0f1c7e58efb064a05844c682d3146520a63d3882908be279a414c595103303f4137480b935e42544e743f187e20a6c14482a30542408482d93391e890fc682b8287053e0a7485b915526723e1219cc3f106711bae06286ea8f970ca4196904084f70bf413d80288f6f006c25545cb822a05721f8c33507e10a4e81d90ad0526445a296c52d0f6d00ee2e5803b1a011ede8d290e48f63167c283474f9026148a399c43906111c9619783311fcd1c7e3a685f284ef06643e58fc6830309dc0c093310591177e2ef825304aa3cc238dc73926411c56032806103ad1c362de8c40823b0474336879e8d8f096c4d846778b7a4762335d06b22f6461c879866b053a0a1c7cf90c3013219dc4238763084619ee024917b1e5a00c40288cde8cef0a747cf80490ba619ac63182eb08463cb420180312416136c27b91828cd7095483544b98b7e17649c682e50bd90be683582f9063a44a41a284b885f300f41fe87d70f6212e419d834505f244a2332c3a303ad054e9ae81530955196691f9354899b462c8a484d3136112e683581211c0217842d2805d04ca08c472284b922920c741cd86bb225215f4120879f074a004c97a808c8973461c25c842322e912e683584c91362095487941e18086078225bc659096e40242668ffe896f12dc25c90028cb32ac480546438da21bba2f1c0a103ad177e820911d04b63c5a2e2c0ff085916ce0eb86ff03c1014e029880a8b53014c5da457f80a6177a16fc05305bd15f602991948af7014c89e457980a63c6229ec053228d0d4602983508a4f014c71442ef80a60bba271c05326911296029937e893f014c24f449180a6199223bc0532171119e02991a688bb014c8d4444180a61b1a21cc0530cd510c60299340885b014c2f1411780a6045a20fc0530b650eb6029891a872f014c93242fb80a6481a124c05310c90906029927e842b014c68b420b80a616a20f0c05323e1077e02991ec83bb014c39241d780a607820c8c36114f22a1c5a9415f8ad613cc27684ab024a04d604d847718f90426535850f14d1041e0838109164e145c59141098a3a389a083ca271452143c51640ab8d261b0202ac053033e47c2029c0550156014c0838d490afa15ec07e80c119561292055c055026a04240eb84f707f6014c0838d490e1a15e42be871b01fa03040d582fb0a4e057c35e821a80ab04240eb84f7020e352402a82fb0862394c6564055826a04240eb84f70416057c0c880551a161f6c41f80ab03ba3564357821483bb0a746f1813500aa1abc742415f8322041c6a48e871dbe057c6a140ab820e35246568e87149632fc0558c90821306440ee82410212077a120c42100a5077e69b815f826a015412189b08213) (ReplayFast.packedGroup 6 0x58c26482570ea642fc08e90b08413012405f41b780fe06dc89b8eab25e906de14d83dd00fe05b46d240a983820302049c0491af501fe0db80931a8a01fc054827b05120a8c81692a3051606dc0498d4504f60a24151902d1732168c04c827d1aa202a403f826704d6082423e80f701fe0a94113834505a2171482982e905aa3f2c18c8b4485a303dc1518d51051240b41138345169a171482983191f9509ee05481b70126351403f906b051a408c951827b05174d9c4ed828a854b08e4233817b26850a2e5cc85ab0b46026413e89cf04d60e3411c800f003647cc3cf91de84f706dc0498d4520d60a348118b990b36183c831906901523bd403f826704d60824073847d01ee03fc23982d120c211142248ed320be419c01792d51f8d08265cc85a3013209f495189e70ca603041f88d7a815306dc0498d45008202a407e820905120a8c81692d323e508260db80931a8a41ac1468d7b204502a60db80931a8a010403f80a901fa26bc31f8d7b04120a24151902c841341a414590228153279c0458aec812709ec99c80a901ce06dc03f8015054a03dc07f882908fa099c098823b04d6085c0228093051240ac7768209204e0b4c02485d1246a187c256860118de0c0c814937309ee1f9c9058751005e4e2c7df830d203d0c0e41e84db1f7e2fdc81742d384f64ce415281b701260a24776801500fe02a4414826704d61094104c217008a11cc23e80ff01ee01a42f3841b274a0d2c8fe8791093e045c0b182d9241e3efa049c2a504f620a4133826b042e011411d80a908e6054423e813101fe03dc99c80e7036e01fc8348ef52046418c10483ef01260b4483082d320be01242e892350c3e12b43008c6f060641949b984f70fce482c3a8802f27163f1c822830d83be0d141864303907a136c7e38bf720d90b4e02885bf0066482c61d807709ea12b43ae8749020a121c93b906485a3085c02281b700fe005403485e708364e948fe834b022e1e4424f802902c6011c7e342a584f603f4054427b836e0adc3d2809d015209ec081847d03fa2bb4152826a856f0f9c14482a11e810a960db807f0f4a181419f801904fe166464c8a1684f7276c13d419da0be0a248124197a0d20a847a940a9836e01fc05482890542065c76b8f410f4a1814010827f065a02a415081b7032e3b5c7a982891e82067476e82610c0a09fc3d280a10032496400a89cf0c7e188c3a287010c9e07241d686151e7e0a940278f490ba2151c148919d1665013e02785db04c200cc2df880a854b176c20e8f49006616fc21784ad099239c4799419d8c0a09fc3d2802100fe0cb442d419781520a8414481b700fe00544d789e70ca211e40ce826b032e4ce481582a5250240940249235017e00641e3902b042e01142f282410dba4b1442f902e854b085c02289e70c9e11c432889af0bce4e949498391069a47f4181857b09221abc2a385cf205d065e4d7807f036e02a414482a1033a09ac4f3864f0ca218fc11d80151ea63d0476e860f0f4a18147a68021014209fc1d682a51e96065c7a485d10a86151a0cbc5d900a200cc2df8c631082211c3a587630fba102c206807710ce13d417382d3085212b45ab9277032d0a964d785e7274a151c1c885cf0f660c0a0cec9e708f218fc4d7823b08460994210819d056e4ce4815900d204a0a9481342b793ce18fc4d7823b1ea63cfc7a48f4b054b16fc02b8c6310821d2c8ed9215043a145c1688e06815302a441481b701524ce4811820920d201fc4d789e7047618fc328847108f232ac0a8906307de17f4049828b1dea09ac15b9061054a417c0249235017e006443283c784720e4461a83c70606067416989c890cb06dc8348d290bca090436e92c520da217e3578302878f26bc1c88c35196e0672152c5d900a200cc2df8c631082211c3a588370fba103432a82a510ce13d483284ad24ed0ade4f3864f08e219440db8d29002a01a42f393a5083647f424885b0851708ec21182650842417c80a90610b7e0adc77c40a9836e3d1c14590230f4a00443079063078e3bd42258d6520ce10742e8840325aa13548308fc7015241921e3c4231ac90cb61c9838d015a0f1a0dbc32d036e20a64ed8ed687af38f486141b780fe0cb40db8393015a0e3414e829f05360f747cf87a50c0a008413f83c7879a1cec3998170836f0cb41e381b713b60f5a0dbc29d053e0a6c1ee8f9f1f3a3b8c3d2809d105206dc4e7482985360f7414f829d1f3e181413f87a5003200c42e082550c7e193c30a8f5b0bb6013c405c79d0bde0b4c6dc4615846a150e2f28440878f150c07e83c68a870a7414f829b07ba3e7c3d289db10b50f5e4e7870101810f1e02089cf0e02492a196c26704760a7c14d807f065a0f1c13583d701ce11ec2a193391e5a461c01885c10c2a202c8bd4615a67203dc23e8217008a0a7c14d80690b8a18543c8454387ae03dc07f847b08e611f407383c704ce08ec143829b21823c242e080310a8642f4405c0510bb2482c03b8765109217c463182e905aa14545ac4543842e0114143829b002a4e94034929306960d342848791093e045c0b18029008e3f4a1ebc9e701820f5c99c92a3173202646bd86530b4609f41f8c00f193246d21ebc9e708f218fc1e3826704760a1c14d90c11e12170401883d70a8642f21ebc29b050e3c244f38cab08e2))) (q (q (ReplayFast.packedGroup 6 0xf4c15a80051e92174420e861f1e9618fc2ec8051000e17bc2de8f5723ba0cb479982071e7d001e0288841108e1d2c3b193730f163d3c41e8f32800b0a8415a8005009e3cfa002c5bf04c20a8430283d3057a0afc0028f4b000e18fc328832d18c63d5c42380570fba124443384bb1e9d001e02885d9006616fc130861f0262173c7ab80570bde0bac61d920b095a134c25d84f5000d015e0198841108e1d2c3ee939310ce1c3427a84ad0976001e799927b1e9d00162f3800504ce3d5a002c3d300ad000601d804d05423d4c6a282b70c0a01fc15a842308423d247a585bf00023cfc78e8cb123b6210425c8c630d5e18fc67a8f56800300ec6a282b70c0a01341508f5308463d242108f4b000a000431f861f0902173c92c8f571b1a1abc13286c304bd00162df845b08e2187c2e78f57098e1abc25c8841108e1d2c3ee800707f9000601d804d05423d4c2108f4b0bb2108c7a485bf07d6351415b860500fe0f4c00a807723de0cb47a68f57098e1abc25c8841108e1d2c3ee83fd1a16110c0028001000e3ccc7a8840d085613d427b88371e9e195426c4077807601341508f5308463d242df84211e96351415b860500fe0ad403b8c63109221143d7883f01f60b9c30f84810b9e49640e08f571596131c35783c30cfd03ee4de82f304ca456a03bcd6d10d9015e16a8786809b00ec0269015228201fc7a39069056a01dc8308cb100ae1fa43d091db0ec61f7442080fb0d2e3bd207dc42320be16fc01c938d0a220ff203bc41d0842417c6ab8ef4809b00ec15b807f1e8e351430283d3002a41a40268ef504c203b4016807720be174430f863f065a41b42de908b083a418203bcef501da41a4130807701f6418203bc3fb005a014403b875d1aca1d2c40391ee81f70fec9c18d64809b00ec026842320bd013601d8d45056e3d1c05983fb016a35942288c7520ce1ba483685630abe131c4d4403b853e0a6c143803b21860a747cf809900fe0ad48c3825501f64be4852817501b20b2c07580ad0c121ab402691db10820b6a026c719002a39a410e8cb11e5a01348bd8041134600a20bac03b053e0a6c07d90a500fe461c14390c3053a3e7c15a809322ea05d4796804f809e0bac5b84175853e0a6c01d829d1f3e0a1c1eb40fb83320a7c14d82870076430c03f918704aa0a747cf809901f605d48ba91870b8210748bd867b0cd61d948c5884904e905d615e918704aa0f4c0ba41b7808e08f20bac0ff013205d405c81b7047b17140748714836f3fec0db90cf06520c748aa9129068a198c1838309022a10c20bac0c3067a011c0ba40fb857e0af48c385c104aa02641e980150082017439380fb020a10b408b8ffb230608f48ba80c303121bfc9c381b1229212fc404423d897a26c417c832922a9066614f829b00760a747cf82872186024c8ba807f057a461c12a83d3018232ac0cc81759ff606dc0ba90ce836f13347fd419981320bec0d28065085905d6194831d22aa2034894411d82ba075a01dc11d047a02642cb81b7053601fc15a8d63061a0cfc0ba92a523ea03046558d7b03a6072c02381b10dd2066485091731e5245dc7fb8e69061e00ea0ccd1f503a6072c0d886e923ea0a6c18686510c62074c1d68605002a0a9416981990612151c353844085a7194431881d3075a0f4c2cc82d3074a077418486a9248a109219fc47d041105d600a807f07a6047430281b7047a0cb414d80991ac60c340ba917322ee18fc23e8d7b008e3fdc01d87950e9a1abc2f941758536047411e80991ac60c340db86510b2e01fc318860507a6005419f832d08821b4437785e50a8e10e41d69337030a0304061847f008e15b40cc8174867f0cfc23e81b6867f173c0db859d023a01fc14d823d0132358c18686510c620f4c6558d7b008e165c16983a503ba0d4c18442d383320a9212bd157066a3fc211ec29b053a095c7ad823d00fe06dc15a8f9d0b82176c31f85ef0f3a210477191db196210847ca425785360a747ce829b053a095c771801500fe0f4c08e8605036e0cb439b803105360a747d0825500fe06dc318863f07a60b4c7c9841d1f2a47e435785d902ce058c3e28f851e6e3e041a281110e650cb630e873705be1b7441942d384aa0b4a12bc1b7023a0a7414d842308e23e4c8f782571f2e3e842218f9a85a7344c357871f0fb106de03f82d301b2047430281b704f73aac16541b7823a01fc16980d901ce181414d83d3036e165c196823b011611ec111826f01fe187c2e281310b72173c2e8827b1e5245dc7fb803b066a1e64559877500122ef213dc23b04f60e8c0eb81150f3d09ee93c9337033206144d884ad1d9e15b413d9184865b04740db859700fe0b4c06c860505360f4c07e882901fe187c18685990b9e0cb40e88e6306a249e2196c09900fe0f4c21881d701860e8c023819915ea0ba457e430d84aa094c79543038e6a1b0216ac6e308ed0b4e0db811d0132165c76b8d631b1a04c40608cab266e09bc168c79f04d50a9685989b0851711b4240427b89a612da0dbc11d0c0a0a7414d81b705360a747ce8255023a181430f85cf1f42095c77182678d5e131c41d8d1284af00fc14e829b08423e5435784c70cb212e20dbc1cf1f25047614d83dd00fe0a1c8608255036e18c49759221184e082485d80c1017e358c0c480471e123f4c86a90b70b82) (ReplayFast.packedGroup 6 0xe5223fcc570942143223bca3d13922dca217c09b08d910ae2bd861e8853011c074440da2624812205c6930d790d06134805d04d2330438e834087e31a742b742d9816e0b621f7ca93024e2b821f5c7370ca5034630e861b0d260342103c019040d0f9e2489276825f48640978a8087bb0bf431443d7882206721e3c7150461061e1d2849f030d0eb6120846686e72bc40e58372874b03fc07b81d686e728dc2d18466858f0a7c0ee406187a60b1c164806105e5001e00c800686a34be4240433f8e6a1172187c33d241d0c3628b8aa485f7287c57d851715f10be650f8e3715f50bce120823685d307a40f289ba85cf48743df42e597a215245e942e3972213f453542db8e22271430086d50a8d001e007800685a7475c3528546856f16ac141410982122f3c5e9851714cd0426084851d0a262f62152c42508e24a4a151d2f50e1636c2150c11724ed0a7e35386a30a8d0a6e34486c2851b32dc3f642898e6a0ad407786b909c61e12143c60b03b909ee0378279948e14845d042758d721aec0ee425f8042396211ecc37058d08763028546840f00840ae41b79f1a1abc7c8419da64e12020cac1950d6e1acc8c441998e1e1c8432941978d96151a0cad1570d5e454a0bdc6ef0e2217a406241759ade356a07dc0a318f903ae35f87a6815b1794415409394ee3c9203fc57b0a8d01ee8a6914f08864542026d3090ad900ee10b804503ae055c233402f8e6a1bb2003c01b0e4d00160e981cb03610006000807f000e18c4613802f254a08240268007002a01fc1e9803b0c6200bc97c92a523ea072c311800102a248842cb8005045609ac32880c11956074c1d68c27017e011c0d885b1088204942b586a50af21fc404982e7161a2c4403d8b0e812726dc4da89b900f71214214907e805f001c000807f005e01de3188c27067d00be017804c809f06a40d181d6809b000403f80070c62309c23e80bf008e03ec0608189000a00ec02782a30099013e77a906904c20652026cbc720ee065c77d402f800201fc0038631184e001401d802f017e03040238189009a3bd482f9069009e3f1a026c00505121094000802f0182062403f80070c62309c05f8047000a00ec02682bd033a3bb48158fbf009f16fc049404d800201fc0038631005e03042f38651002a4b742cb817b075a16c2017c47d000f000403f8015000e37c40178049017e03646c39273059609e438c870b01d602b431c86bd0eb2100a017c00100fe001c6f88005007600bc02680c1017e062402380fb009e3bd480a82470329013e03f8007005e001401d82b5054641dc77d9019009e4232026c02f00fe001c002803b056a039c1b9804d054605d482f404da0ee3bec80c8b71211900be0038005000201fc01780c125a609ac6c6402f81b244dc13d4007800a000401d807f07a601dc07380d9000e01340cc8ef520d60a34811807b083a03ec8349061005e3b4a0ccc001009201fc06c80e7000a00ec1e98289054640b477d8099018607dc03d841d01f6423483e802f04c2482c0b184f509ee47e48449091022e1eaa026d137039d001e03b803b009a001c835905f051a408c23991ef02e9001e026807f00ee03640738005000200ec1e982b505120a8c8168efb000e01ec07d82a320ee2f1c846819904c20f0417987ad0fba32ba0ccd077178e065e846809384c2057a03dc0ff036d001e01d804d0546001477d8001051240b403f807701b2039c1e9807b03ee02e411e800680f700ec02682a3000a3bec0008289205a026403b80e70186011c003c0fb05ca41dc5e38163000e32ba026c07f00ee001401d91370c3e173c03d8ef520be41a4026906c80f7000403f807701b2263c1648597226e187c2e789db184e04c401d83d3002a03fc04980c3067a01ec023819706a20c220cbcfc323722e4a049c0d907a602e40bd9337086216d438a859f0b9501ee174800100ee11cc0a8847b01fe01fc06c898f0592165c89b861f0b9e276c6138005014e00ec1e980c32686011c212929300f6075c0b5818507463f0c55c8b91148a2e245c7872f08521c140b18ef680f70fcc280856f09de071203bc00100fe01dc0248093017e05b40608c2709021c2c0759225080501de000807f00ee030402381ab017e35ec613816d0e163aba03bc07b178e00040608189000a00ec07d807705c606541518efb02be41da0cacbc71dea417c0afc4c902c632bc0ca87df0012133a03bc07b01f62f1c00080c10312001401d815f1af600ac0cb82a31df641dc84682610992058c03b8c3a832f3bd4835905f20d23b4c830938302eb1114831415f81f60004060803b00fe05b40ce848124b24d6c9218b5b0ace13244f040fb80763f2c1518fc680f70004060800500fe005476b898f026236346138225017e011c03d82bd0f0e04c465580c1084a07049c18481024a1044255815f1d6a278203dc16d059212040e981cb0ad206c203bc0090329001e3af807a800b000403f80050c62309c6b14005800201fc07e8041018235ec0e0816d0901000603f800101b200ec6a282b70c0a005423e847b0c3e166407585cf0596065c0038f47000a3b740458421250630d489c80578d3e15ba026c26104cd001e000847d0076351415b86050c3e1744150847323de3592000c01500fe00ec6a282b7009a0a847a980011dba001613082a10c0a)) (q (ReplayFast.packedGroup 6 0x90e32c828d1bce1f1c2238242910b13042648fe09107108400384810dea108c9b8936f26223ac4353853d05d919e619a85308b93172401c86792576324a440c8770d8521fe7408a2e90fb180c0e748778b9e1a0400a86330c9921d686c84c91fad1c3639d870c90db1a7c1e88828906720cc3d946079b121ccc19c42878c0e0a1a419c6030b9e1cec34286dd0c660b1a180c30106bd1d667ee9107066643aa2cac33320810dfe419903c859f0dfc2ca8759059e2c5a432c33f0729218622e82f28487090c84c45118a2240d242fd039219a0c7c88748498d0e082a423c69f105121160888a00907f362439f86c31dd611741ca483b86ee0df45334837866a4e62419cfe3066a4472415c56b09d1207e1e8869f0af50ce619c881e90531cd416f86bc901b1cd483a86bd072a0f4416f480ba3763e1a404c5a70d85201e39a86ee8f97108414542c787a20b1a286c7dd0f8e10846f386b704b21434875891721d11f1e7a19037088e40e23d3cab510351d263a492271ef91d2622287488f43223421e843b0dae09d23bac729271d1d262268f708e8b158c0da470582da49ac37a43c9807e0f22287c50f072d1a5e3d384c90f41143e08481071d960e0c1b5850f14ad144e2898a891525144e289912682ab142c2828155092518ae30789b2872f0e5c3158bb906e2299a33dc015011a1c142a3464d8e6a1d22146c28d21f9176e45f90e30d5e439a215c5b70595109e7bd903d054e43c21e4c0391e850b7e2e786e308550b6e72c8294851b425c12190368493166495e40ad80264a1a003c47d10b60a5400380ad0e8a4d9c9608426835f12b434b40ad88fa001c238829523de108c23c842110b602b439e92c1084e194a056c39f1e7a21841bf87748057440488784471efd001e14a86050c9e194423e847123de108c210885b002a18fc3d28d711cb2001c04680130056010c12486ad0f8e0f24056829105b609d43998001035e0ce466941af96da379c14687f1212e40dc0d78fda851b16342ed867a849311f4327885b052a1e94003808d0086004c72c8d710c0a194423891ef0846005412485cf0dd20b7c368868f05a61934545424988fa108c14a847123de216c32787a5000e0234021824900021f7466988bf0f9601ba124c47d0c9e216c14a87a5000e023402180131ae21814328842308f2108400a839b186a0a341a6832d049207723f8c5bf1bca0ff23f6c7ed0fe241cc2258f488fe3110c2238f508fdb3d34837845121011f7e30d87c6815b1cf400a937100ba0bcc0568601065a1af21e4c73d1fbe117436e83c8851b11f42108c3508f200041468b33016619623eed0dd1eda111c86c42498492206a3d7c1c903590a4e0008292801b005400643b383da1eba1b9c3bd07650af615e83728bef00042fb4037800200da3add36d0eb516b60008894856300542d6418180020ac206ec0dd03010fce39d864280cf019c1f947c58a6613542cd843f0042167425447bf8112020c30443f98c3a186c00a85468483085c12042eb85d60fe23d9c60325391ebe3139388835f176c0d747ad865e0cc47fa47a7a06e43fc1558f708f4300047e08fe505563cd23cec041193e02322b0c4ef09e615842554795a20240dc19a8fda8f231e445358b9106fa2c4a3c8c79106f20ddc5164791949a0e0c57d435b86b64adc0ab4787803208d23bbc22d23e91dd661a8b328ec70e045eb436d86f60de454142e385c60db4526836314b10db61b6837916f91d7e22291628ebb04640eb4397872e289a138cb09164a2c645748271164d18ae1c1836b14a916c69d2826a8a5f167c28444bb8e6e1ddc329862b0975092629784f283331a7483a40eb8c3a1cdc2d880c523ad02ae66680eb015609a2075cccd0e6e06649b4877701d609243c240ab842e011439b861d0c360cb40554759870e2b923a9c39904531cdc10b8045041a08a2169c2d303b90ce6090833884a34b4c1cc42478d264b1211fc0cf20663bcc1239012819f033c11f825304a23c023a4c69308161b740ee472d814610ea393c0b7017200a238fd1b321ae1f2c7ec470d8d9e0772382c05d05210f6639683d88bd30a7c2f446c1842e08cc120c04504811ace00a81b3036a010c37f46a38a92154c55343bb87762ae234bc4a71d6919fe7068d95051e34921d9c3b307822ada0bfc3af02fe1ccc1d5467b9f9e425c4e8909c87630ec435e4397961e0db4581411d872e0472335c5530aa22a8a1c2cb350a9e2aa20c8c1911e4d0dfe012838506ee0dfc5374385870a01ba243c6a50bd10e260aa8486870b0e241c28a448cb339947a14639879e075a30ac1df022e13ba306c157073912e600084b88c17183413f4609802a00a22fec60d03b917ce86b9033055243922e2c0011912376c1558d188acf0f442b34595943e288c1bd8a308acf056c3329204897312e487f452f8a5e13ba2a1c56b09e508a611484cc8a233f6419a90f48a1b00041538f7b1ee2245c7b944fd8002363c1478d1888af0004819828f214d0a5600084fd08ae0a9c14a901c88af000422b44b79ae212da27ec0012675136600084cfa1ae3db41539032899b186c30e80c5058d12fe0008595206a3dbc15590f2897b1a740ae44bb8f0a362225cc001132512de0008d8f267a322201acf6b006a434a1f7c3ef17651286305846c890f126c283448582ae) (q (ReplayFast.packedGroup 6 0x2c741de81ed09f5028e361819106f901ee27284e700f5021e04380a286cb0d941b88a4506d6290a1b8c38306e22dda1cbd1fd239a141428385e51cc50df683a86890d3a041a1b3c119075d095e12b905686c70cac81a4313822a0c2a157c0010be50a1e399921d022213b213bc043034e06842d4424593e227cc28b8994848741e418d90468437131c2599170842b415413b419d8dc61b741634181816a06020ccca690a2a29ba080c1d10f5d001e00380fd020105e62ca8fc0822b04543ae411d936240ca080c79d000d03560ef814481931a7c35e40a394420d8c511408da376032440584431f11021e1be8b00806b144c5ff40239766293c28b8baa800f000401a80190042008c244885b020200440a2800709ca1aca003c0350042008c24480070bb61b0c03792d3059e016e8d990d68047001c01a885b08f610842118023010e0354051805b2146497429486e3042a023202dd31f00b5028e5b686c3086a0b9c05140d5810e001c01a885b08f6108461a850d1035028e361881a810f001c01a885b01021a2414340818bb61b0c0ce4007810e00d4003802125a61222003c03510b6040421180d50042001c04383cd010205e41cd83130d72066408e80a301e50666211842101e605541464179a2860a1a040c087079a00d442d847b0202108c06a802103320e6c3a086bd0d321a74439811d10d6028c0bc84ab09de02020ccc0350846021c1e6885b08f6108461a91430486066410d4243868e12820ccc10110d6347c25040878846001c1cf839507a21a7c02c808710520a32043c6e9097d02062b682ec80b30e7c02b8394806b00d402180590202108423d80870332020498f82cf0d861a240a2810d00fa143a040c05901f2040401a8081010e06640218db703be00a4107801e8333090c1cd408780b2020401a8043020203e41e881df0c1100d621183670332021c01a8059048a428c294424586ce09140cc803500b20e541e682ae86cf00d42868245006a01641e88199055f11cc3d080f284b332142d5912a848b00d402c81010d86015c121c2af072902361ca868120ea091434d92db011906661218087006a0164003847b08e631f4436831321460d9c43a8de70f8e09640cc4367872e1f72189c6b9072a0f344144243810e00d402c8007010211ec2398d891dd61b0c63e833f072a0f343a0882910c21a741218106811b1f1c3ee8cd306520c52043c03500b2040407c808701021a2427786c326fa023201ac423006a0164043842108f60c4c1b3843107364c7c1e44431986a206a1b3c5cf0d1e00542d5865d08fe206a189c05908f6108401a8b6d103630d41738434850f276c0ffc39f00b70b3c267403580b6016408080f90846021c0408473050e07fc01a8311933a198c15dc119022a18e418341ff873607fc15d82cf1b6d0a1e1e881ff01e60a342af843a83ff1ba4275808d822e182202dc42300b501b692c839e80b7016c1cd84ef0bb6487419c806e80b70f4402c810101f213bc08b80870102108423d8029186a07fa02cc015015a108c14383cd00da010c94c8e6b091202340fc805b00b2107c21881a124d20f94384874107360d7c6f6921f09d101b6143842308ca01b415d874101e60a34188912f0c550c467728214806b0e6c01a4025804a0d9c5834035806a4a1421f831306223f0221fc06f0d6e34b221ac39b0bb601bc595883b1fae439c19090c685c30cbc21f419d8e3e01ba036c465050e0f34003806d05760b84374887703390b861e686010bfe09d48e242bb87364712036c465050e0f342108423015a001c0368b6d086a1d0477586bd0c0e085434c869d0cae0b8457b8b7913aa2e8c0f58243057644bc5a3465796de13ca21ac39b086a176c03782e70671119623284be89430ce42984465884230d41438fdf084602b400384650b9e0054374932709021cec36e83e5038e128427bc1310d1d128654588330a8111962108c35050e3f7c2118435886a206c2378c7d19a600ac3e388371bcd10d63d98e1b19a600ac33c87c6851b0a347b8882d21f50a36146844f08a23df2146d11708a63de2143c007051a13dc1438e6b015a12249af84810842108c14d8043011a016402d80ad091239ac94c8015072a4df434f8e15086a1a2c34186330cf6128413a443580fa17546c486bd052211b48db84e90cda12ac21a8f68850f0a3427b8287084611942868529a50a1a5c1cb450d996a497419f4465851a13dc143829a887f0c748644287851a13dc1ca869f07a2001c2868287072a0f4423787a1107d0a1e24084650ade1aec143843f244649ac4d9450d851a108c079c74901e513de211839f07930b3c94241998332041a1b2c37d06ee0d9452942978c42359a146c42108460054286860318fa119414b828d110220249b88290851b001c21184210a1a0a3414bce490a52180c1cf82cf21b23db486d83c9052e11448708c850dd2053486f90e707fa13dc32b92508cb3176499287d68a1b108c28682ed110e1ba441f450d884602b417688870a1a334c0218e6b091213940d081a726f616a2286c423000e196424087c7101a143419487dc901b221c1ca89d30d3e4b140834659800e203432c8423002a220c443c39f059e1f72441d371107e1cfc44185a3103e4a0a441c5cf0b4e1784326480d800e220c32cc245073e0a361ca869f1019) (ReplayFast.packedGroup 6 0x11de23b89cb0a2a290210dc21b098e12cc19890708a13142440d4641938e13ca31ec77b05d918ee16383988bbf177c8478c531df91856967822a88cf35bc23345b1871a16c2303c22b1665158630a8560805700ac30345158a2a148451d463980de2d2c55f8bb30eea275a315c3cd0e1a157c0394609955a02c44df46079ede43a422390ec82db05b463a86f482a7169468f81528a1f052c2879031063641022ffc26b07224e9218cc31905c240c22fed20f021b2774086810f074917ce1a683988057334c199802a837708840dd42b1844209aa11ac239072208d20ddc1bb0561178e11581068b97085c02245bb895e43e224cc46b08491186135839e8603038416442c5a076445412d8f10813f027c63e42b185620b140ec830101c10e9e1a38349074e12640eb445988c2143c18d84592022093c828451ba37e4874275431fa39a394494941479d163e0428d8447028e0c7c89245a988ae11b2296c52d03b9115e06f87c88487090c22b831b20a2099c77840cb8e16032a016c02d0f690e16351838480e71c24039459592fe359a2c1cd3319c51186577850f08c115fe31381388acf10fc284454d90ba2e4a0a3c1471f4114ae28e852a8a970044663452d848218f222bc4571ead14a606286ee8a37417c891831f22ed0ece5c88b7d169629341d98bb28a2715445ef43a783ae0e9c189435f82ae0d7a287c31706623c8c12d914a8a1b480460644cf8a922e7a1cec39d094347f440d447f8aa215345d7446593a61202230cefd211e093c80d44599dfa0c6c778417f82fe0c1c978857c82ff0ebc0bf81d325e2092a22bc447210d1126277921d042910fe38887190e3a0b4a15dc2bb061110de2bf8546886b3624399821488632d145ae8381146910be0d28838881b006472c4405813a178a1f3ca8314ce0dec52343e380260f9a1efc095085d0dd66ba85fd0ce50dc6556837515390b5616a86dd0afe0fe21b4c37107be0da453543df87020de45f2423f847e0f7c228845322d10f7e7c7844f1f150f2693786db0e590df62e5866486e301bc5c8838714990da61bd8a9486c70da41b1844f0ebd0dae09d819f00a600a21b4d15f22d2110c8b2426d84da00921b2c6850d1a151a1b1d15d0892456211fd15f22ba11547c3408786ca021a0b7c06f0c8208fa0afc06f0a36147c526402582de00940af86c30b9e0bd423c831599060a520b7c02502be1b0c0c8874711160c540b780870a5905be23d8d8102de030218ac02502be1cfc3628cb5111611ec000842508de3c7c8e6800f0032006c3ad80bf0c5603ca043c08706290cde05a80b313510bde221910c85eb11ec054425d88ae435a0afc02508f6057a125c1150611057e012874702be0b3c26c415f804a092c3a382cf0322062400090d721c63c2c81984570b82026410490d902be3f5c0238d7a849700943a380c109b200040c884270d6e2c5c5188aad02ce0f04786405ba366016c1b190f4847f16ec03740e58c761bd40728ec4819f092c11f80cf04b90ab605a925a854726c477741f383ba15fc355407b80f610920cac7150e4d06163ed86af0e9d028e0ef91aa804b028c01291c5059d0096051802508fa06142388195032200044c48a2d144a07cc39580b315861db441787cf0b0648ac2a982ad1445084e109815e832b06445184185804a028c0c29095059d06160c881850a321484000802508fa00540518b3310aa491c4dd8471163a02cc06680f10ed61d9c3b687c10fee1f3c15182f508c21bec310936703290bd62028425186a0ffc2008b05086e4d2c59a8bad0fd10a8e290802508fa26ec2388b1d019a491c078876d0f9e194487183e30d6a06561ef8b12830b0644051802508fa26fc59e9247000211c459080b3019a03c43b687cf2456425458b40938c324392012c191004901ee239841a804b00040518b3310aa0be403d82cf004a0da44e98c6d240a103461a92411c6621fc1858405032a0a8c5188a2513121adc22c407b81460be442a8b3300f6274c6369205081a30d49208e3306161014049836b10fe06145118a25077a07d427d418580020612049cb33240a0bd40ca809310fe1cbc1518a251456262431281f3019a30842a582ada4d2281a151c72f03de14845908b39137e18940668c210a9649a45564093967a024c516419583fa03642b382a281272cec58e86250e5200044dd92470ec203343fd88010fee1eec3b8884d245a03c4324864b02c60ab4357833680f7028c17c88551666000403d809310fe06145188a23077a0f640fa87d1106227944348a0725ee28aa0c2c855166607bc2908b1724561f4441889e510d22ab497b8b3881270be442a8b3300022cf45168b3b16262c1439483bd07b21f343e887c10f063b0417a82f716161b4499b8aa9006e009c59a8545092e061429f407b832a028c17c8855012621fc934868d00f6281c1e185f70aa618949768a2508e6262203dc0a310fe0be442a8521155a0f0c09386190aa601ec4fd4093832a028c17c8855145a2cec934868d15520f0c0938619016a01ec7f9830f1f1d01ee30f80930c0601ea0cac0010bb6028c0ca82f900022c5c1de90d6832b028c17c8001032a21fc93485db14622ab40f7855324a648ec0134195967a49a455483c303290da659e8381145900960128a3106d22882012c38100490dae5168b3b1626))))) (q (q (q (ReplayFast.packedGroup 6 0x1052167c3cd0e190af625b85c4843b074c15e420f841e08720c3c0ff030d0a2e1f6878e84bf1cdc2664257841a0cb201dc20d007501560e380548487026c3f941ff8b9e1b4a0f9c51305c906c60d8903683c30dc450341b7859608f40e99278813b000404e41b1a1d20a9c7b8419187860dcc1db8ac4827b04f409d8028828f0c241b38306824706c40bb817d0955043e3028a17265d016e0608459023900360068123021e016c0a192d110de051c1cd848113a614c40008b3304560d142874147a38a048e087805b018207fa087c10f001a016c12481310c2600540a18123079a1cec4378191238a0e348e583e502e207240e58147036e021438886e10d9e120491983ae836f38048ea8488828f21bc1914123801a016c0a180c10492005400081230e721594159846f0322338c1764123821e051c0918398828f043c037805b0182051c92f8e3b016606da0a3c05b0406003406083d1052a1814137826903c2088451b411d828e192c121410f801a016c0608249026200540a1810f0e7215944fb82b308de06443688ce31afa095a087c00d00b60304098810f079a1cec08e91cb02e207cc12f848883e70054124800d032204c48e5805b0182109404284810dc2118c12b41918ba24b54294411d871a21441f09043038e35f4682926f00221e92087c00d00b6030408e85af09120084087927905b5047602d80c1023a174418a411d80b6003408e839907a20304158826b084a0d3424089d308d2118c29e863c823b410c2d7826e813b410487a82a71efd0216212848108d210440f9406d842a13bc2798449108a157c4e984aa801b003404e806d24b20004037839f0bb501b6006808500da027604e800d04f60854042839b068a001c1158854813b0274437809d001a04748e2839b02471194298411d801a0854042839b06920d1c1a284812466001c303409d895a00346c6839f059e0a2c00390d9010a064408e400d813a4964006830b04f5003604e886f0616027439d805b049204c4309831b0ba20c8c091800c8637027402d830b06360c9419384ef243a05c424084110e090c9e1858530864b184c191411986120c1c08c926e864701bc31c872b1c7614845058a4f271e28ca18dc31b01390c2e04e830b079a016c060824902620854042838d06120c1c90e8013004204641f9926f256a320c30282810b7249642b6930906de47bc897870d08b609943558edb09ea1044000879506fe444c3ac865907f90c6e39d8742861704c410a8085071a0c24183921d023249bc64185d109dd027604e828b8ba2320c02d82c0813b08ec02d8613013a0a2c0008b6d03c90c161b983bb17010ace39c855b0795079600080c1157627545d18b8b066e079439883c1056626c47c942fd95762e8c5c58b9f0e6200da145ce1b095a027411d805b018213cc145925f073226947c389b11e890a2e04e805b0c26151414582fd23c614c217ec001060a119423b428b87a2000410180c102620bf414a860504d20d1c1a4828b0a790bf62a283d103ce184c1a982210a7a0c14310854c813b016c10a8085223e0e6404e873905fa161c02d8215010a447c1cc809d05fa1ce43398349068e0f4406081310a7a0a2c14a42fd842a1ce402d80c10262161437786d10616097e01082da813b021410a83470262080c160809d04be0c2a04ec3d107460bf40eb809d0f7e09aa160c0c105290a2e1e8828b1f7a0c4a145c2c1146d094623f84cf1741016e02d8251034a011c655814519ae3a9c0d580cb0b52016c12880471af63a9c09892d3034a011c655814519ae02fc04a81ab019621ec00a831b0b6613a41cc925f0cfe20e4280828a8637049465584ab1055094612892d3000e0be61cf802484a3070402d8251195604c400082f90ba204d402492750b510be610a806f0a8609e47ac91130ac612a2128ccab02620c241858667267235ec04482b083ff36340ff405b80b64cdc1918001052a320c93585d105d9029618d903080b70c8c8d892d304a204c46be8667266602946c68007073e016c0c882f8814b04c48e58d7d01960294008804306490296193860f014a16d4897432789021f2c23682b104de0e2c1354323a5a6094400a8e2f0342069c2b1856b0a9639241918327266e0b6a193c1311afa04448e58a630cce107c192c2b10f490c8e6c6888684af051c32587ec84a3095c128832284f7057c13d432384ae49a492f84d884af095c19192d3073d0c8e0da85690ad61d1414a832304420d42191c1310f4a008425484a084af06d42b49269010a0ca4042806f04d2088412b40e181c216dc16442579382176a042c25706460c940428fc6864b0c9c1928fcc84af095c3d6905d06663f12195c709087d0ca617c800703210c16182899086470ca4191832b1ff910c6212846f08350c1603783050e5219ec9c78431070e28ca33dcab9070e282a182cd851725045608a830488b311645774415882a141233cc1e50162498a0e6c1cd0af519ce1e883490af5165699f930288ef079c3ea84770c4e165472145498a92154c55e454d8c722d442a6466d883a30d22d4c015083a16a42404665883a0a2a32bc3cf0609192e1988317115516ce1e8815b0b6506b625281ac8c93005462c87548c83022c003451584ca001a1d7c4e90c8212aa1d4c3a9075e1b5418441cd839a161a1b5c1a506d5) (ReplayFast.packedGroup 6 0x11ec08a826b05620d3400080c308fa1b8437382c481873d64279827880cb09ac011811508fa276c1cc847310521a747074023822a11f42e881cf0262320c30080232656051a011c11508f611f40e78ec7042a008c098826b226e27bc1a682fd0a7a03fc0249235093e030c3368122804711f412485d10c260d84135913713b608e49d280010732019412f807d0a8a057c01142c588e60cca15bc2b1243637d497a421d868a0aea10dc46704d502861a380a103ad057e23e83b310ba29145a281ef09f1045610d815f03fa16c406c838d26a608ec20e821d042a413c08a421d80022db40a5421b82be0e340fe826b0436040c10e89b2843710940af81fd07ca1c1c384925901ee0e349a9826b041a012415b8215022a086c63742b78b5a0264475853082bf11ec431826b04760e6488f8215000214c40af866d0295086e10d811502721c541be4123824613b2035c59f00d50ace279804f0b3e1582132cfd104c90a8600080f282a70b14789815284cf122c9ae841a813f040c146809f05d9099687790e9088643b2034c20d00d200a212fc015018a201a050c0a107460adc189421b874604520f2c5390e5907365c883c1157d06460c88304836f16f475140858a9202120c7d36524d60a0c36b853a823f189c2fb4085957e153c5d7407fa1fe26c481f405b83b2047c22b402b802a016c0428265005601fc0c781b7039a1a7470c81db105107362e793350d1e1b8c13341b780560fd412f418f80560fc403f800c829701bc0c786af02950086010849b0a5d063e81e89b121f9052e88089b1208104e661a82e680ff0054015808508421944327805b04ca121c03f8c3502720e6203fd0ab00fa1a742e783f703b601fa09cc05b010a00ac210864f079a0054132848701d50346374800c8057016c0428265002a10840c782cd0e6a034401586b90dd204e40e682490b4d04e602d808504ca063c21082cd01a20c5c015c05b04760214132818f07220e4c0db8421059a034409c846f03820bd40a186130566128c6718eb513c200ac0f24139810a016c0c78eeb04ca0e441c981b708420b3406887350c260d84377854509024be44f382a1021200d41de813910ba052c87a8627243a086c5b242a1876614ac15041b78e6a4b141a186890e3202b441081b70ad6043c160418f84be0cb4098818f04be0cb4006425f802a097c17d81c10aca092409880c10002003496d82ec85f7097c042842105f61a1418bc5cf002a0924240927519064b6c14a846d012a358a17dc00d04bf0214210805b04ca0054328864f04be0e6496982fb01821ba478d851b05fb043c14a425f8c3a186c2f4825e85f7193c328838d25a602b40608171186e0a52150c0010239099e2d586610916159c0e48e02849713f46dd4245862e3f52101c5cf09ed04765c5885d174102b642282a2810b0bec08e85cf010a13dc37486dd0dc6173c02d801507261ae43408425000202b41e78dd0810b0bec08e8085040609ac02d4085810a2f1408e4085823a1a2436e86e305f6016c1e6838d10de0212101c3d1069a0b7a08ec351023a06820d8c60305d90686039856e823b0d4402d856f0d3a1a6c9bd8425072204740d88143034e09ac2ff81a12562491429341b1823a00041a8805b0ade1a7434d937b084a0b341c9839105f62db40d882f50ad210c42c2855b05fa0cdc031824b064106c60008b6d023a0d4402d856f0d3a4dec212839105f608ec24082450932118c20980b303620304655815d009d06c65b6809d19a63d0c19a81b0823b00041a8805b26f61094166839307220bec11d84ad0aca15ac24080c104061264231824b023a06c6150809d0362099c213435185f60032190cf351efe0c847b5431f99560512170cfd905c240d217dc05b054b005430d861d0c9e09ac21287371166109415293a705a50a8e32b873282a7054c87d42a185463c3a148c0c1008e10ba0a9c9b12075016e003805a81a3193c14883f880b7054c02d82cd0dba1ae435d85cf0d5a005421280ad079a0f4c02286110ee630b44d78dd71b7636d468c8317178102b62bd843680db3f44577405b800e016c0a9856f0d361cd40648e09072a1a74166937d084a01b40e082f5086208040a1801b00c60a8421a8eb5066e0fa457b406d80b6054c2b7869d020e054c2b7869b0e6a0324704822a80b7054c39a8eeb0dde054c2b7869d059a15ac2af805b015a12244e6405b8ad603440a9873501920e5443784810ade1a6c704869d059a1094231805b0c2a0bea02dc06d2396016a16ac3bd0ff103460a9801501a10b3e163839a82a7054c1cf42718d4e138a042c131010906be19c827a82a7054c92c83cd0262003437486dd0e760b7c0038425010a0f5c1a6860682a70f34328864f000e109416a8007084a1c043278471079a00541cd81af0286186c30e825f0c560a7c18f8e510a7a054c27441af8736001c212862303960724327865108e2496400a861b0c3a097c14f82c70bce4a549ae877708820b3c89d822b035e09c2199c57b0a590cb623c881a8653217c2258822864f15c42ba857717dd0c963c2869309c505160238144810709bc13480830647090411c4253884609ba076c25304c203b47a9431b8cf601ba12fc3d104bd075630d825680ab075402a4315896a214a185ce110c910c268f783c8860f005421542e58d4a)) (q (ReplayFast.packedGroup 6 0x92c32641878496061a1d2c24b07490bce12582f284eb092c13a41d58496075212bc24b04ad0e8e12587148713092c2be4375849615ea1b8c24b0a790bbe12582ee86df092c252436b8496127a183c24b0921045e12581168417092c10541df8496077a0eec24b03b9075e12581d682d305a424b8e9c85cf442c18342df84960b7a0f8c1f105e2189406682e707b5058678a81611fc90d961258838845708ec003822a86af0dbc97a434b80023f6219ac0230c3d05ee125817a865b02bc55542bf8a9e0d5a13ec27d06ea0afc63342bd8c6236a20fcc1f90729092e12582bc84c71ac41318a508567093c33b41a98352026c2998d8b027a023c2d582b2851717e4145432986960f1a12cc7c509aa100c008801304b10b9602484dd080616646fc829085b315ac2b1891e81c339d428291fd0f62141c1c487090e22025c04c81c901c20eb2152c04b18910a4612582908043004c0104287849610b210dc6a50435097e23e80ac84a7011c1b5421783ee0b62070c01501c106762e7819c840f1a2484d417b880a0a0202ac0550729052e06c8306827b362c29985ab011e12a460f8116815b008c641409d80f648d2042c0411d4d01162318150805b11f4016802b0c361cdc00a82a5008a1b741b282410685011623e802d00561cdc134864f029608a40569042805b094c04e8e2f08f220f4273864f08e2108c6bb85830c36005430e8217008a1cdc1148287190e091c09e84ad04760004016833500020ca4042409d9aee05ec30e813d0c361cdc00a864f04ae0004123809d0a8e090411286d10c160a5204ec439067201bc04e86af084d04f6125813c82f7011410b8d76827b193c30d847d002a187412380c10ad621ec655873702f600ac12f8047027a0a441968d7b0b4a0dc43338d7d074613a4172819d040d0e8e23e802b19a2410c03780010bb5097e23e80c10ad621ec655861d0c361cdc00a84f3227613ac1b2837104bd05ee23e80c100920e8c41c817b0ad6005407582e509ba4e520bdc47d00920e8c41c82090182186c00a861d0ad61cdc1038229033a10740bd43a388fa082404a809925ba030409a81250c36005430e82470ad621ec65587370392069419685a5252a12ac276819d0dba215c19a826886e31cdc00a86cf024a09043aa826c865b00541b28370805b1be48888f7922323c44016903a80a700a4029859f15b60cb217bc44f05ed0e7626085ba8727031c6fd820a871f06ac187438ba46a00aa125c0011aea092a09cc139094d0e1e348848086e70154137407b83b6276c03d83730c820dfe06b839e86e73bac410407b83b60dcc10b80450dc21b9c120856b0c8201541bf8d89067e21841199343243601ea1bfc9db073d0dce1b992bf06e60df6320802486e71b9c320837303fa01ea1b9c6e70c820f9403d42bb88720aea032c06509aa0f8a1b8c6ef032f18040cb436d8d3e0c0a099c163099204ca0bcc5110e4a05e21b3c3e706ce0db43b1436780de0e1c5c543539ad60faa126c70904990d4636886f0803b0e6400e839e868709a400343358e020e62190c7190e42032c16f8dfa804717440118320865b142c28387090e2215042bc41af8002020209bc0b51591035e02a85cb04d5008e32081db00461b9c2e7808b93b601ee196805507620e7a011c137263e04dc0fe83cd004617442e7859901163bac6c493590e820774003869d01ae01ea045c1370b9e174401183cd03fa4c9c045838d000e16640008473084a035c20d83f31d2e47f490f921b0bfa13cc0d7408b8736022c02a41378b9e076c09b832d87a24dec1cc41378c82076c30e85cf00aa0e7c42383948047008c19685a1066a008c09b832d03ee06ca0edc641062d008e09b92d3065a173c2d080fd017202dc18b8023085201cc2b781db0e1e1c5c37741db81fa015430683a480470cb407e8317038204dc96985d10b9e16842ce84f3103a008c0ed817d02ee01cc254856f0739076e05b80b9090a0e9209bc32d0ba2173c2d08599038215ac0ed80a70356068c07e80b9016e04dc1d283170b3e01546fc85e283b70cb42cd81db01b228dc14a41db8ac60cb42b583431ab6173c0e0859d251e076c0fb84a50205076e38e81db26f614221a1c32d03ee16840e9833302050cd66b783338cd2001a196c5d1064300ac2e786c30c3a00320a5c317000e08ec25686c30002052a15dc3a705750c5e1378024860b085c022820d10910bee22e84bc814706ac05142f5871e31b2173cd670fa21dbc3ff8df701e10b160038024856f180c67a42b1822e124a13cc559092e1ef42c387112405097e24882d30955086e20c850a832b3d0c770825b1ef5057e8e683c703a201f206bc0d70f85030e0248ea080ab008c02a80c308fa00540af819503ee397c1c882490435065602a80230e4639ec061847d002a057c1c88131239611f412483911ade09ac93c82391cb20ada0afc0f701fe17f40cf81df032a09aa061c86300ab015423e815f0492097c0fe838d0185097e0af80550732097c0fb82b108fa35bc4c5826b036629cc1a686e70dc20cca12fc0231cf6057c1cc82b10f4a015414a415f80aa12fa091c1dd069a215a02ac0150046011c07b80ff0bfa01540eb80b702ae276c1cc41158d5e2fe2035c41700d5019626a84028047008c99580648187486c10d4023842a01941c8806f0046) (q (ReplayFast.packedGroup 6 0x4248ff8263052e0a6620e8cee852f00fc20e8109191e205c3cd92a923fe34d2131c109035247fc14b803f084631520d4c053007e340c20e8e890146108c63540a38aea15c40b182d702b5014e02984ad0351014e13180ff01ee077c01f8049002a100c1da80a308e611ec2cd80b7033e0c9c21e805283530e0c131803f021215dc2b88c8f101e1d2c401928b053213740d44263807e108c1318109052e096624184b304b10a5e20e803e84c700fc21182630e96107414b92ef18d50a5e01f82630e960a6426e80490806167493d866d083a0214084815b1d1e3a242ba857123d234d435782970f32205429184c305532da47414299807e108c2ba8c5f1d664e4c20e8e7c84c702141318eb91a820aa471c426390821e4c01f84230092021408484dd080610742dc859d24f619b414c8263052e3b4474786af04b62942131c03f0092137420185b9083a04246a68d350d5e098c1598a511a4e344411d82e4853331ac62a91ff09862da46324297855239048e585911bd100fe01f80850de506a623d847317d5061604d8099052d00fe01f81ac821b341c04ec44519e500fe086803f071e027409fc033007a30a204ec109098e027464987db10260a646148109098e00f404e8c6a824315dc2ba85710a4a203c409874b0fb60612086c03f008204840d5810d027d04860908109098e108467791ff1a05048608484c7007e03f400a8041010a048401e9291013a3b4475984451d3e06a4185403f8122326c0488c7f0122042401f84c7013a32ca1d8c5770ae20c9c24b8bea86ef15dc2ba85dc84ef11342298e5484b315dc2ba82590fce09dc1d88e8884ef15d42b886af23d2148c9178e7c84b315d42b8875110264a2c29186af1d6504561308dc0812302440428109022a39b420e84231d1e3b4463891e90b7a1abc3a5884114a2096c6a94115812204242bb8575022a09dc73384231d1231ac02884090fce1d44409844d1d3e0a6412c84ad0966130c9858eb30f8a3b0a12cd28b1d66096422a8ec2853315d42b88d03261e47ea13bc41d1ccd045608a841d0122113472a93830532366a08ac10901221abc2ba8571022a393c13b8523101e200c226928b1cee39f412c84551d0509de08484b3098639f47418259089a39da08ac6af0b8615d42b891e90bb21f9c3a588131082148c22685f1095a132c25984c304760454211864119d2398413b9288822b109408a825b18be1ee461441159a76351c12c8d408123042401c8115010a114c7684085810a085c04882f98c060cd4111c5770ae211f42388479016627b2048c091044606de2238e35054e34ea08ac4c7013902462e88085021215dc2b8841d01220be4301887d0002194423884791bb200542058114812310742bb85730aea15c41bb8ca11d12024435783b30a46203c40887e110b210cc2c981b6876712b42658e1719dd0dde21185770aea0ddc8f483b18812014463543778fce1f943a588130fde210496c8377070700046ec43778bb216f42e885750ae21abc29185ed095a132c31f8e171906333a17cc5750ae23a7c73b86af23d21f9c4098523095a132c70b8cf2852f366c96c8e548447021464d81090aee399c357822308f611bc0e0802b0d8602d456942238ae2088c01586c30166280a111c5770ae211cc19383f117f1085e0008c8a830b19f420441518c9e49d204ec5750ae2027209ad20923d102760c28c92810b02740a8847301090276042809d026a06b60008dc0826b021408485770ae615c423d847300f62fcc5f58001024a134c1da8cd4810b000410b80c1038206b40928563026a3a9c0428dd31b8200ac0238c3d1bb2134438f8222842f11e423e80c108e2085a111c6c71a35085e2bb85730ae205440928bf2835b1c0c2b981bd03861bf42b889ff05d6305a0adc5770aea471a084c0011bc103be30e861b074d01b653f931d15ad01ae084806b00da03bc1de8af681df289c0f6847d165213ec2398b1880db085c03580ef021201b423d815b0c82000430c8223035a11cc0ad8d670c4a2fa45f5851714e1088e39a869d0d9200940ee8361052d085e03581090c820f5417c406d88f611f45b3806b0c8204241ea80ef1d2600d434e806d0add06b61bb8383148d056e0fa81ed14fd01b634086870b6e009435c8275072a082c368822d00d9042603580ef0212056c4f18641202e06b431a822507aa1e1476a41f3842e34e20d6c225035a1ae418241ad84423d520bec1f70cd203f40d6415b8c820dca084c10908fa2d9c0358a3903da13ec2398b5e821301ac1de8b46820703540218047020501ae4ed80ef16aa2e2c0358ac7028629841e1834a80d701ac23d8bd280d707dc06c86410212056c72f80b9016e085c111806a82131604084415b88fa2f5406c86190c82299c0f7858103ee0004239802517960e54312815b16a2075c0be81f2875f311c0288df28497089417340f5909e00c407a413d849604f202ac24b00a90ca612583288353092c0d440e184960382086c24b0219014e125805281ab092c06a437384960dca1c9c24b0725028e12580a280cb092c03240a18496028215dc24b0575057e125815e8563092c15841238496048a0d6c24b0359094e125825282ff092c0bf404f8496013a189c24b062509de1258276842f092c10b43ad849620a2075c24b01d50b4e12582d2874f) (ReplayFast.packedGroup 6 0x4d43a587d7024216fc08083fc82430214090413d810a014409f81350e961f5c01f84ad09ae0ff42df81219a0631ac1558ec2821b00fc09e800e810b0e0c02891e90e961f5c0428003001e00fc0868cf91a820a1408ac4c11ac23ab2086c05123d21d2c3eb8085007e043425684df050a330a086c085021a003c02093751985043601f805123d21d2c3eb8085050a13046ea8cfd01da1ba4222800f25563b22042c0510992014c6a680510992014c2e6828502421f5c0b2874b1c420ddc28a8d8280a302140078e6723d21f943f7818500a2358c6274051810a003c73391e90006396c0868b6919d21fac3b28051022a1e2a086c085007e000c72d800f1cc2043462782ab19d204f60239384821b021473391e9001e1f943f781851ac503b60078cf3027a33f2073c00f027a2da40864085884600fc2e98003001e47748d684ad09b633e40518c5e8007000c007803f01ce12b425784b5010a47746b08e6081cf000c07388050fc603b407388050fc6108c09a40eda3d2399a073c0030aee15cc2ba91cf0212123c2468009020a163432a840f0fd61f9c3ab8813007e15d42b8852301ce03b46748cdb1a06108c35b8c2919c226743cf833b0273087c66440ed807e139c6f791bf0216367a073c00f028a0216007803f0b1e33a2001c5770ae615d42588085091e12340018138810b15dc2ba88050ea21f8c3ed84070812162433e400f81ce06340428217001e00e42bb85730aea12c4076848f091a04e6004858b05861022076c00f031a021407384b1042e00e42bb8575100a1d443f187db0d2a101a073c18d010a00fc0ad813901ce16140b480ed001e33e426480531d65063601f815b0272039c2c28169001e085c374818d08a63ae20c6c03f02721ba4076800f042e06342298d06831b00fc09c86e90842003c10b923108a631c2042c03f02b604e4073858502d203b410b800f007233bc73e84c9010a3a220b4c533011e0ac209cc13902b5040626484c119f9039e2b98571031a040456f857717e6085c23980e68203085c05a8217001e15c40c684530aee2b442ba8add020203b41fd803f02b61ba420885331a0e3a3c98d80531da104060c68217020211f423885770ae22b4405889ec820300fc0b482b70201063607681b5007e1ba4076800f042e15cc2b8856308a6341c2b584c9180505a60078217088e114474d40ed81da056e00781b7042d055639c92e3028503b607681398272040203ac2790e1201d209cc2f9042d03b6076803f25f600fc007821708a61ba410b800f00723ae47028ed1021212c496b809081db003c10b803f0aea15c48df8d9f021603b497d86e91736004409c846308de13c45fe845309623ae209cc1e5087a47bc30b40ed807e46fc6cf810b1736004407681391eba0406007821708a6114476440ed8ae615d42b8936501da118c2378100821700fc2bb85730aea15c427284df26ca47f4145410189e2302a076c5770ae615d48fe8bec81cf02c44ff40758e0e05a2007c03f001e056c3748e6d042e003c0d480e701da042c0ad8411007e09dc0aa869d0ad6085c00781a901da04040ad85730ae201d42b18c0280eb085c00781a919d204040ad85730ae201d460c851f1519056e00780e70216005410b81a901da00fc7308bfb2466086c32e844b1caa4b6c12c410b8202085c08582230901042e0d4800f0ae204042bb8ce90c8229d40b18c4e8203085c0d4800f038203b667480ed08de11ec2bb80b50166269a076c5770ae203b4568818d1c5503b62398571016a02cc4d540e7842e15d42b880e701da2b741938473016227e2076c5770aea11ec2378acf016227aa073c5770ae615d407380ed08de15745f640ed8ae615d42b885631815039e00781a901ce398203ac03f096a396c299827704c5003e0d4800f00ea039e2a281b480eb06a40078075083a039c076803f0dd224744d940ed8ae615d42b88125038204042838c0a81cf00fc8c9801309c2158c5e440758002374a007c03f0846107414b800f095a138426d80751852315462f9213026901d603a80a300f348c473e40758ae615c46778cfd02b6042c3f3400f842e107421185771db6003c6148cef1a06330c0ad805104b617042ec87eb0e960ebc3b2884101ce01e42f8851f066d003e20e8217053a003c03a82a71c6101d60ad87eb0eca01440b1878b00ea03b412d8dd8801f00fc5a78013001e10742b88d4d1a6a028c18a815b00a2058c2628d410fd6351c5e487ab0eca1b9429a866d00f208ec12782f31a210aae26280a2853b108c617829d18790a5e10b841d08463b6c14b818d18960634718816302b601443f587650b8d0a5e2bb8c2919de340c661825b015e0eba145cc0b08de2fb20d4c1a9042d098e3748e6c84b311547364205a3ba393a0d4c1a9007e081472a82591cda088c15b4259855634ba102c03f089a112c73686e91cc106a68ee803e826b47a40ad8c6a821720942ab41098cb6042c24a40918b7e0ff2042c5bf253e473a029c1351a1500fe01f809100a631fc04284231845021604880531966096c0488053007e32cc08480851972170c20e86af194229448f3815a80a700fc04281090aee012402981a9095a108c201841d0b724b84972930f04b21abc2658d0719f2330c677813d040a00c412d91a30bb201446798675051506a601f81a900a6)))) (q (q (ReplayFast.packedGroup 6 0x9bc114805d084208e419185a50bca1b3c3d3404f8c9e17ea022c0450016070415e4045808a013c0288eff24190146022800f009e1cdc321803b015600540e0802d047a0894075881a809f003c022800b0de6012e0398303001901162b585630016070402287370e6a12040b68411009d0116005803b03820af42b5800f002a0114370804b0156187430d82d31035013e0e0881a80971b0c0064045801600ec0e082bd0ad6158c007824d0dda2abc92a8eff07121204181816d0822410c0b7403d83963cec165400f8096003c005800d008a00f40da86e70dc2003c969861d0c360054327863a808b0114025c6f31e06003c01e92d303820e6413d821505b21282022c00f0016003401d800b06a600b41c5403f86a600ec0169235001632ac39b92d300e6032c953824310e2110475a800104c9003e0008863007a0d8496981c10ade0b3434d869d07f206842a285630ad6128c00780ad052900f601e91e5097d00f601d800b038200f40258e17005a04ec60d887d0b5100f6005802a80770b1496980588067015c1cf40298d82179411b840d00c10076000825c801f48d40bc91130239002e00580f7016e03f40fb92d3005200ec344800f033e077c00a872704a60e8c00e826c801f00a401d86850d1200cc007800b01ee02dc05c81f725a61fd4189803d07320e7c01f81d702ee00540638727044e0d7a01fc00f272900f600580fd1032009201dc033001e1bca019c02900f6002c07b81f708fa00a400780b701fa4b4c15b8689002a12740928727007a00cc129803a807b107401dc01d062d00ce0fb849d08fa0b7c01986a9151500ce07e8399062d00a6007800b01ee03f405381f708fa4b4c081926d005248d4098831300660b7c10186b9062d00a600780290de500ce000847d06723d640358ba317160ae45c14029802a003c0fb926d001603dc05b80b901fa11f4969802902ae075c0bb86ff0642031c6f6835f06b601a41178305003900a6005800f03ee49b407b80b725a600a439a80c704fa16b2014c0b9169e2e541cc925f06c611cc91c400f801603dc05b80b9038215ac02780150b3e206c0e092d3001603f40d5856b0172005405b80f7009e167c0ab81f70346003c01486df0d0e1a0418b839504ea09ac2db812c8053015412683031035003e07b80fd08fa097c37086e90b2a0924098811900aa08540b786bf25ea00ec1378001019e021c1d08af2801707dc00a802900164b4c21181751c5e477418b824d0ade0dfa005c1c10016003c2b1856b006634e404780d9054211f412f81310dc216546be82fc8067003c00a856b000e03e40be4029a36206cc1998d38801f00043208d3903ee036c04f400b8c8205d2004c00900161a2491a400b88fa00ac005800700120754136400b8012003c211800a801f11f4655864f0012002c0208e3d060200ac1a0400b8c9e09ac13782570c0209d2004c00908fa00ac361400988fa32ac43d80c10c9e1cf400a84230092174403b88270d86065c35e80c9024609ac0fc82fb06c9000e001800b1a99000e005803318d6002400184c902c60212005c0330012002c0b180011879002e0048003099200f42ba85711b8a0242001c0090006003c01f800b1c9e01242118b4f18aa136c03c400b883a06b2004c0030012002c14c8ce88017002c00781a50051002e004800f007e002c04c91dd1a5e366c1478e2a8017002c014c30f001d002e005800f008e00fc2bb857103560054129938501aa107472d8e6108d612bc0aa8bea8017000c102803e8013003c01f80090016011c26f804500a2014c0078047007e137c00a8113108600a2029c00f007e137c330927b0006026c1b5850116d23a0c2218e7680a307ec9664045801e00fc26f811300a201140d291aa80a3003c01f8015022633440238003012a115c01483b100c613041544045801e00fc26f866124f601140238051012e067c05e4051801e00fc26f866124f6000c0eb81590a020a1c69a8da1051e38c2022c113008e4b3400a819f034a1c9c314815903ad002e0048003001e00fc677800b01fe03dc08b847b008a12b40808c5d179214dc28083a4808b11cc1d892c28017003c054800319de003c961800b1a0e011409280c08017000c67792c30012002c19383b1092e130422280ec8017000c677846301390026001800919de10840048d03001230a409f8cf909620144005816719c1002e01f85730aea219c3eb91db1006123c084810519b6267419d8345027100260298009001e011c01f85770ae615d475984b11ac20a1407487d70fc2200c247848d0212002c08285931bfe483c2198d9f0a1a1b6474f40858aea15c46e2828480a315d42b884b100a21492029c0091a9901462b98575101e204c40187db091a162c1fe4009801200ce00184210002371a004c00f007e15cc2ba800918be12c461782850fae200c2478109020a014c62140098b7e00cc02883fd0fae200c004800f007e15cc2ba8d41091e04240828d2100a705146cf810b133900262df803307fa1f643a687d710061c0c2b981bd03861bf42ba825b00023734247848d0012163461d82eb0bdd0146007803f09620452001c5750006014404281350e961f5c0298c5f1d66219c2fa825b1a81014e029810d027a00fc09086e901ce0142029c08500a21324051805318d504860428051027e) (ReplayFast.packedGroup 6 0x12c487d404f94360de456640458c6218b43178787111900fe0b18fe48073013401c86e1002a1f7c373805f008a193c211824101d60094016881a807300e432a847d0dd2001406086e70c9e0c1c0a6800121b2439c7b685db0b9100e623e86e9000a03041fc85d7000218fc87190d921ce3db42ed84c700721fc200ec04f19ae072494a803f00be005434680c50039013e2b281c1009e11bc02f830f1cf610ec08d8cd703924a5400a85650e72017c37583ff0ba900fe00a85650e72017c01f8e1a809f156403a400d839e1804124841d1d8e21f4026805f00c2013c24086650dea074c06f80e325ce082400680630002001411582ad070a3de2031cec70492073c300841d10fa1bd40718d77001b08d409186e30019013e03081cf0c023b1c211806301ae0b7c4ed804e80c7276c432839e80c3108c18b405b883a106c39184ea809b013432086e90dce022c0ed804d80be1ba40688023015a0eb434f869d0d86001430f860302a21b8409886e70902005401586651c5e01940a381d3009a100402d405f88f611e400280ad058101760d8861e80af108c176405180023f5a025c39b004900a607784ba8033117c11d822b0e82005400c86b90052173c1ba83a70e260a2472640298e820f940fe92b9005100663a083e503fa4ae400c8029818212fa00cc23b045600643a086bd1b123bac014401b8662029200cc74107ca071c11d822b009608cc11885a30032006c14083a8809708ec115874107ca071c06e804b046e006c1d48ae7054649e2025c22b0e821b44120404997620142020c69306e100fe1ff86ea807b1e8c87f400988fa0024060403b910a13147ed402193b6008434386410079008601081c703920e9401d84be807b447c230403b804207240e3825f074a0a52010c47d0cc600f401d86e30dba097c010817f0ce62fc201dc03b0cc600f400085ad0c1e00fc07b80f2807f0284188403b8cc600f42d684bf009203dc01d8310807b052c06c821c80770d1c10882ef07ba0282010c2110c66036c15d401d8e7227a2007ca1b141a0dec505400b818200160e092d3002a003c0028009000e00941ca839f0d721cd434486870d02007400581dd04161b340108e97045a0b9a010c107045616b425f822d272d002e9698005000e00941cf800f0012002c00a84bb03820e1a00ed2d3000a001c012839f001e0024005801509760704368838704e9002600786dd0dc61ba4002801525a600240da91bd003a0e541cf833f103e1a2414487851086015c5e18d9f26b9007600282c4801300140038025000a003c2e786e325a60e541cf881f0012187a002c00f0042173c374800b002a00140da91bd052a181400e8663237e0444107819d053e0a942f0802b06b900760108605001e1b743718015266e043c141801d03ba19142a5401d8c0a173c38c865d0496083a002c00f0042173c0058015038200140238ea7003a21ec6558291017e07640ae803b0a061c64195846d0c36120200ec00f000a00840058047052202fc01d834f003900ee16f802d0a9500761aa8268800b000400780210b9e1b7400581c1007e001493a82df067e0074655848100960c5a00ec6a9069200ec2984005807e001401e800f0042173c36e86e300164b4c43d92750646007413a8268807f00f433380010042002c9698009005a32ac91a801d0042186c016800f0dd24e542e7801503820a7c3478ded10f2198432f803b04a2054a002c03d001e0084374803f000a4b74020403f807a003c01085cf008e06ec01f40418b9e001493a82c8807f003c00592d3007e00761cc925f003900fe344831e807b003c01085cf0dba1b8c00a92d32672165c3028325266e198c107822504e247aa010c00f25a6070401e8689007e000401085310faa01741de861921e500860078061097e16b401e8689002a4b4c0108041055e497c61a805f062d010601e8061002a008497b800f0b5a12fc344868500824b4c1cc91fd186a334402f800500c60b4499b406381324e5c1108c6680c30104063405d94f6066402cc5170a422f72029d0d3207e0c747f2400380061de2028c0030f1100fe01f83ea807b0144020803d00a602640da40538022000400789b30526026c5a782f7097100f62d6803d0082003c00a82830b46166c1c98b94807b010401f800f25a6199c1a8926d097e026439a8b95050200f494d925f055d0146005831f097d010625f803f001e1b9436f81dd00164b4c02780411af616b2027c26f04d609d42f9404b8f7e10841ef4045868609b201fc4bf0016070415e92a30b5900ee1708319048a3f02007c001007e012c0d5800f1c5e12fa007c03f009606ac022805100a601642d5804f0b56012c088803f034e0114007803b0cce0bfc0bd887304dd01660d5856b1afa199c48e80f300af199c2a587a480a70bf425f405180a200fc02581a7035615ac022800f0076014c02b933704de0dbc0ec82ef0529015e8fe91ca80a7014401f804b0ad601142d586cb0d4219bc02986670a960a02029d1fd2631014601f804b0356158c022928f05b216ac99b804f84fe0a52025c00f035d00fe025804f007e06d2027c04b001e002c02292d313ce0202025c04b23ca002c02292d3009e279c02884230519014601d800f04dd012e027800f0016012a027c045001e00ec0e0804f0e6e194c01680ab04d2)) (q (ReplayFast.packedGroup 6 0x423e801700422174002855315c6148450c402188fa003c00d800108f62a4c5d98c1d077a14641ec8c110fa21e0c002847b13b611f44cc801b17660ef454981ed07de2b8405a8037004e147c0c98c170a8a00440b59306802f003c239801b0002276c022847b004200b46c987cf10961864034908300ca191c3108bf916c217ac58e801707324392016c0210036276c23d800500530ef40e64021801e11cc00d800113b6011442e80290aa600140108309032100860fa84fb141e1484569400f803600044ed847b000a0da400783590782003a009c01300d9006e4ed847b004229ac002801b08fa2f8c00080450c323f9423d89db004211f45f18619000a04dc0008045061e3df2010c9db005a11f45368005141a00842fb402d93b600b40028ab908fa2e4c2fb862508e62e22016c02d006a1cd428e8031019100d64ed847d007a00b40f7800113b611ec29081c500b211cc9208bcd17c2189430c8474805b276c23e80350732472401e8001005900f62908be6806b276c320851d00620154361403193b611f43448005002201ac08f8ac6805b0114049402188e60082015c005061d00a600e8545007900863128a64803b19040168021008a218c0158063003a0114320802880570074010841d008a11ec32086ad22d60e6c61a80291665007623e802b003a1904016c02106e5007630c801c805708ac20e802b005a01f40e480211b121b0c11d8641041a01bc0ac81d9131607cc061402d805619b411d8641009500ae23d847d005618643ea402b80423bac022802e804300040ed91dd0ba61074022847b0c820014010802b0802136c344802d23fa141c1cd898b04d6226c070402d88fa1f54298861900a500ae2e98045235a12fa014c0751e5d007e01f8f1480372b240938b908033023400c823f011a180c2388334803347bc00f400f8636003c1c0804e802706e4094812b157d00460028ad9002227d40578001028604bc0244011800a2a0400c801300222f52009c01917462a0441d83810025006623d801917aa07f403582b51d2600d49ac82f5003a057c5df8001043204bc0a18fce80332b6423d8c0513ca2e8a009c01d26b23022008c3791745000e002801100be000c01585d1005a100c044826b002a193c01487528023017c001802b0ba200b420187370022004c23e80c1071a193c151817105b5000e02f8041000218fc003802b083a0064001911520763c4488180310b82422c05980091ef100660038045000208ac00d80190735006e1a281d5001200142ef819500362692020c6510dc2187430d801502a20104167405f801a00aa02dc6d10321010630e861b008100ee442803b21f500f605d82f700790076517801d16520014555812900b626f40a18001065a01260608f34803b007459d8049145e0fd471f4049945e018c6b9801d800600740e08aaa803b159402d9327162a0f144de8a2f03d602c402f801d08de2cdc5988b1f02e6053c0668049077e2bf202dc05b13b62c5202dc37d00020d8423d8b3b00062172015c02b008b076c4ed805b008a1904019c0d70065016e3208055008b097c01086dd07561ba4002864108fa11cc006824905be0adc212806700b64d0c022841b09fe321a02dc64108fa1ba40988249002a016c6b781fe80b711cc23e82df0c82003421280670dba1ba4190827513b604c4010839900b60d3435487b704cd016e320847d001a109436e86e9064209d423989db04920014101839923fa016a022c33d030d000e002854500e201dc2aa8003070a2c9c0228b13078201ec4dd80b1018200047b7404580ee01c40018545070a1554593807b137602c45168afb00f24d9458583b915f61b3c03c853f0102018c1c0816b024e0ba40c9877f0f761b3c29f81d126ca2c2c643818315f62394060818f010a19c40a48685142626cc58282b725d24b6c0ce804526b90216367873b0ddd0206367882080f31b3c03c407b8d9e28b457d8127078601ec03cc821145a01e4031407b88fa2cec30c80b5145a078c3678183190e063c9b2853f161605ac0c987810f520604139835715d501e624b8636800701dc2a7855500be28ac59281e308f221bc00e847b166e2c44596846f13720bc41e2814f163602c406689df0316000a02fc05f037d01de03885451552281c54d846f08f64c9c23c8aa113422a7c555837903e101c62a285810aa61a8c33586cf00e2081c75b40718d9e230c038847d0c361cdc30e8001055a03040a88247058e0e6c0f08f6c80e3281c03886cf0a2e2a9424b853f190e11cc07d40719556184c50389a100020ab43c6807115422a641868497072e10449b280e480eb36cc13082551df5006600c83948037006c890407387220db2037c1d1065101a60008a7c80cb0b742bf406380c62cf403282010e36018c59e8479167e11ec4df81c10c322ab40008b3900de189406682bf0dee19e2032c063167a07045568b17255a2c5c0318b3d0382019459f8069137e18244ef806f88de2c82034c06308f62cf2032c06308f22cf2031c005155a154c0318b3f000a2ab403489bf00ca4bb2034c063167e00145568069106a1ff2034c7d30f2e276c58b4063800a2ab4032847d137e00145568553015e00040f4806901e21da43be8063033501a623e89bf019a11c45904065878601ba031ca3126022ab2030c39d2222) (q (ReplayFast.packedGroup 4 0x4c9a380130312006a006d03f00563df415390f28013096c07a40038012000c00780050036000400b802300b9000e0068003053500360008009009a0034002801500c200ec08980110086050200ac009002a0074006800b009a000c1b38018802b00240068023001601340018cb50362005200ec0032389005600a83a6801f003c068401b801e030200bc0090019004e2e682130265002e007800a801311c4004801100060b141a180ab0c9e000c8e280390452497a004c011000e004c00080088027000c13486510c9e180c8b68ce30d9e08a404140098022002402b401180060094001826e801f004c008801b0002276c022847b000a003c3798545002e2e9417180730f21005e02d802e802700444ed8641000a007400b80130002011423d847d00a2024c1f7401d800a0c3c0008045003a4a144ed80110c82005e01980548027004400d8001008a21742a286f28023006c00089db08f611f400b8689000a079c010801310ba034c2a9801100d62aec30c862705a9004e00b80050d12050c00d89db08f6004a010c9db08f6005c00286890286006c0108013802600a41a54021802e0014344801b000200841de8379174a0d642a88a108043005c00286890286006c00080450c8211f40108ac1141618640b0402187820d6200bc00f0036) (ReplayFast.packedGroup 2 0x10006002c30984be8007000c00384bf000a011c9a685ac800f0024003800d1e2900267f2903f001e004c003903f22363c5400480108027001c00f4011883a4412003c4231fca43fc264800704763f941fd903f00fe003e19790f2801b43fc81f800d1fca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33609 : (runProg 6 (evenMask 217) (s33609,get4 s33609 0) p33609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33609 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3688,Z7133,(R u1 Z3 1)⟩,⟨(R u79 Z794 79),Z4898,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1753 100),Z5841,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2731 113),(R Z6440 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u100 Z174 100),Z4006,(R Z7268 u82 82),(R u100 Z174 100)⟩,⟨(R Z1072 u86 86),(R Z5039 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6036 u82 82),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u126 Z2992 126),Z6586,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u104 Z397 104),Z4350,(R Z7530 u88 88),(R u104 Z397 104)⟩,⟨Z1277,Z5236,Z1277,Z1277⟩,⟨Z2230,(R Z6158 u116 116),Z2230,Z2230⟩,⟨(R u63 Z3241 63),Z6767,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4716,(R Z7711 u94 94),(R u79 Z658 79)⟩,⟨Z1410,(R Z5521 u90 90),Z1410,Z1410⟩,⟨Z2454,(R Z6282 u116 116),Z2454,Z2454⟩,⟨Z3455,(R Z6960 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R Z7190 u82 82),(R u65 Z28 65)⟩,⟨Z948,(R Z4924 u76 76),Z948,Z948⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5954,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2806,(R Z6483 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z237 65),(R Z4063 u76 76),(R Z7343 u94 94),(R u65 Z237 65)⟩,⟨(R u22 Z1090 22),Z5065,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2125,Z6067,Z2125,Z2125⟩,⟨(R u127 Z3056 127),(R Z6620 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,Z4428,Z7577,Z459⟩,⟨Z1298,Z5290,Z1298,Z1298⟩,⟨(R u44 Z2261 44),(R Z6183 u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3261 127),(R Z6815 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z704,Z4751,Z7806,Z704⟩,⟨Z1452,(R Z5568 u90 90),Z1452,Z1452⟩,⟨(R u113 Z2529 113),Z6315,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3505,(R Z6991 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R (R Z7214 u82 82) u88 88),(R u65 Z62 65)⟩,⟨Z973,(R Z4964 u76 76),Z973,Z973⟩,⟨Z1923,Z5978,Z1923,Z1923⟩,⟨Z2860,(R (R Z6523 u94 94) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4116 u76 76),(R (R Z7441 u94 94) u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨Z1171,(R Z5112 u90 90),Z1171,Z1171⟩,⟨(R u44 Z2147 44),(R Z6102 u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3120 u108 108),(R Z6690 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z507 u76 76),Z4526,Z7619,(R Z507 u76 76)⟩,⟨Z1366,(R Z5418 u90 90),Z1366,Z1366⟩,⟨Z2345,(R Z6211 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3297 127),(R Z6902 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4799 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u22 Z1514 22),Z5647,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2545 49),(R Z6363 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3575,(R (R Z7039 u82 82) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R (R Z7239 u82 82) u94 94),(R u65 Z126 65)⟩,⟨Z989,(R Z4996 u76 76),Z989,Z989⟩,⟨(R Z2002 u40 40),Z6008,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2946 113),Z6555,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4212,(R Z7508 u88 88),(R u79 Z343 79)⟩,⟨(R u22 Z1193 22),Z5187,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2179,Z6123,Z2179,Z2179⟩,⟨(R u126 Z3211 126),(R Z6717 u88 88),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨Z579,Z4656,Z7651,Z579⟩,⟨Z1394,Z5484,Z1394,Z1394⟩,⟨Z2381,Z6242,Z2381,Z2381⟩,⟨Z3355,Z6934,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z757 79),Z4852,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5745,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2633 113),(R Z6399 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3642,(R Z7091 u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3704,Z7162,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4906 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1787 u36 36),Z5850,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2739 113),Z6446,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 Z183 100),Z4028,(R Z7281 u82 82),(R u100 Z183 100)⟩,⟨(R u22 Z1078 22),(R Z5044 u76 76),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2096,(R Z6046 u88 88),Z2096,Z2096⟩,⟨(R u126 Z3003 126),(R Z6591 u116 116),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u1 Z415 1),Z4362,(R Z7542 u88 88),(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),Z5251,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2238 u108 108),Z6164,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3249 127),(R Z6782 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,(R Z4734 u76 76),(R (R Z7731 u94 94) u116 116),Z671⟩,⟨Z1414,(R Z5534 u90 90),Z1414,Z1414⟩,⟨(R u49 Z2509 49),Z6288,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3462,Z6974,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R Z7196 u82 82),(R u65 Z34 65)⟩,⟨Z952,(R Z4931 u76 76),Z952,Z952⟩,⟨(R u38 Z1873 38),Z5959,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2826 63),(R Z6494 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z249,(R Z4076 u76 76),(R (R Z7400 u88 88) u94 94),Z249⟩,⟨(R u22 Z1094 22),Z5069,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2134,Z6072,Z2134,Z2134⟩,⟨(R u127 Z3063 127),Z6628,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z472,Z4464,(R Z7586 u94 94),Z472⟩,⟨Z1302,Z5295,Z1302,Z1302⟩,⟨Z2295,(R (R Z6190 u82 82) u94 94),Z2295,Z2295⟩,⟨(R u63 Z3269 63),(R Z6829 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z712,Z4761,Z712,Z712⟩,⟨(R Z1494 u94 94),(R Z5573 u90 90),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2533 113),Z6326,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3531,Z6997,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R Z7218 u82 82),(R u65 Z68 65)⟩,⟨Z977,(R (R Z4973 u76 76) u90 90),Z977,Z977⟩,⟨(R u38 Z1932 38),(R Z5986 u94 94),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2883 u40 40),(R Z6530 u94 94),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4134 u90 90),(R (R Z7490 u88 88) u94 94),(R u15 Z302 15)⟩,⟨(R Z1179 u88 88),Z5144,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2151 44),Z6107,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3140 63),Z6695,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4536,Z7629,(R (R Z511 u76 76) u90 90)⟩,⟨Z1371,(R Z5425 u90 90),Z1371,Z1371⟩,⟨(R u38 Z2350 38),(R Z6220 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3317,(R Z6907 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),Z4806,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5705,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6368 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3613,(R Z7044 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R (R (R Z7245 u82 82) u94 94) u116 116),(R u65 Z130 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5006 u76 76),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u104 Z2009 104),(R Z6018 u116 116),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2955 113),(R Z6560 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z356,Z4244,(R (R Z7512 u88 88) u94 94),Z356⟩,⟨(R u22 Z1197 22),Z5215,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R Z2183 u108 108),Z6131,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3220 126),Z6736,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z586,Z4676,Z7683,Z586⟩,⟨Z1398,Z5492,Z1398,Z1398⟩,⟨(R u126 Z2390 126),(R Z6250 u94 94),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3393,Z6944,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z762 15),Z4857,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1659,Z5817,Z1659,Z1659⟩,⟨(R Z2645 u116 116),(R Z6407 u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3649,(R Z7096 u94 94),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,(R Z7175 u82 82),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4914 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1796 100),Z5857,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2750,Z6456,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z201 1),Z4038,(R Z7292 u82 82),(R u1 Z201 1)⟩,⟨(R u22 Z1082 22),(R Z5049 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2107,Z6052,Z2107,Z2107⟩,⟨Z3018,Z6596,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),(R Z4392 u90 90),(R Z7553 u88 88),(R u65 Z440 65)⟩,⟨Z1290,Z5263,Z1290,Z1290⟩,⟨(R u44 Z2245 44),(R Z6171 u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3253 127),(R Z6802 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,(R Z4740 u76 76),Z7742,Z690⟩,⟨Z1429,(R Z5538 u90 90),Z1429,Z1429⟩,⟨(R u49 Z2517 49),(R Z6296 u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3467,Z6981,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R (R Z7202 u82 82) u88 88),(R u1 Z38 1)⟩,⟨Z964,(R Z4935 u76 76),Z964,Z964⟩,⟨Z1885,(R Z5964 u82 82),Z1885,Z1885⟩,⟨(R u127 Z2841 127),(R Z6499 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4098 u76 76),(R Z7412 u94 94),(R u38 Z262 38)⟩,⟨(R u22 Z1100 22),Z5091,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u44 Z2138 44),(R Z6090 u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3086,(R Z6662 u116 116),Z3086,Z3086⟩⟩,⟨⟨Z481,Z4494,Z7599,Z481⟩,⟨Z1306,Z5300,Z1306,Z1306⟩,⟨Z2319,(R Z6196 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3273 63),(R Z6882 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4770 u90 90),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1501,(R Z5579 u90 90),Z1501,Z1501⟩,⟨(R u113 Z2537 113),Z6346,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3553,Z7007,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R (R Z7224 u82 82) u116 116),(R u1 Z92 1)⟩,⟨Z981,(R (R Z4977 u76 76) u90 90),Z981,Z981⟩,⟨(R u38 Z1942 38),Z5992,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u104 Z2899 104),Z6536,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z318 15),Z4148,(R Z7497 u88 88),(R u15 Z318 15)⟩,⟨(R u22 Z1184 22),Z5168,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2155,Z6112,Z2155,Z2155⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z6703 u116 116),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4544,(R Z7639 u94 94),(R u15 Z531 15)⟩,⟨Z1381,Z5439,Z1381,Z1381⟩,⟨(R u38 Z2359 38),(R Z6226 u82 82),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3324,(R Z6913 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),Z4811,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5733,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6386 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3618,Z7055,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z152,Z3884,(R Z7251 u82 82),Z152⟩,⟨Z1023,(R Z5029 u76 76),Z1023,Z1023⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6023,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2965,Z6566,Z2965,Z2965⟩⟩,⟨⟨(R Z377 u40 40),Z4318,(R (R (R Z7519 u88 88) u94 94) u116 116),(R Z377 u40 40)⟩,⟨Z1202,(R Z5222 u90 90),Z1202,Z1202⟩,⟨Z2187,Z6136,Z2187,Z2187⟩,⟨(R u126 (R Z3227 u94 94) 126),(R Z6751 u82 82),(R u126 (R Z3227 u94 94) 126),(R u126 (R Z3227 u94 94) 126)⟩⟩,⟨⟨(R u15 Z621 15),Z4686,(R Z7691 u94 94),(R u15 Z621 15)⟩,⟨Z1402,Z5503,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6258,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3399,(R Z6949 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z766 15),Z4883,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5826,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2671 u36 36),Z6412,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3671,(R Z7107 u94 94),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R Z7186 u82 82),(R u65 Z24 65)⟩,⟨Z922,(R Z4918 u76 76),Z922,Z922⟩,⟨Z1808,Z5864,Z1808,Z1808⟩,⟨(R u38 (R u22 Z2769 22) 38),Z6470,(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4052 u76 76),(R Z7312 u88 88),(R u65 Z226 65)⟩,⟨(R u22 Z1086 22),Z5058,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2112,Z6062,Z2112,Z2112⟩,⟨(R u127 Z3045 127),Z6608,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4414 u90 90),(R Z7563 u88 88),(R u65 Z449 65)⟩,⟨Z1294,Z5285,Z1294,Z1294⟩,⟨(R u44 Z2252 44),(R (R Z6178 u82 82) u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3257 127),Z6809,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z695,(R Z4746 u76 76),Z7758,Z695⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5561 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2525 113),Z6310,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3495,(R Z6986 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R (R Z7207 u82 82) u88 88),(R u1 Z42 1)⟩,⟨Z969,(R Z4959 u76 76),Z969,Z969⟩,⟨(R Z1918 u102 102),Z5972,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2850 127),(R Z6511 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z284,(R Z4108 u76 76),Z7432,Z284⟩,⟨Z1153,(R Z5104 u90 90),Z1153,Z1153⟩,⟨Z2142,Z6095,Z2142,Z2142⟩,⟨Z3101,Z6667,Z3101,Z3101⟩⟩,⟨⟨Z485,Z4504,Z7606,Z485⟩,⟨Z1314,Z5305,Z1314,Z1314⟩,⟨Z2330,(R Z6202 u82 82),Z2330,Z2330⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6893,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4779,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1506,Z5601,Z1506,Z1506⟩,⟨Z2541,(R Z6356 u88 88),Z2541,Z2541⟩,⟨Z3564,Z7025,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3843,(R (R Z7235 u82 82) u116 116),(R u65 Z115 65)⟩,⟨Z985,(R Z4987 u76 76),Z985,Z985⟩,⟨(R (R u38 Z1950 38) u40 40),Z5998,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u49 Z2921 49),Z6546,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4180,(R Z7502 u88 88),(R u79 Z334 79)⟩,⟨Z1188,Z5175,Z1188,Z1188⟩,⟨Z2169,Z6118,Z2169,Z2169⟩,⟨(R u127 Z3165 127),Z6710,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4636,Z7644,(R u79 Z556 79)⟩,⟨Z1389,Z5460,Z1389,Z1389⟩,⟨Z2375,(R Z6232 u82 82),Z2375,Z2375⟩,⟨Z3335,(R Z6918 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z751 79),(R Z4823 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1628,Z5739,Z1628,Z1628⟩,⟨(R u49 Z2597 49),(R (R Z6391 u88 88) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3633,(R (R Z7084 u88 88) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3990,(R Z7256 u82 82),(R Z165 u36 36)⟩,⟨Z1064,(R Z5034 u76 76),Z1064,Z1064⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6030,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R Z2986 u62 62),Z6572,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u104 Z386 104),Z4338,(R Z7525 u88 88),(R u104 Z386 104)⟩,⟨Z1259,(R Z5229 u90 90),Z1259,Z1259⟩,⟨(R u44 Z2193 44),Z6147,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3233 63),(R (R Z6761 u82 82) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4704,(R Z7697 u94 94),(R u79 Z646 79)⟩,⟨Z1406,(R Z5514 u90 90),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6270,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3434,(R Z6955 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z787 79),Z4890,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5833,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z6426,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3682,(R Z7122 u94 94),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,Z7136,(R u1 Z5 1)⟩,⟨(R Z810 u76 76),Z4899,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1763 u102 102),Z5843,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2732 113),Z6442,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u100 Z177 100),Z4008,(R (R Z7269 u82 82) u116 116),(R u100 Z177 100)⟩,⟨(R Z1074 u86 86),(R Z5040 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2083,Z6038,Z2083,Z2083⟩,⟨Z2994,Z6587,Z2994,Z2994⟩⟩,⟨⟨(R Z400 u88 88),Z4354,(R Z7535 u88 88),(R Z400 u88 88)⟩,⟨Z1280,Z5240,Z1280,Z1280⟩,⟨Z2235,(R Z6159 u116 116),Z2235,Z2235⟩,⟨(R u63 Z3244 63),(R Z6768 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4722,(R Z7721 u94 94),(R u79 Z659 79)⟩,⟨Z1411,(R Z5525 u90 90),Z1411,Z1411⟩,⟨(R Z2478 u40 40),(R Z6283 u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3456,Z6970,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R (R Z7191 u82 82) u94 94),(R u65 Z29 65)⟩,⟨Z949,(R Z4926 u76 76),Z949,Z949⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5955,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u63 Z2811 63),(R Z6484 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4064 u76 76),(R (R Z7350 u94 94) u116 116),(R u65 Z238 65)⟩,⟨(R u22 Z1091 22),Z5066,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2130,Z6068,Z2130,Z2130⟩,⟨(R u127 Z3057 127),Z6622,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z460,Z4444,(R Z7578 u94 94),Z460⟩,⟨Z1299,Z5292,Z1299,Z1299⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6184 u82 82),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3262 127),Z6817,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z706,Z4753,Z7813,Z706⟩,⟨Z1490,(R Z5569 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2530 113),Z6316,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3506,Z6992,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R Z7215 u82 82),(R u65 Z63 65)⟩,⟨Z974,(R (R Z4966 u76 76) u90 90),Z974,Z974⟩,⟨(R u38 Z1929 38),Z5979,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2872,(R (R Z6524 u94 94) u116 116),Z2872,Z2872⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4122,(R Z7442 u94 94),(R (R Z298 u86 86) u102 102)⟩,⟨Z1174,(R Z5113 u90 90),Z1174,Z1174⟩,⟨(R u44 Z2148 44),(R Z6103 u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6691 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4528,(R Z7620 u116 116),(R (R Z508 u76 76) u90 90)⟩,⟨Z1367,(R Z5419 u90 90),Z1367,Z1367⟩,⟨Z2347,(R Z6212 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3298 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4800,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u22 Z1517 22),Z5650,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2546 49),(R Z6364 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3578,(R Z7040 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R (R Z7240 u82 82) u94 94),(R u65 Z127 65)⟩,⟨Z990,(R Z5000 u76 76),Z990,Z990⟩,⟨(R u104 Z2004 104),Z6014,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2947 113),Z6556,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4232,(R (R Z7509 u88 88) u116 116),(R u79 Z344 79)⟩,⟨(R u22 Z1194 22),Z5190,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2180,(R Z6126 u94 94),Z2180,Z2180⟩,⟨(R u126 Z3214 126),(R Z6720 u94 94),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u44 Z580 44),Z4660,Z7663,(R u44 Z580 44)⟩,⟨Z1395,Z5486,Z1395,Z1395⟩,⟨(R u126 Z2384 126),Z6244,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3357,(R Z6935 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z759 15),Z4853,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5747,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2634 113),(R Z6400 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3644,(R (R Z7092 u88 88) u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3706,Z7169,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4907 u76 76) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1788 u36 36),Z5853,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),Z6448,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u100 Z186 100),Z4032,(R Z7288 u82 82),(R u100 Z186 100)⟩,⟨(R u22 Z1079 22),(R Z5045 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2099,(R Z6047 u88 88),Z2099,Z2099⟩,⟨Z3005,(R Z6592 u116 116),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z426 1),Z4364,(R (R Z7543 u88 88) u116 116),(R u1 Z426 1)⟩,⟨(R Z1286 u90 90),Z5254,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2240 u108 108),Z6166,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3250 127),(R Z6794 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z681,(R Z4736 u76 76),(R Z7732 u94 94),Z681⟩,⟨Z1415,(R Z5535 u90 90),Z1415,Z1415⟩,⟨(R u49 Z2511 49),Z6290,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3463,Z6978,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R (R Z7199 u82 82) u116 116),Z35⟩,⟨Z960,(R Z4932 u76 76),Z960,Z960⟩,⟨(R u38 Z1874 38),Z5960,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2834 127),(R Z6495 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4080 u76 76),(R Z7401 u88 88),(R u38 Z251 38)⟩,⟨(R u22 Z1095 22),Z5070,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2135,Z6078,Z2135,Z2135⟩,⟨Z3068,Z6658,Z3068,Z3068⟩⟩,⟨⟨Z475,Z4470,(R Z7587 u94 94),Z475⟩,⟨Z1303,Z5296,Z1303,Z1303⟩,⟨Z2300,(R (R Z6192 u82 82) u94 94),Z2300,Z2300⟩,⟨(R u63 Z3270 63),(R (R Z6836 u94 94) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z715,Z4764,Z715,Z715⟩,⟨(R Z1495 u94 94),(R Z5574 u90 90),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2534 113),Z6328,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3536,Z6999,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R Z7219 u82 82),(R u65 Z70 65)⟩,⟨Z978,(R (R Z4974 u76 76) u90 90),Z978,Z978⟩,⟨(R u38 Z1933 38),(R Z5987 u94 94),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2884 u40 40),(R Z6532 u94 94),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4136 u90 90),(R Z7491 u88 88),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),Z5145,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2152 44),Z6108,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6696,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z512,Z4538,(R Z7631 u116 116),Z512⟩,⟨Z1375,(R Z5427 u90 90),Z1375,Z1375⟩,⟨Z2352,(R (R Z6222 u82 82) u116 116),Z2352,Z2352⟩,⟨Z3318,(R Z6908 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),Z4808,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5725,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6372 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3614,(R Z7051 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3881,(R (R Z7246 u82 82) u94 94),Z139⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5008 u76 76),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u104 Z2010 104),(R Z6019 u116 116),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2956 113),Z6562,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z359,Z4248,(R (R Z7513 u88 88) u94 94),Z359⟩,⟨(R u22 Z1198 22),Z5218,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R Z2184 u108 108),Z6132,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u126 Z3224 126),(R Z6748 u82 82),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z618,Z4678,(R Z7685 u116 116),Z618⟩,⟨Z1399,Z5494,Z1399,Z1399⟩,⟨(R u126 Z2393 126),(R Z6252 u94 94),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3394,(R Z6946 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z763 15),Z4877,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5819,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2665,(R Z6408 u94 94),Z2665,Z2665⟩,⟨Z3651,Z7098,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R Z7176 u82 82),(R u65 Z21 65)⟩,⟨(R u22 Z875 22),(R Z4915 u76 76),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u100 Z1798 100),Z5858,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2753,Z6458,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z213 1),Z4040,(R Z7296 u94 94),(R u1 Z213 1)⟩,⟨(R u22 Z1083 22),(R Z5051 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2108,Z6056,Z2108,Z2108⟩,⟨(R u63 Z3025 63),Z6598,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4400 u90 90),(R Z7556 u88 88),(R u65 Z441 65)⟩,⟨Z1291,Z5264,Z1291,Z1291⟩,⟨(R u44 Z2246 44),(R Z6172 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3254 127),(R (R Z6803 u88 88) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z692,(R Z4743 u76 76),Z7744,Z692⟩,⟨Z1438,(R Z5539 u90 90),Z1438,Z1438⟩,⟨(R u49 Z2518 49),Z6298,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3488,(R Z6982 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R (R Z7203 u82 82) u88 88),(R u1 Z39 1)⟩,⟨Z965,(R (R Z4952 u76 76) u90 90),Z965,Z965⟩,⟨Z1897,Z5966,Z1897,Z1897⟩,⟨(R u127 Z2846 127),(R Z6500 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u38 (R u22 Z263 22) 38),(R Z4100 u76 76),Z7419,(R u38 (R u22 Z263 22) 38)⟩,⟨(R u22 Z1102 22),Z5098,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u44 Z2139 44),(R Z6091 u116 116),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u44 Z3087 44),(R Z6663 u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z482,Z4498,Z7601,Z482⟩,⟨Z1307,Z5301,Z1307,Z1307⟩,⟨Z2326,(R Z6198 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3274 63),(R Z6884 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4773,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u22 Z1502 22),(R Z5581 u90 90),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2538 113),Z6348,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3555,Z7010,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3831,(R Z7225 u82 82),(R u1 Z101 1)⟩,⟨Z982,(R Z4980 u76 76),Z982,Z982⟩,⟨(R u38 Z1943 38),Z5994,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6538,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z320 15),Z4164,(R Z7499 u88 88),(R u15 Z320 15)⟩,⟨(R u22 Z1185 22),Z5170,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2156,(R Z6114 u88 88),Z2156,Z2156⟩,⟨(R u127 Z3162 127),(R Z6704 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4548,(R (R Z7640 u94 94) u116 116),(R u79 Z550 79)⟩,⟨Z1382,Z5450,Z1382,Z1382⟩,⟨(R u38 Z2363 38),(R Z6227 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3325,(R (R Z6914 u82 82) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),(R Z4815 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5734,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6387 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3619,(R Z7071 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z158,(R Z3974 u76 76),(R Z7253 u82 82),Z158⟩,⟨(R u22 Z1025 22),(R Z5030 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6024,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2968,Z6568,Z2968,Z2968⟩⟩,⟨⟨(R Z378 u40 40),Z4322,(R (R Z7520 u88 88) u94 94),(R Z378 u40 40)⟩,⟨Z1207,(R Z5223 u90 90),Z1207,Z1207⟩,⟨(R Z2188 u108 108),Z6139,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 (R Z3228 u94 94) 126),(R Z6752 u82 82),(R u126 (R Z3228 u94 94) 126),(R u126 (R Z3228 u94 94) 126)⟩⟩,⟨⟨(R u15 Z622 15),Z4688,(R (R Z7694 u94 94) u116 116),(R u15 Z622 15)⟩,⟨Z1403,Z5504,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6260,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,(R Z6950 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z767 15),Z4885,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5828,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2672 u36 36),Z6414,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3672,Z7116,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7187 u82 82),(R u65 Z25 65)⟩,⟨Z939,(R Z4919 u76 76),Z939,Z939⟩,⟨Z1817,Z5866,Z1817,Z1817⟩,⟨(R u126 Z2781 126),Z6472,(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4056 u76 76),(R (R Z7317 u88 88) u116 116),(R u65 Z227 65)⟩,⟨(R u22 Z1087 22),(R Z5059 u90 90),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2113,Z6063,Z2113,Z2113⟩,⟨(R u127 Z3049 127),Z6615,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4415 u90 90),(R (R Z7564 u88 88) u116 116),(R u65 Z450 65)⟩,⟨Z1295,Z5287,Z1295,Z1295⟩,⟨(R u44 Z2254 44),(R (R Z6179 u82 82) u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3258 127),Z6810,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z696,(R Z4747 u76 76),Z7764,Z696⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5564 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2526 113),Z6311,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3496,(R Z6988 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,(R (R Z7211 u82 82) u88 88),(R u1 Z43 1)⟩,⟨Z970,(R Z4960 u76 76),Z970,Z970⟩,⟨(R Z1919 u102 102),(R Z5974 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2852 127),(R Z6518 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4110 u76 76),(R Z7434 u94 94),(R Z294 u86 86)⟩,⟨Z1154,(R Z5108 u90 90),Z1154,Z1154⟩,⟨Z2144,Z6096,Z2144,Z2144⟩,⟨Z3110,Z6668,Z3110,Z3110⟩⟩,⟨⟨Z492,Z4508,Z7608,Z492⟩,⟨Z1341,Z5307,Z1341,Z1341⟩,⟨Z2342,(R Z6203 u82 82),Z2342,Z2342⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z6898 u116 116),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4780,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u22 Z1508 22),Z5604,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2542 49),(R (R Z6358 u88 88) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3566,Z7032,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R Z7236 u82 82),(R u65 Z116 65)⟩,⟨Z986,(R Z4988 u76 76),Z986,Z986⟩,⟨Z1977,Z6000,Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z6547,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4184,(R Z7503 u88 88),(R u79 Z335 79)⟩,⟨Z1190,Z5178,Z1190,Z1190⟩,⟨Z2170,Z6119,Z2170,Z2170⟩,⟨(R u127 Z3166 127),Z6713,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4640,Z7646,(R u79 Z557 79)⟩,⟨Z1390,Z5461,Z1390,Z1390⟩,⟨(R u126 Z2377 126),Z6236,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,(R Z6921 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z752 79),(R Z4824 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1629,Z5740,Z1629,Z1629⟩,⟨(R u49 Z2598 49),(R Z6394 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3637,(R Z7085 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3992,(R Z7257 u82 82),(R Z166 u36 36)⟩,⟨Z1069,(R Z5036 u76 76),Z1069,Z1069⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6032,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2989,Z6578,Z2989,Z2989⟩⟩,⟨⟨Z390,Z4344,(R Z7527 u88 88),Z390⟩,⟨Z1260,(R Z5231 u90 90),Z1260,Z1260⟩,⟨(R u44 Z2198 44),Z6148,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3234 63),(R Z6762 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4710,(R Z7703 u94 94),(R u79 Z647 79)⟩,⟨Z1407,(R Z5515 u90 90),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6272,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3451,(R (R Z6956 u88 88) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z788 79),Z4891,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1712,Z5838,Z1712,Z1712⟩,⟨(R u49 Z2707 49),Z6436,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3683,(R Z7126 u94 94),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3699,Z7146,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4901,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,Z5847,Z1765,Z1765⟩,⟨(R u113 Z2733 113),Z6443,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z179,Z4020,(R Z7270 u82 82),Z179⟩,⟨Z1075,(R Z5042 u76 76),Z1075,Z1075⟩,⟨Z2084,Z6040,Z2084,Z2084⟩,⟨(R u126 Z2997 126),Z6588,(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨Z406,Z4356,(R Z7537 u88 88),Z406⟩,⟨(R Z1282 u90 90),Z5243,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2236 u108 108),(R Z6160 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3247 63),(R Z6776 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4724,(R Z7722 u94 94),(R u79 Z660 79)⟩,⟨Z1412,(R Z5526 u90 90),Z1412,Z1412⟩,⟨(R u104 Z2495 104),(R Z6284 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3458,(R Z6971 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3746,(R Z7192 u82 82),(R u65 Z30 65)⟩,⟨Z950,(R Z4929 u76 76),Z950,Z950⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5956,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u63 Z2814 63),Z6486,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4068 u76 76) u90 90),(R Z7351 u94 94),(R u65 Z239 65)⟩,⟨(R u22 Z1092 22),Z5067,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2131,Z6069,Z2131,Z2131⟩,⟨(R u127 Z3061 127),Z6624,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z465,Z4448,(R Z7580 u94 94),Z465⟩,⟨Z1300,Z5293,Z1300,Z1300⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6186 u82 82),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3263 127),(R Z6818 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z708,(R Z4754 u90 90),(R Z7852 u116 116),Z708⟩,⟨Z1491,(R Z5570 u90 90),Z1491,Z1491⟩,⟨(R u113 Z2531 113),Z6318,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3527,Z6993,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3797,(R (R Z7216 u82 82) u94 94),(R u65 Z65 65)⟩,⟨Z975,(R (R Z4968 u76 76) u90 90),Z975,Z975⟩,⟨(R u38 Z1930 38),Z5980,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2880 u40 40),(R Z6526 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4124,(R Z7443 u94 94),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),Z5127,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2149 44),(R Z6104 u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6692 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4532,Z7622,(R (R Z509 u76 76) u90 90)⟩,⟨Z1369,(R Z5420 u90 90),Z1369,Z1369⟩,⟨Z2348,(R Z6218 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3299 127),(R Z6905 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4801,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5656,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6366 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3579,(R Z7041 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R (R Z7242 u82 82) u94 94),(R u65 Z128 65)⟩,⟨Z1004,(R Z5004 u76 76),Z1004,Z1004⟩,⟨(R u104 Z2006 104),Z6015,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2952 113),(R Z6558 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4238,(R Z7510 u88 88),(R u79 Z346 79)⟩,⟨(R u22 Z1195 22),(R Z5208 u90 90),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2181,(R Z6128 u94 94),Z2181,Z2181⟩,⟨(R u126 Z3215 126),(R Z6728 u116 116),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u44 Z581 44),Z4664,Z7665,(R u44 Z581 44)⟩,⟨Z1396,Z5490,Z1396,Z1396⟩,⟨(R u126 Z2386 126),Z6246,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3359,Z6937,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z760 15),Z4855,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5748,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2635 113),Z6402,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3645,(R Z7093 u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3724,(R Z7173 u82 82),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4910 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1789 u36 36),Z5854,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6450 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4034,(R (R Z7290 u82 82) u116 116),(R Z188 u76 76)⟩,⟨(R u22 Z1080 22),(R Z5047 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2104,(R Z6048 u88 88),Z2104,Z2104⟩,⟨(R u126 Z3008 126),Z6594,(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4374 u90 90),(R Z7544 u88 88),(R u65 Z434 65)⟩,⟨Z1287,Z5260,Z1287,Z1287⟩,⟨Z2241,Z6168,Z2241,Z2241⟩,⟨(R u127 Z3251 127),(R (R Z6795 u88 88) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z688,(R (R Z4737 u76 76) u90 90),Z7733,Z688⟩,⟨Z1425,(R Z5536 u90 90),Z1425,Z1425⟩,⟨(R u49 Z2515 49),Z6292,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3464,(R Z6979 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R Z7200 u82 82),(R u1 Z36 1)⟩,⟨Z961,(R Z4933 u76 76),Z961,Z961⟩,⟨(R u38 Z1875 38),(R Z5962 u82 82),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2837 127),(R Z6496 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4092 u76 76),(R Z7407 u88 88),(R u38 Z256 38)⟩,⟨(R u22 Z1096 22),Z5071,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2136,Z6080,Z2136,Z2136⟩,⟨Z3071,Z6659,Z3071,Z3071⟩⟩,⟨⟨Z476,Z4472,Z7596,Z476⟩,⟨Z1304,Z5298,Z1304,Z1304⟩,⟨Z2305,(R Z6194 u82 82),Z2305,Z2305⟩,⟨(R u63 Z3271 63),(R Z6837 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4766,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1496 u94 94),(R Z5575 u90 90),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2535 113),(R Z6340 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3550,Z7001,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3826,(R Z7221 u82 82),Z88⟩,⟨Z979,(R (R Z4975 u76 76) u90 90),Z979,Z979⟩,⟨(R u38 Z1934 38),(R Z5988 u94 94),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2885 u40 40),Z6534,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z4140,(R Z7493 u88 88),(R u15 Z309 15)⟩,⟨Z1181,Z5146,Z1181,Z1181⟩,⟨Z2153,Z6110,Z2153,Z2153⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6700,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4540,(R Z7633 u94 94),(R u15 Z518 15)⟩,⟨Z1376,(R Z5428 u90 90),Z1376,Z1376⟩,⟨(R u38 Z2353 38),(R (R Z6223 u82 82) u116 116),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3320,(R Z6909 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),Z4809,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5730,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6379 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3616,(R Z7052 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z3882,(R (R Z7247 u82 82) u94 94),Z141⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5009 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2029,(R Z6020 u116 116),Z2029,Z2029⟩,⟨(R u113 Z2958 113),Z6563,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z365,(R Z4314 u90 90),(R (R Z7514 u88 88) u94 94),Z365⟩,⟨Z1199,Z5219,Z1199,Z1199⟩,⟨(R Z2185 u108 108),Z6134,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R Z3225 u94 94) 126),(R Z6749 u82 82),(R u126 (R Z3225 u94 94) 126),(R u126 (R Z3225 u94 94) 126)⟩⟩,⟨⟨(R u15 Z619 15),Z4680,Z7687,(R u15 Z619 15)⟩,⟨Z1400,Z5495,Z1400,Z1400⟩,⟨(R Z2396 u102 102),Z6254,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3395,(R Z6947 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z764 15),Z4879,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5823,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2668 u36 36),Z6410,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3661,Z7101,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,(R (R Z7177 u82 82) u94 94),(R u65 Z22 65)⟩,⟨Z888,(R Z4916 u76 76),Z888,Z888⟩,⟨(R u100 Z1799 100),Z5860,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u38 Z2756 38),Z6460,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z221 65),Z4042,(R Z7308 u88 88),(R u65 Z221 65)⟩,⟨(R u22 Z1084 22),(R Z5052 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2109,(R Z6058 u94 94),Z2109,Z2109⟩,⟨(R u63 Z3036 63),Z6600,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4408 u90 90),(R (R Z7561 u88 88) u116 116),(R u65 Z446 65)⟩,⟨Z1292,Z5265,Z1292,Z1292⟩,⟨(R u44 Z2248 44),(R Z6174 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3255 127),(R Z6804 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z693,(R Z4744 u76 76),Z7746,Z693⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5540 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2522 49),Z6302,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3489,(R Z6983 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R (R (R Z7204 u82 82) u88 88) u94 94),(R u1 Z40 1)⟩,⟨Z966,(R Z4955 u76 76),Z966,Z966⟩,⟨Z1911,Z5968,Z1911,Z1911⟩,⟨(R u127 Z2847 127),(R Z6503 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u38 (R u22 Z267 22) 38),(R Z4104 u76 76),Z7421,(R u38 (R u22 Z267 22) 38)⟩,⟨Z1129,Z5100,Z1129,Z1129⟩,⟨(R u44 Z2140 44),(R Z6092 u116 116),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3088 44),(R Z6664 u116 116),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z483,Z4500,(R Z7602 u116 116),Z483⟩,⟨Z1308,Z5303,Z1308,Z1308⟩,⟨Z2327,(R Z6199 u82 82),Z2327,Z2327⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6887 u88 88),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4776,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1503,(R Z5582 u90 90),Z1503,Z1503⟩,⟨(R u113 Z2539 113),(R Z6350 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3560,Z7012,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3832,(R Z7226 u82 82),(R u1 Z103 1)⟩,⟨Z983,(R Z4984 u76 76),Z983,Z983⟩,⟨(R u38 Z1944 38),Z5995,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2912,Z6539,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),Z4168,(R Z7500 u88 88),(R u79 Z328 79)⟩,⟨(R u22 Z1186 22),Z5172,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2167,(R Z6115 u88 88),Z2167,Z2167⟩,⟨(R u127 Z3163 127),(R Z6706 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4624,(R Z7641 u94 94),(R u79 Z551 79)⟩,⟨Z1387,Z5457,Z1387,Z1387⟩,⟨(R u38 Z2366 38),(R Z6228 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3327,(R Z6915 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),(R Z4819 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1606,Z5735,Z1606,Z1606⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6388 u88 88),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3620,(R Z7082 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3976 u76 76),(R (R Z7254 u82 82) u116 116),(R Z163 u36 36)⟩,⟨Z1037,(R Z5032 u76 76),Z1037,Z1037⟩,⟨(R u104 Z2064 104),Z6026,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2975,Z6570,Z2975,Z2975⟩⟩,⟨⟨(R Z379 u40 40),Z4326,(R (R Z7521 u88 88) u94 94),(R Z379 u40 40)⟩,⟨Z1235,(R Z5224 u90 90),Z1235,Z1235⟩,⟨Z2189,Z6140,Z2189,Z2189⟩,⟨(R u126 (R Z3229 u94 94) 126),(R (R Z6753 u82 82) u94 94),(R u126 (R Z3229 u94 94) 126),(R u126 (R Z3229 u94 94) 126)⟩⟩,⟨⟨(R u15 Z634 15),Z4696,(R Z7695 u94 94),(R u15 Z634 15)⟩,⟨Z1404,Z5506,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6262,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,(R Z6951 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z768 15),Z4886,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5830,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2673 u36 36),Z6416,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3675,Z7117,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R (R Z7188 u82 82) u88 88),(R u65 Z26 65)⟩,⟨Z940,(R Z4922 u76 76),Z940,Z940⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5869,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u126 Z2790 126),Z6480,(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4061 u76 76),(R Z7319 u88 88),(R u65 Z232 65)⟩,⟨(R u22 Z1088 22),Z5060,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2115,Z6064,Z2115,Z2115⟩,⟨(R u127 Z3050 127),Z6616,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4416 u90 90),(R (R Z7565 u88 88) u116 116),(R u65 Z452 65)⟩,⟨Z1296,Z5288,Z1296,Z1296⟩,⟨(R u44 Z2255 44),(R (R Z6180 u82 82) u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3259 127),Z6812,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z697,(R Z4748 u76 76),(R Z7766 u116 116),Z697⟩,⟨(R Z1445 u76 76),(R Z5566 u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2527 113),Z6312,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3498,(R (R Z6989 u94 94) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R (R (R Z7212 u82 82) u88 88) u116 116),(R u1 Z44 1)⟩,⟨Z971,(R Z4962 u76 76),Z971,Z971⟩,⟨(R Z1920 u102 102),(R Z5975 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2855,(R Z6520 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R Z295 u102 102),(R Z4112 u76 76),(R Z7435 u94 94),(R Z295 u102 102)⟩,⟨Z1167,(R Z5110 u90 90),Z1167,Z1167⟩,⟨Z2145,Z6098,Z2145,Z2145⟩,⟨(R (R Z3118 u108 108) u116 116),Z6670,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z503,Z4522,(R Z7609 u116 116),Z503⟩,⟨Z1343,Z5308,Z1343,Z1343⟩,⟨Z2343,(R Z6204 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3295 127),Z6899,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4781,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u22 Z1511 22),Z5606,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2543 49),(R (R Z6360 u88 88) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3572,(R Z7034 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R Z7237 u82 82),(R u65 Z117 65)⟩,⟨Z987,(R Z4989 u76 76),Z987,Z987⟩,⟨(R Z1998 u40 40),Z6006,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2940 113),Z6548,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4200 u90 90),(R Z7504 u88 88),(R u79 Z340 79)⟩,⟨Z1191,Z5179,Z1191,Z1191⟩,⟨Z2171,Z6120,Z2171,Z2171⟩,⟨(R u126 Z3208 126),(R Z6714 u82 82),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z562 u76 76),Z4644,Z7648,(R Z562 u76 76)⟩,⟨Z1392,Z5462,Z1392,Z1392⟩,⟨Z2378,(R Z6238 u88 88),Z2378,Z2378⟩,⟨Z3351,(R Z6929 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z753 79),Z4834,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1630,Z5741,Z1630,Z1630⟩,⟨(R u49 Z2610 49),(R Z6396 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3639,(R Z7086 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z3996 u90 90),(R Z7263 u82 82),(R Z167 u36 36)⟩,⟨(R Z1070 u86 86),(R Z5037 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6034 u82 82),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z2990 u62 62),Z6579,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u104 Z392 104),Z4346,(R (R Z7528 u88 88) u116 116),(R u104 Z392 104)⟩,⟨Z1273,(R Z5232 u90 90),Z1273,Z1273⟩,⟨Z2215,Z6155,Z2215,Z2215⟩,⟨(R u63 Z3235 63),(R Z6763 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4712,(R Z7706 u94 94),(R u79 Z648 79)⟩,⟨Z1408,(R Z5517 u90 90),Z1408,Z1408⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6278,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3452,(R Z6957 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z792 79),Z4892,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1736 u36 36),Z5839,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6438 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3684,(R Z7127 u94 94),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3703,Z7159,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4904 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1786 u36 36),Z5848,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2738 113),Z6444,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z180 100),Z4024,(R Z7271 u82 82),(R u100 Z180 100)⟩,⟨(R u22 Z1077 22),(R Z5043 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2087,Z6042,Z2087,Z2087⟩,⟨(R u126 Z3002 126),(R Z6590 u116 116),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4360,(R Z7538 u88 88),(R u1 Z414 1)⟩,⟨(R Z1283 u90 90),Z5245,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2237 u108 108),Z6163,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3248 127),Z6780,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,(R Z4733 u76 76),(R (R Z7730 u94 94) u116 116),Z669⟩,⟨Z1413,(R Z5530 u90 90),Z1413,Z1413⟩,⟨(R Z2503 u108 108),Z6286,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3460,Z6972,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R Z7193 u82 82),(R u65 Z32 65)⟩,⟨Z951,(R Z4930 u76 76),Z951,Z951⟩,⟨Z1871,Z5958,Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z6490,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,(R Z4072 u76 76),(R Z7399 u88 88),Z247⟩,⟨(R u22 Z1093 22),Z5068,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2133,Z6070,Z2133,Z2133⟩,⟨(R u127 Z3062 127),Z6626,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z471,Z4456,(R (R Z7585 u94 94) u116 116),Z471⟩,⟨Z1301,Z5294,Z1301,Z1301⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6187 u82 82),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3264,(R Z6826 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z710,Z4760,Z710,Z710⟩,⟨Z1492,(R Z5572 u90 90),Z1492,Z1492⟩,⟨(R u113 Z2532 113),Z6320,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3528,Z6995,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R Z7217 u82 82),(R u65 Z66 65)⟩,⟨Z976,(R (R Z4972 u76 76) u90 90),Z976,Z976⟩,⟨(R u38 Z1931 38),Z5982,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2882 u40 40),(R Z6528 u94 94),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z300,Z4130,(R Z7489 u88 88),Z300⟩,⟨(R Z1177 u88 88),Z5141,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2150 44),Z6106,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6694,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z510 u90 90),Z4534,(R Z7627 u116 116),(R Z510 u90 90)⟩,⟨Z1370,(R Z5424 u90 90),Z1370,Z1370⟩,⟨Z2349,(R Z6219 u82 82),Z2349,Z2349⟩,⟨(R u127 Z3300 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4802,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5702,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6367 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3586,(R (R Z7042 u82 82) u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R (R Z7244 u82 82) u94 94),(R u65 Z129 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5005 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 Z2007 104),Z6016,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2953 113),(R Z6559 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,Z4240,(R Z7511 u88 88),Z353⟩,⟨(R u22 Z1196 22),Z5211,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2182,Z6130,Z2182,Z2182⟩,⟨(R u126 Z3217 126),(R Z6731 u82 82),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u44 Z585 44),Z4668,Z7677,(R u44 Z585 44)⟩,⟨Z1397,Z5491,Z1397,Z1397⟩,⟨Z2387,Z6248,Z2387,Z2387⟩,⟨Z3392,Z6940,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z761 15),Z4856,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1657 u88 88),Z5750,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2636 113),(R Z6406 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3647,(R Z7094 u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3725,(R (R Z7174 u82 82) u88 88),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4913 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1791,Z5855,Z1791,Z1791⟩,⟨(R u113 Z2745 113),Z6454,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4036,(R (R Z7291 u82 82) u116 116),(R u1 Z200 1)⟩,⟨(R u22 Z1081 22),(R Z5048 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2105,Z6050,Z2105,Z2105⟩,⟨(R Z3015 u90 90),Z6595,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4378 u90 90),(R Z7545 u88 88),(R u65 Z437 65)⟩,⟨Z1289,Z5261,Z1289,Z1289⟩,⟨(R u44 Z2243 44),(R Z6170 u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3252 127),(R Z6796 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,(R Z4738 u76 76),Z7739,Z689⟩,⟨Z1427,(R Z5537 u90 90),Z1427,Z1427⟩,⟨(R u49 Z2516 49),(R Z6294 u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3465,Z6980,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R Z7201 u82 82),(R u1 Z37 1)⟩,⟨Z963,(R Z4934 u76 76),Z963,Z963⟩,⟨(R u38 Z1879 38),(R Z5963 u82 82),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2840 127),(R Z6498 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4096 u76 76),(R Z7409 u88 88),(R u22 Z261 22)⟩,⟨(R u22 Z1099 22),(R Z5088 u90 90),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u44 Z2137 44),Z6088,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u44 Z3085 44),Z6660,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z478,Z4484,Z7597,Z478⟩,⟨Z1305,Z5299,Z1305,Z1305⟩,⟨Z2317,(R Z6195 u82 82),Z2317,Z2317⟩,⟨(R u63 Z3272 63),(R Z6881 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z719,Z4769,Z719,Z719⟩,⟨(R Z1497 u94 94),(R Z5577 u90 90),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2536 113),Z6344,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3551,Z7003,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R Z7223 u82 82),(R u1 Z91 1)⟩,⟨Z980,(R (R Z4976 u76 76) u90 90),Z980,Z980⟩,⟨(R u38 Z1941 38),Z5991,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u104 Z2888 104),Z6535,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z315 15),Z4142,(R Z7495 u88 88),(R u15 Z315 15)⟩,⟨(R u22 Z1183 22),Z5166,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2154,Z6111,Z2154,Z2154⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6702 u116 116),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4542,(R Z7635 u94 94),(R u15 Z519 15)⟩,⟨Z1377,(R Z5429 u90 90),Z1377,Z1377⟩,⟨(R u38 Z2357 38),(R (R Z6224 u82 82) u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3323,(R Z6911 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z746 79),Z4810,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5732,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6380 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3617,(R Z7054 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z146,Z3883,(R Z7249 u82 82),Z146⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5010 u76 76),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6022,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2961,Z6564,Z2961,Z2961⟩⟩,⟨⟨(R Z375 u40 40),(R Z4316 u90 90),(R (R Z7518 u88 88) u94 94),(R Z375 u40 40)⟩,⟨Z1201,Z5220,Z1201,Z1201⟩,⟨(R Z2186 u108 108),Z6135,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 (R Z3226 u94 94) 126),(R (R Z6750 u82 82) u88 88),(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨(R u15 Z620 15),Z4684,(R Z7688 u94 94),(R u15 Z620 15)⟩,⟨Z1401,Z5497,Z1401,Z1401⟩,⟨Z2401,Z6256,Z2401,Z2401⟩,⟨Z3397,(R (R Z6948 u88 88) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z765 15),Z4881,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5824,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2670 u36 36),Z6411,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3665,Z7106,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,(R (R Z7185 u82 82) u116 116),(R u65 Z23 65)⟩,⟨Z917,(R Z4917 u76 76),Z917,Z917⟩,⟨(R u100 Z1800 100),Z5863,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u38 Z2765 38),Z6464,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u65 Z225 65),Z4044,(R Z7310 u88 88),(R u65 Z225 65)⟩,⟨(R u22 Z1085 22),(R Z5054 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2110,(R Z6060 u94 94),Z2110,Z2110⟩,⟨(R u63 Z3037 63),Z6606,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4413 u90 90),(R Z7562 u88 88),(R u65 Z447 65)⟩,⟨Z1293,Z5266,Z1293,Z1293⟩,⟨(R u44 Z2249 44),(R Z6176 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3256 127),(R Z6805 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z694,(R Z4745 u76 76),Z7757,Z694⟩,⟨(R Z1442 u90 90),(R Z5560 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2524 49),(R Z6306 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3493,(R Z6984 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R (R Z7205 u82 82) u88 88),(R u1 Z41 1)⟩,⟨Z967,(R Z4958 u76 76),Z967,Z967⟩,⟨Z1917,Z5970,Z1917,Z1917⟩,⟨(R u127 Z2849 127),(R Z6504 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z275,(R Z4106 u76 76),(R Z7423 u94 94),Z275⟩,⟨Z1130,(R Z5103 u90 90),Z1130,Z1130⟩,⟨Z2141,Z6094,Z2141,Z2141⟩,⟨(R u44 Z3091 44),Z6666,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z484,Z4502,Z7604,Z484⟩,⟨Z1311,Z5304,Z1311,Z1311⟩,⟨Z2328,(R Z6200 u82 82),Z2328,Z2328⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z6890 u94 94),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4777,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u22 Z1505 22),(R Z5584 u90 90),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2540 113),(R Z6354 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3561,Z7014,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3842,(R (R Z7227 u82 82) u94 94),(R u1 Z104 1)⟩,⟨Z984,(R Z4985 u76 76),Z984,Z984⟩,⟨(R (R u38 Z1948 38) u40 40),Z5996,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u49 Z2920 49),Z6540,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4176,(R (R Z7501 u88 88) u94 94),(R u79 Z331 79)⟩,⟨Z1187,Z5174,Z1187,Z1187⟩,⟨Z2168,(R Z6116 u88 88),Z2168,Z2168⟩,⟨(R u127 Z3164 127),(R Z6708 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4628,(R Z7642 u94 94),(R u79 Z555 79)⟩,⟨Z1388,Z5459,Z1388,Z1388⟩,⟨(R Z2371 u62 62),(R Z6230 u82 82),(R Z2371 u62 62),(R Z2371 u62 62)⟩,⟨Z3328,(R Z6916 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z750 79),(R Z4822 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1617,Z5736,Z1617,Z1617⟩,⟨Z2594,(R (R Z6390 u88 88) u116 116),Z2594,Z2594⟩,⟨Z3632,(R Z7083 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3980,(R Z7255 u82 82),(R Z164 u36 36)⟩,⟨Z1063,(R Z5033 u76 76),Z1063,Z1063⟩,⟨(R u104 Z2066 104),Z6028,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2981,Z6571,Z2981,Z2981⟩⟩,⟨⟨(R u104 Z383 104),Z4328,(R Z7523 u88 88),(R u104 Z383 104)⟩,⟨Z1236,(R Z5228 u90 90),Z1236,Z1236⟩,⟨(R u44 Z2191 44),Z6146,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3232 63),(R Z6756 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4700,(R Z7696 u94 94),(R u79 Z645 79)⟩,⟨Z1405,(R Z5510 u90 90),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6264,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,(R Z6953 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z786 79),Z4887,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5832,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z6420,Z2700,Z2700⟩,⟨Z3680,(R Z7118 u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R Z7189 u82 82),(R u65 Z27 65)⟩,⟨Z941,(R (R Z4923 u76 76) u90 90),Z941,Z941⟩,⟨(R u100 Z1848 100),Z5906,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6482 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4062 u76 76),(R Z7340 u116 116),(R u65 Z233 65)⟩,⟨(R u22 Z1089 22),Z5062,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2121,Z6066,Z2121,Z2121⟩,⟨(R u127 Z3051 127),(R Z6619 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z455,Z4424,(R Z7567 u94 94),Z455⟩,⟨Z1297,Z5289,Z1297,Z1297⟩,⟨(R u44 Z2258 44),(R Z6182 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3260 127),Z6814,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z702,(R Z4749 u76 76),Z7774,Z702⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5567 u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2528 113),Z6314,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3500,(R Z6990 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R (R Z7213 u82 82) u88 88),(R u1 Z45 1)⟩,⟨Z972,(R Z4963 u76 76),Z972,Z972⟩,⟨(R Z1922 u102 102),(R Z5976 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,(R (R Z6522 u94 94) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4114 u76 76),(R Z7438 u94 94),(R (R Z296 u86 86) u102 102)⟩,⟨Z1168,(R Z5111 u90 90),Z1168,Z1168⟩,⟨Z2146,Z6100,Z2146,Z2146⟩,⟨(R Z3119 u116 116),Z6672,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4524,Z7611,(R (R Z506 u76 76) u90 90)⟩,⟨Z1364,Z5310,Z1364,Z1364⟩,⟨Z2344,(R Z6210 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3296 127),(R Z6901 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4782,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1512,Z5635,Z1512,Z1512⟩,⟨(R u49 Z2544 49),(R Z6362 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3574,(R Z7038 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3849,(R (R Z7238 u82 82) u94 94),(R u65 Z118 65)⟩,⟨Z988,(R Z4995 u76 76),Z988,Z988⟩,⟨(R Z2001 u40 40),Z6007,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2943 113),Z6554,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4208,(R Z7506 u88 88),(R u79 Z341 79)⟩,⟨Z1192,Z5183,Z1192,Z1192⟩,⟨Z2172,Z6122,Z2172,Z2172⟩,⟨(R u126 Z3209 126),Z6715,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u44 Z578 44),Z4652,Z7650,(R u44 Z578 44)⟩,⟨Z1393,Z5481,Z1393,Z1393⟩,⟨(R u126 Z2380 126),(R Z6240 u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3352,(R Z6932 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z755 79),Z4845,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1631,Z5743,Z1631,Z1631⟩,⟨(R u113 Z2632 113),(R Z6398 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3641,(R Z7087 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z173,Z4004,(R Z7266 u82 82),Z173⟩,⟨(R Z1071 u86 86),(R Z5038 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2076 104),(R Z6035 u82 82),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2991 u62 62),Z6580,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u104 Z394 104),Z4348,(R Z7529 u88 88),(R u104 Z394 104)⟩,⟨Z1274,(R Z5233 u90 90),Z1274,Z1274⟩,⟨Z2229,Z6156,Z2229,Z2229⟩,⟨(R u63 Z3238 63),(R Z6765 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4714,(R Z7710 u94 94),(R u79 Z656 79)⟩,⟨Z1409,(R Z5519 u90 90),Z1409,Z1409⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6280,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3454,(R Z6958 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z793 79),Z4894,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1752 100),Z5840,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2727 113),(R Z6439 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3686,Z7131,Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33609 ok33609)
