import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s24775 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 927831143100301328) (lf 90117) (lf 90117)) (node (lf 1315106069256880132) (lf 9150539909450900865052) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 50033618231379) (lf 105015306485810) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 747687701318516772) (lf 16577880279) (lf 16577880279))) (node (node (lf 2885902347) (lf 116559776604244) (lf 2885902347) (lf 2885902347)) (node (lf 95119165653132) (lf 9297996778346138517550) (lf 95119165653132) (lf 95119165653132)) (node (lf 136354006221012) (lf 12818677840) (lf 136354006221012) (lf 136354006221012)) (node (lf 2056415) (lf 1044953871946678310) (lf 2056415) (lf 2056415))) (node (node (lf 3422773267) (lf 1117012567442522202) (lf 3422773267) (lf 3422773267)) (node (lf 1396180759362289686) (lf 115455096930312) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 7047258149) (lf 127550328537096) (lf 7047258149) (lf 7047258149)) (node (lf 3260715) (lf 97863783284786) (lf 3260715) (lf 3260715))) (node (node (lf 33537050976269) (lf 9150539902853831098384) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026937276495052932) (lf 105014366699556) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449731119) (lf 945832893065330700) (lf 7449731119) (lf 7449731119)) (node (lf 3440993) (lf 111057922818122) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597587) (lf 11544059928) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 1116987276863143976) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929206034056095482002) (lf 945859282216828988) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018101) (lf 9002812838871671652388) (lf 17249018101) (lf 17249018101))) (node (node (lf 1206980094170578948) (lf 1116988376039227438) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 855780147877691534) (lf 9298167921729048674362) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2072795) (lf 127556167499880) (lf 2072795) (lf 2072795)) (node (lf 3293443) (lf 118759201587248) (lf 3293443) (lf 3293443))) (node (node (lf 46731190542357) (lf 1116971880478343184) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104750433446215706) (lf 105012756086796) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7047274535) (lf 118760409694216) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 103361341423676) (lf 3506491) (lf 3506491))) (node (node (lf 778267) (lf 1116985074618007576) (lf 778267) (lf 778267)) (node (lf 7047012361) (lf 1044957720103157796) (lf 7047012361) (lf 7047012361)) (node (lf 7852679251) (lf 6567806583544469602324) (lf 7852679251) (lf 7852679251)) (node (lf 3375473) (lf 127557845221480) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11074183301) (lf 783715955829489692) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128457) (lf 9298167911833444024360) (lf 57727649128457) (lf 57727649128457)) (node (lf 117112149942421) (lf 122610043617348) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315739) (lf 1044925280483409956) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301723147) (lf 954865386523361338) (lf 5301723147) (lf 5301723147)) (node (lf 63225878470707) (lf 9298276022413756923988) (lf 63225878470707) (lf 63225878470707)) (node (lf 1827031) (lf 801722100888010760) (lf 1827031) (lf 1827031)) (node (lf 3277077) (lf 108857020432432) (lf 3277077) (lf 3277077))) (node (node (lf 12282159251) (lf 8264898028930557345808) (lf 12282159251) (lf 12282159251)) (node (lf 12685107373) (lf 76973062479884) (lf 12685107373) (lf 12685107373)) (node (lf 8121032805) (lf 118761349333000) (lf 8121032805) (lf 8121032805)) (node (lf 3342661) (lf 7748542345840383574084) (lf 3342661) (lf 3342661))) (node (node (lf 1564815) (lf 981901273039798296) (lf 1564815) (lf 1564815)) (node (lf 15772377291) (lf 860290894329774122) (lf 15772377291) (lf 15772377291)) (node (lf 2007157) (lf 801722102901522452) (lf 2007157) (lf 2007157)) (lf 3506553))) (node (node (node (lf 891803995751956615) (lf 94569275613224) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 96218878664843) (lf 1008919577772163150) (lf 96218878664843) (lf 96218878664843)) (node (lf 135804250415303) (lf 122608834936902) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249050869) (lf 1044926379994775590) (lf 17249050869) (lf 17249050869))) (node (node (lf 44531361882121) (lf 1135020366734786638) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548453) (lf 76972189384712) (lf 1548453) (lf 1548453)) (node (lf 1990885) (lf 118758261948424) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 127550597431344) (lf 3440927) (lf 3440927))) (node (node (lf 3959644171) (lf 8264925050528321617936) (lf 3959644171) (lf 3959644171)) (node (lf 175925887369248) (lf 909808494965243924) (lf 175925887369248) (lf 175925887369248)) (node (lf 7449960523) (lf 747674507178983436) (lf 7449960523) (lf 7449960523)) (node (lf 3342675) (lf 9003056050843736145988) (lf 3342675) (lf 3342675))) (node (node (lf 15100813457) (lf 783720903631814684) (lf 15100813457) (lf 15100813457)) (node (lf 131405532684431) (lf 107758515421232) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712114389) (lf 7748524305053594992660) (lf 16712114389) (lf 16712114389)) (lf 11544059971)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963877532305375248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 8265123215508996046876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 102158438002440724053245970) (lf 118759201955890) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 8560036937906308562980) (lf 2039929) (lf 2039929))) (node (node (lf 11476770955) (lf 119858311487578) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 9150539919346505515054) (lf 1433647) (lf 1433647)) (node (lf 12765696389844703002698) (lf 118761349439570) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2023615) (lf 93463857463338) (lf 2023615) (lf 2023615))) (node (node (lf 12013707411) (lf 1135030262339436640) (lf 12013707411) (lf 12013707411)) (node (lf 16577388711) (lf 127556167467016) (lf 16577388711) (lf 16577388711)) (node (lf 7852564549) (lf 97861903990792) (lf 7852564549) (lf 7852564549)) (node (lf 3162419) (lf 118759202062386) (lf 3162419) (lf 3162419))) (node (node (lf 10478020867438799962124) (lf 8265123208911926280208) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 127008023109831) (lf 882795693293994020) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911023) (lf 1098955282677628940) (lf 16040911023) (lf 16040911023)) (node (lf 3539297) (lf 118761349333072) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409359877) (lf 113262784528408) (lf 1409359877) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 7822257249148155150376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327135158293) (lf 891820484734795844) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956185305) (lf 8560136017098110894116) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 86321394720901) (lf 927841589735833654) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959233624260750) (lf 8265105228598277226574) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843357) (lf 1099005867393450088) (lf 1843357) (lf 1843357)) (node (lf 3211529) (lf 118759872757808) (lf 3211529) (lf 3211529))) (node (node (lf 10537312403) (lf 6420169578360718196752) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109995) (lf 882782499154460684) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040927463) (lf 108857020432392) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 118759873151036) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 113261241024536) (lf 1319067) (lf 1319067)) (node (lf 7047094281) (lf 860280998456541222) (lf 7047094281) (lf 7047094281)) (node (lf 8255332403) (lf 846758097833033748) (lf 8255332403) (lf 8255332403)) (lf 3482023))) (node (node (node (lf 1105927) (lf 878304192388087836) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 954858790057574446) (lf 128104447402149) (lf 128104447402149)) (node (lf 134704738771141) (lf 107764958199876) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846119099) (lf 1044953871812460580) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956871) (lf 1008908582051905594) (lf 9731956871) (lf 9731956871)) (node (lf 12550856883) (lf 9150593984532266614870) (lf 12550856883) (lf 12550856883)) (node (lf 193520556818464) (lf 81369229328392) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424537) (lf 111056043720752) (lf 3424537) (lf 3424537))) (node (node (lf 14429905047) (lf 819749699845537808) (lf 14429905047) (lf 14429905047)) (node (lf 139100906021037) (lf 738671709124853780) (lf 139100906021037) (lf 139100906021037)) (node (lf 136904835899561) (lf 127557845188616) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457353) (lf 945863679390908484) (lf 3457353) (lf 3457353))) (node (node (lf 2214830105) (lf 1008923970718318616) (lf 2214830105) (lf 2214830105)) (node (lf 13624713357) (lf 105014769614890) (lf 13624713357) (lf 13624713357)) (node (lf 66528306045013) (lf 9002812830075578630164) (lf 66528306045013) (lf 66528306045013)) (lf 3391869))) (node (node (node (lf 22541666230281) (lf 837761900606865448) (lf 22541666230281) (lf 22541666230281)) (node (lf 129205167055019) (lf 1008922876307046484) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076798002144061571270) (lf 1044946171204460618) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007727) (lf 7453286337776762372134) (lf 1007727) (lf 1007727))) (node (node (lf 82209907429036952849072140) (lf 981901277938794580) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2007205) (lf 105014366601224) (lf 2007205) (lf 2007205)) (node (lf 1990887) (lf 91262686642184) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 8560136024794692288562) (lf 3195173) (lf 3195173))) (node (node (lf 10537361555) (lf 9150404794865009737744) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 945860935041040404) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 891789696731316236) (lf 16846250187) (lf 16846250187)) (node (lf 3359063) (lf 945864778902536262) (lf 3359063) (lf 3359063))) (node (node (lf 319523) (lf 963864888726962204) (lf 319523) (lf 319523)) (node (lf 1071978770998018190) (lf 12818448432) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9298276040563618513108) (lf 909808493958610964) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 117658683621443)))) (node (node (node (node (lf 1335429) (lf 1008913528579162128) (lf 1335429) (lf 1335429)) (node (lf 56628540137479) (lf 783720904437121064) (lf 56628540137479) (lf 56628540137479)) (node (lf 133605092925651) (lf 105015306715186) (lf 133605092925651) (lf 133605092925651)) (node (lf 206716307161204) (lf 891802890870849572) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 13624369291) (lf 136352529481848) (lf 13624369291) (lf 13624369291)) (node (lf 61026049810471) (lf 9298140893534214635566) (lf 61026049810471) (lf 61026049810471)) (node (lf 16846119123) (lf 1098993770618060882) (lf 16846119123) (lf 16846119123)) (node (lf 17249050873) (lf 882798990822244394) (lf 17249050873) (lf 17249050873))) (node (node (lf 12013756563) (lf 756683904919994384) (lf 12013756563) (lf 12013756563)) (node (lf 2039977) (lf 134153237331976) (lf 2039977) (lf 2039977)) (node (lf 15638241477) (lf 1098976173398310920) (lf 15638241477) (lf 15638241477)) (node (lf 3326259) (lf 7305793462074738245692) (lf 3326259) (lf 3326259))) (node (node (lf 10805813397) (lf 9298275985030361579536) (lf 10805813397) (lf 10805813397)) (node (lf 1035941177349128326) (lf 909832139095752740) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315726417) (lf 9003056020057410568204) (lf 7315726417) (lf 7315726417)) (node (lf 3309923) (lf 14496399440) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2483134469) (lf 136350381572120) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 8265069178910537269288) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531287650685190164) (lf 107764957970500) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2056315) (lf 972885282657959972) (lf 2056315) (lf 2056315))) (node (node (lf 11611021453) (lf 981884785264377910) (lf 11611021453) (lf 11611021453)) (node (lf 401455) (lf 9150593980134220103758) (lf 401455) (lf 401455)) (node (lf 1135030266031145116) (lf 76969035268104) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 3293453) (lf 909834881834975280) (lf 3293453) (lf 3293453))) (node (node (lf 14295408773) (lf 8264843985735028801552) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150619963546) (lf 76972189941772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040911047) (lf 108858899480584) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 7453376426261984362564) (lf 3473729) (lf 3473729))) (node (node (lf 1826977) (lf 136350985551896) (lf 1826977) (lf 1826977)) (node (lf 12175328519692063694914) (lf 882810541465698342) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443662547) (lf 945837291111579668) (lf 16443662547) (lf 16443662547)) (lf 3228021))) (node (node (node (lf 2617368583) (lf 963859940924637212) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 927841590339813430) (lf 1400875) (lf 1400875)) (node (lf 134704470204565) (lf 1098986069003329604) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727732019261) (lf 9003056033251550101540) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 13892706443) (lf 954876381639639118) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 105012756471820) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101272225) (lf 1098959680723648520) (lf 15101272225) (lf 15101272225)) (node (lf 3277083) (lf 127550328799280) (lf 3277083) (lf 3277083))) (node (node (lf 10330320810210796666888) (lf 963864887921655824) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1135011022429847708) (lf 860285395295158292) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1117020816129425576) (lf 1099005860212703240) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3293515) (lf 1098986069003206724) (lf 3293515) (lf 3293515))) (node (node (lf 2214797329) (lf 1117015860944044056) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 118758665084970) (lf 1695823) (lf 1695823)) (node (lf 13724936101522781798484) (lf 7453367392674450538516) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3359103))) (node (node (node (lf 79790579942186610048679940) (lf 1116985074618228776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8633913990596238000266) (lf 1117010366875762774) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9076798001593970114710) (lf 1098989367538212938) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720442135784570974) (lf 882796791798988838) (lf 1720442135784570974) (lf 1720442135784570974))) (node (node (lf 9731948684) (lf 1135023667417153620) (lf 9731948684) (lf 9731948684)) (node (lf 16443023509) (lf 12818186248) (lf 16443023509) (lf 16443023509)) (node (lf 1925283) (lf 97859890708488) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 9002893911361545863218) (lf 3326245) (lf 3326245))) (node (node (lf 14698111123) (lf 9297996761853464100880) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 1044940126843371540) (lf 1630403) (lf 1630403)) (node (lf 8389501029) (lf 76973062094860) (lf 8389501029) (lf 8389501029)) (node (lf 3359067) (lf 1098987168514834502) (lf 3359067) (lf 3359067))) (node (node (lf 1368227) (lf 1135001674567352348) (lf 1368227) (lf 1368227)) (node (lf 6510223439) (lf 14497079344) (lf 6510223439) (lf 6510223439)) (node (lf 8121147479) (lf 1044916484390387732) (lf 8121147479) (lf 8121147479)) (lf 89619861536784)))) (node (node (node (node (lf 1335431) (lf 1135014318145765392) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 954857690277511208) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929206034056162730178) (lf 1004410481660166204) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775456473) (lf 1044925280483147812) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15944059559941) (lf 954870335063883822) (lf 15944059559941) (lf 15944059559941)) (node (lf 11142328842871013425166) (lf 8265069188806141919290) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1843419) (lf 14497079404) (lf 1843419) (lf 1843419)) (node (lf 3162371) (lf 1044928579018293290) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 954842291477086224) (lf 1220629) (lf 1220629)) (node (lf 67624059232307) (lf 666609717040283660) (lf 67624059232307) (lf 67624059232307)) (node (lf 15369543845) (lf 118759872757768) (lf 15369543845) (lf 15369543845)) (node (lf 3522871) (lf 891816085681651772) (lf 3522871) (lf 3522871))) (node (node (lf 270359) (lf 1008892084880637976) (lf 270359) (lf 270359)) (node (lf 7047012421) (lf 118760074936356) (lf 7047012421) (lf 7047012421)) (node (lf 1657385143260479568) (lf 972867689397911572) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3260781) (lf 134148204101712) (lf 3260781) (lf 3260781)))) (node (node (node (lf 4630814725) (lf 756694358065217564) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 9298113868637915480104) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311307530389) (lf 945863680263340100) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980599027) (lf 891802891542118436) (lf 16980599027) (lf 16980599027))) (node (node (lf 1171471) (lf 1135007172595253302) (lf 1171471) (lf 1171471)) (node (lf 3288670225) (lf 8265123246295321624660) (lf 3288670225) (lf 3288670225)) (node (lf 778327) (lf 1044912086343319560) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 1044942872669356080) (lf 3522833) (lf 3522833))) (node (node (lf 1677910023) (lf 6715371526736136437776) (lf 1677910023) (lf 1677910023)) (node (lf 8389107771) (lf 118756651819020) (lf 8389107771) (lf 8389107771)) (node (lf 15503777959) (lf 14496169992) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 8560181070686570725444) (lf 3178821) (lf 3178821))) (node (node (lf 1826971) (lf 1135009369000722456) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 1044940128051331110) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315731) (lf 1098959680723877908) (lf 16846315731) (lf 16846315731)) (lf 3375481))) (node (node (node (lf 13355835527) (lf 1008913529384468508) (lf 13355835527) (lf 13355835527)) (node (lf 10994736881380318601250) (lf 1135007173199233078) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12618104422856248672278) (lf 122610043633734) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1711436586065756220) (lf 7453250308979743342630) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 7600842263877932630150) (lf 981897979403911246) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 2007219) (lf 107764958093380) (lf 2007219) (lf 2007219)) (node (lf 942187) (lf 882795691481792520) (lf 942187) (lf 942187)) (node (lf 3473693) (lf 1098993765584617520) (lf 3473693) (lf 3473693))) (node (node (lf 1261025489527668744) (lf 6715398548333900709904) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 4094042145) (lf 1004410478975811604) (lf 4094042145) (lf 4094042145)) (node (lf 7449976939) (lf 7231790286609372577804) (lf 7449976939) (lf 7449976939)) (node (lf 3490127) (lf 1044953873959944260) (lf 3490127) (lf 3490127))) (node (node (lf 6509830161) (lf 7822176177757792567324) (lf 6509830161) (lf 6509830161)) (node (lf 100949364644900102929432590) (lf 105015306240048) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980549875) (lf 8560172037099036901396) (lf 16980549875) (lf 16980549875)) (lf 3506559))) (node (node (node (lf 2885787659) (lf 107214598930486) (lf 2885787659) (lf 2885787659)) (node (lf 103915460059277) (lf 1135043457082949752) (lf 103915460059277) (lf 103915460059277)) (node (lf 136904298930389) (lf 14496292944) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105567) (lf 7748542329347709157414) (lf 2105567) (lf 2105567))) (node (node (lf 1204243) (lf 1135024764781297750) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 111057050353672) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876069) (lf 111055640854536) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 9002920932959310135346) (lf 3326247) (lf 3326247))) (node (node (lf 8043618171440365453450) (lf 9150512881256066826256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940565910645915652) (lf 1098983322371915796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 909359) (lf 882782498147827724) (lf 909359) (lf 909359)) (node (lf 3539291) (lf 1098997069622706246) (lf 3539291) (lf 3539291))) (node (node (lf 1315073083908046852) (lf 8264979100320919928860) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 6510223377) (lf 12818677808) (lf 6510223377) (lf 6510223377)) (node (lf 16712130803) (lf 118757188796436) (lf 16712130803) (lf 16712130803)) (lf 107213927612432))))) (node (node (node (node (node (lf 155653) (lf 954852740864573456) (lf 155653) (lf 155653)) (node (lf 11611218085) (lf 9298113862040845713436) (lf 11611218085) (lf 11611218085)) (node (lf 63228026200147) (lf 97862910869554) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577781975) (lf 6936723459416915230756) (lf 16577781975) (lf 16577781975))) (node (node (lf 5033517067) (lf 116561320181844) (lf 5033517067) (lf 5033517067)) (node (lf 103365704237196) (lf 7822347324439237607470) (lf 103365704237196) (lf 103365704237196)) (node (lf 136354476007638) (lf 7248535632) (lf 136354476007638) (lf 136354476007638)) (node (lf 2056383) (lf 801734195516145706) (lf 2056383) (lf 2056383))) (node (node (lf 5570453523) (lf 1135026963804553306) (lf 5570453523) (lf 5570453523)) (node (lf 1396180759362191382) (lf 122609640030216) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 7852630117) (lf 7248150536) (lf 7852630117) (lf 7852630117)) (node (lf 3309867) (lf 1098976173398556722) (lf 3309867) (lf 3309867))) (node (node (lf 85835946946058649289785356) (lf 8043744265628499492880) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 860285396368900132) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 118756651696140) (lf 16040943823) (lf 16040943823)) (node (lf 3473761) (lf 1098989367538090058) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7158066364012550996100) (lf 13087637528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 1135001675372658728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1744981) (lf 1044940129527726140) (lf 1744981) (lf 1744981)) (node (lf 136905641238745) (lf 7231970443788607258660) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1206980094371930116) (lf 1135002774548742190) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1071961176664260774) (lf 8043735292514105196622) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794205) (lf 127550597431391) (lf 1794205) (lf 1794205)) (node (lf 3318163) (lf 882808885621522480) (lf 3318163) (lf 3318163))) (node (node (lf 10182728842672787832836) (lf 1134986279256260624) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399648939) (lf 860285394758287372) (lf 103916399648939) (lf 103916399648939)) (node (lf 7986798663) (lf 1044942872669356040) (lf 7986798663) (lf 7986798663)) (node (lf 3522875) (lf 1098981670956695612) (lf 3522875) (lf 3522875))) (node (node (lf 188431) (lf 95669054717976) (lf 188431) (lf 188431)) (node (lf 7047094341) (lf 105014367191076) (lf 7047094341) (lf 7047094341)) (node (lf 7852679219) (lf 7231889370199221420052) (lf 7852679219) (lf 7852679219)) (node (lf 3408241) (lf 1099005866923688040) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221666949) (lf 819744752848519196) (lf 13221666949) (lf 13221666949)) (node (lf 10920940892388331929608) (lf 9298275998224501112872) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14564368581) (lf 1044942878508122180) (lf 14564368581) (lf 14564368581)) (node (lf 16846315707) (lf 90167201890340) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301723143) (lf 954870335869190202) (lf 5301723143) (lf 5301723143)) (node (lf 11289668611578869858322) (lf 8265123247394833252438) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1827023) (lf 882786895388639240) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 118760543928368) (lf 3293461) (lf 3293461))) (node (node (lf 14429642899) (lf 9150341744470226436112) (lf 14429642899) (lf 14429642899)) (node (lf 12685107357) (lf 1098983321835044876) (lf 12685107357) (lf 12685107357)) (node (lf 991337) (lf 1044950569250865160) (lf 991337) (lf 991337)) (node (lf 3162439) (lf 8560199085085080240196) (lf 3162439) (lf 3162439))) (node (node (lf 1826959) (lf 1008922871206674456) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 882810541734133802) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867123) (lf 7748434233061047418900) (lf 68727597867123) (lf 68727597867123)) (lf 3539321))) (node (node (node (lf 13745036271623) (lf 107213927809064) (lf 13745036271623) (lf 13745036271623)) (node (lf 129204361732267) (lf 1117005968829251662) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311441649815) (lf 111057050402890) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249050813) (lf 91266713255974) (lf 17249050813) (lf 17249050813))) (node (node (lf 44533509398541) (lf 1135020368882270286) (lf 44533509398541) (lf 44533509398541)) (node (lf 1548437) (lf 122604941836296) (lf 1548437) (lf 1548437)) (node (lf 1876163) (lf 1044925280483049480) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 1099005860212703280) (lf 3490079) (lf 3490079))) (node (node (lf 6107127819) (lf 9150368766067990708240) (lf 6107127819) (lf 6107127819)) (node (lf 21475229728) (lf 105013293219860) (lf 21475229728) (lf 21475229728)) (node (lf 7181262891) (lf 765688907835981836) (lf 7181262891) (lf 7181262891)) (node (lf 3391829) (lf 1098986069003436100) (lf 3391829) (lf 3391829))) (node (node (lf 123156108116112) (lf 819749700650844188) (lf 123156108116112) (lf 123156108116112)) (node (lf 1071978770998051014) (lf 122608700391472) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980549861) (lf 972886381095862292) (lf 16980549861) (lf 16980549861)) (lf 95668450910254)))) (node (node (node (node (lf 1106053) (lf 981874338628845584) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 9150566931048665137180) (lf 1368103) (lf 1368103)) (node (lf 102158438020455122562727954) (lf 1044940128856637490) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528440393833) (lf 747687705345048612) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13624254603) (lf 123156846370912) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 9298113871936450363438) (lf 26941189349415) (lf 26941189349415)) (node (lf 12765696389844703002650) (lf 1044950569250971730) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1958111) (lf 118758664699946) (lf 1958111) (lf 1958111))) (node (node (lf 14161191059) (lf 1135030264486920288) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 127550328922120) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564517) (lf 945853783786012680) (lf 7852564517) (lf 7852564517)) (node (lf 3227955) (lf 1098997068280528946) (lf 3227955) (lf 3227955))) (node (node (lf 10478020867438799912972) (lf 9150566924451595370512) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 118211393151111) (lf 1004410480049553444) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040714415) (lf 1044953870201847820) (lf 16040714415) (lf 16040714415)) (node (lf 3162467) (lf 1044950569250865232) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2483101701) (lf 116561319460888) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 8264979106917989695528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135043605) (lf 909834889686761540) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249018089) (lf 846766897147379748) (lf 17249018089) (lf 17249018089))) (node (node (lf 9731940485) (lf 927848737836482614) (lf 9731940485) (lf 9731940485)) (node (lf 3288719401) (lf 8265123242996786741326) (lf 3288719401) (lf 3288719401)) (node (lf 2072789) (lf 134148204101727) (lf 2072789) (lf 2072789)) (node (lf 3178765) (lf 1044938474622779440) (lf 3178765) (lf 3178765))) (node (node (lf 14295408787) (lf 6862891436130552741904) (lf 14295408787) (lf 14295408787)) (node (lf 7010609527555859234970) (lf 1004410478438940684) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577798375) (lf 945864778902454280) (lf 16577798375) (lf 16577798375)) (node (lf 3375425) (lf 1098997068951617596) (lf 3375425) (lf 3375425))) (node (node (lf 1319063) (lf 116559775957016) (lf 1319063) (lf 1319063)) (node (lf 1477237857751449668) (lf 105014500917286) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 7718199347) (lf 882786895388868628) (lf 7718199347) (lf 7718199347)) (lf 3506545))) (node (node (node (lf 1006706695) (lf 927848736091652124) (lf 1006706695) (lf 1006706695)) (node (lf 15637749927) (lf 1008901985586118702) (lf 15637749927) (lf 15637749927)) (node (lf 119311307415701) (lf 107759388057668) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298289549712696230074) (lf 118758262538276) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745239183) (lf 1008913531397734458) (lf 11745239183) (lf 11745239183)) (node (lf 12550824083) (lf 9298167937122211463254) (lf 12550824083) (lf 12550824083)) (node (lf 1585320401457250336) (lf 118757188075528) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473689) (lf 1044946171204288560) (lf 3473689) (lf 3473689))) (node (node (lf 963870385950048390) (lf 837764098355052560) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12684992669) (lf 860278798225293332) (lf 12684992669) (lf 12684992669)) (node (lf 136355080093924) (lf 14496399368) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162443) (lf 118760409792580) (lf 3162443) (lf 3162443))) (node (node (lf 2214830097) (lf 1008926169741606936) (lf 2214830097) (lf 2214830097)) (node (lf 1663117) (lf 93464864358442) (lf 1663117) (lf 1663117)) (node (lf 13724936103172250681444) (lf 846758099175309332) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3416479))) (node (node (node (lf 1677860873) (lf 963862690173468712) (lf 1677860873) (lf 1677860873)) (node (lf 6862972516324592599178) (lf 1117009267364134996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8191327264458147414166) (lf 111063493083210) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007711) (lf 9002812839971183280166) (lf 1007711) (lf 1007711))) (node (node (lf 82209907429036952849072136) (lf 981901280086278228) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2007189) (lf 90166329114632) (lf 2007189) (lf 2007189)) (node (lf 1892547) (lf 91264834125832) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 882803388868755506) (lf 3227941) (lf 3227941))) (node (node (lf 12550643867) (lf 9297978747454954586128) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 945837291984273428) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 76971183046668) (lf 16846250155) (lf 16846250155)) (node (lf 3408215) (lf 118760544010310) (lf 3408215) (lf 3408215))) (node (node (lf 352291) (lf 981879287236476956) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 6375997488) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 7748542319452104507412) (lf 2023543) (lf 2023543)) (lf 119857706909763)))) (node (node (node (node (lf 1597573) (lf 1116982327450206224) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 819749701456150568) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211795902611) (lf 1098983324385181746) (lf 118211795902611) (lf 118211795902611)) (node (lf 206716307161192) (lf 90165322580004) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 13624500363) (lf 138550009159804) (lf 13624500363) (lf 13624500363)) (node (lf 61026049777679) (lf 9298086854736732602422) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698569883) (lf 127557845901416) (lf 14698569883) (lf 14698569883)) (node (lf 17249050849) (lf 8560172049193664806954) (lf 17249050849) (lf 17249050849))) (node (node (lf 14161240211) (lf 94567663861776) (lf 14161240211) (lf 14161240211)) (node (lf 16644489384) (lf 134148203995144) (lf 16644489384) (lf 16644489384)) (node (lf 15638241445) (lf 882808885621522440) (lf 15638241445) (lf 15638241445)) (node (lf 3359031) (lf 882808886426894396) (lf 3359031) (lf 3359031))) (node (node (lf 103914386137229) (lf 94568469200920) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035945575395639430) (lf 105014366961700) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726385) (lf 738671705970737172) (lf 7315726385) (lf 7315726385)) (node (lf 3342691) (lf 134154915053648) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4630618117) (lf 136352529055768) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 9150512894450206359592) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564368595) (lf 107758515519556) (lf 14564368595) (lf 14564368595)) (node (lf 8389615707) (lf 8560172045895129923620) (lf 8389615707) (lf 8389615707))) (node (node (lf 11610988677) (lf 981891933365026870) (lf 11610988677) (lf 11610988677)) (node (lf 3288719377) (lf 9298167932724164952142) (lf 3288719377) (lf 3288719377)) (node (lf 1826911) (lf 846753699786227720) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 107757508788272) (lf 3326221) (lf 3326221))) (node (node (lf 954848892909928580) (lf 9297861653864642740240) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 122604942393356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911015) (lf 1098987168514752520) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 891820483728162884) (lf 3506497) (lf 3506497))) (node (node (lf 1269911) (lf 138550008840216) (lf 1269911) (lf 1269911)) (node (lf 12175256455500754599946) (lf 882796792805621798) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662515) (lf 118757188304916) (lf 16443662515) (lf 16443662515)) (lf 3277173))) (node (node (node (lf 2617434119) (lf 963877533110681628) (lf 2617434119) (lf 2617434119)) (node (lf 32438747488267) (lf 954863188104085558) (lf 32438747488267) (lf 32438747488267)) (node (lf 9002984002601856041108) (lf 1099000917779185732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329366077) (lf 1098968476817391652) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745222791) (lf 954876383787122766) (lf 11745222791) (lf 11745222791)) (node (lf 1548467) (lf 105013293342740) (lf 1548467) (lf 1548467)) (node (lf 1153045214564909216) (lf 747687700647411720) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375389) (lf 7248412720) (lf 3375389) (lf 3375389))) (node (node (lf 1261025489527685140) (lf 1008900884195442704) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1564859) (lf 860290892853379092) (lf 1564859) (lf 1564859)) (node (lf 136355080093864) (lf 134148204101640) (lf 136355080093864) (lf 136355080093864)) (node (lf 3342667) (lf 972892981386952772) (lf 3342667) (lf 3342667))) (node (node (lf 270361) (lf 1135043453861691416) (lf 270361) (lf 270361)) (node (lf 44535523139655) (lf 1044940128319766570) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936103172250566740) (lf 882786896194338836) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3383707))) (node (node (node (lf 1138699) (lf 1134999476013858856) (lf 1138699) (lf 1138699)) (node (lf 8633913991695749628042) (lf 1008926174841929818) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709622509781) (lf 115461539381328) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105595) (lf 972885282792177702) (lf 2105595) (lf 2105595))) (node (node (lf 87970662170764) (lf 981902379597906006) (lf 87970662170764) (lf 87970662170764)) (node (lf 1098981675118133396) (lf 107758515421192) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1990851) (lf 103358119936008) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 9002902918560800620594) (lf 3162407) (lf 3162407))) (node (node (lf 12550627467) (lf 7822347307946563190800) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 1044916484390510612) (lf 1663171) (lf 1663171)) (node (lf 1639378441399517284) (lf 801717704855011340) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3391835) (lf 972892981521170502) (lf 3391835) (lf 3391835))) (node (node (lf 1400995) (lf 7822203199355556839452) (lf 1400995) (lf 1400995)) (node (lf 53331750412305) (lf 14496292912) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 81371108868116) (lf 8121147447) (lf 8121147447)) (lf 734172510832263184)))) (node (node (node (node (lf 1204363) (lf 89620666875928) (lf 1204363) (lf 1204363)) (node (lf 96218610196615) (lf 963864889532268584) (lf 96218610196615) (lf 96218610196615)) (node (lf 8043744303020015894674) (lf 909832140706365500) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130793) (lf 90167201628196) (lf 16712130793) (lf 16712130793))) (node (node (lf 9887580933094851559428) (lf 963865988708352046) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 8265096210403906191418) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101288605) (lf 14496399455) (lf 15101288605) (lf 15101288605)) (node (lf 3187075) (lf 1098971775352045610) (lf 3187075) (lf 3187075))) (node (node (lf 15944596496403) (lf 963849490866044944) (lf 15944596496403) (lf 15944596496403)) (node (lf 32439015923739) (lf 860277698176778252) (lf 32439015923739) (lf 32439015923739)) (node (lf 1099005867796758692) (lf 1044938474622779400) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3359035) (lf 8560181066288524214332) (lf 3359035) (lf 3359035))) (node (node (lf 778273) (lf 1116978477548142616) (lf 778273) (lf 778273)) (node (lf 4765294601) (lf 118758262431780) (lf 4765294601) (lf 4765294601)) (node (lf 1657385143260479536) (lf 738671709997269012) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3309933) (lf 1044953874899468370) (lf 3309933) (lf 3309933)))) (node (node (node (lf 10000375941) (lf 94568469258268) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 8265123222106065813544) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916741) (lf 1004418178778546244) (lf 14295916741) (lf 14295916741)) (node (lf 16980599019) (lf 972886382169604132) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154255887) (lf 1135014320695902262) (lf 3154255887) (lf 3154255887)) (node (lf 401425) (lf 9150566961834990714964) (lf 401425) (lf 401425)) (node (lf 778319) (lf 1098955282677071880) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 107759387836464) (lf 3178773) (lf 3178773))) (node (node (lf 3691192343) (lf 6862945479326081286160) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860061) (lf 1044940126306500620) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076870068535266164902) (lf 127550328799240) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227973) (lf 891820485607211076) (lf 3227973) (lf 3227973))) (node (node (lf 1237135) (lf 981897974504865816) (lf 1237135) (lf 1237135)) (node (lf 14698537163) (lf 105014501408806) (lf 14698537163) (lf 14698537163)) (node (lf 16846315699) (lf 7231925398996240449556) (lf 16846315699) (lf 16846315699)) (lf 3424633))) (node (node (node (lf 11208417415) (lf 1116999920441557020) (lf 11208417415) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 1116994973712973882) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104422856248573974) (lf 1044943978019749958) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1711436586065690684) (lf 801731996492890150) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1187857) (lf 981897981551394894) (lf 1187857) (lf 1187857)) (node (lf 12685041813) (lf 115461539487826) (lf 12685041813) (lf 12685041813)) (node (lf 106994141370981130044981282) (lf 891802890870751240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 127557845188656) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 6862972500923845558288) (lf 1269787) (lf 1269787)) (node (lf 175925887369248) (lf 891817739512496148) (lf 175925887369248) (lf 175925887369248)) (node (lf 8255283307) (lf 666609716033650700) (lf 8255283307) (lf 8255283307)) (node (lf 3162451) (lf 118760410021956) (lf 3162451) (lf 3162451))) (node (node (lf 794657) (lf 8264898035527627112476) (lf 794657) (lf 794657)) (node (lf 131405532717255) (lf 105015977410608) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662549) (lf 882786898073387028) (lf 16443662549) (lf 16443662549)) (lf 3539327))) (node (node (node (lf 5033271307) (lf 102266125443130) (lf 5033271307) (lf 5033271307)) (node (lf 103915460010125) (lf 7822239238048180518958) (lf 103915460010125) (lf 103915460010125)) (node (lf 1117015867454570708) (lf 14967046224) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2105535) (lf 909818391442309158) (lf 2105535) (lf 2105535))) (node (node (lf 1812111379) (lf 1135024766928781398) (lf 1812111379) (lf 1812111379)) (node (lf 65424633258007) (lf 122609103093768) (lf 65424633258007) (lf 65424633258007)) (node (lf 7315726437) (lf 5369102344) (lf 7315726437) (lf 7315726437)) (node (lf 3424553) (lf 945853783786258482) (lf 3424553) (lf 3424553))) (node (node (lf 1286173) (lf 9298086833846011674640) (lf 1286173) (lf 1286173)) (node (lf 15369674949) (lf 1098959680724262932) (lf 15369674949) (lf 15369674949)) (node (lf 7449960495) (lf 8560172032700990390284) (lf 7449960495) (lf 7449960495)) (node (lf 3318163) (lf 1044943972449714246) (lf 3318163) (lf 3318163))) (node (node (lf 1315106069458231330) (lf 8043708243428550230044) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 663569) (lf 7248535600) (lf 663569) (lf 663569)) (node (lf 16712130791) (lf 1098997066267262996) (lf 16712130791) (lf 16712130791)) (lf 819744752043212816))))) (node (node (node (node (node (lf 286725) (lf 954870333050617872) (lf 286725) (lf 286725)) (node (lf 15369314469) (lf 8043744272225569259548) (lf 15369314469) (lf 15369314469)) (node (lf 102158438020456222141603906) (lf 945860937054306354) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 7453232293481722200100) (lf 16577650871) (lf 16577650871))) (node (node (lf 9597722763) (lf 117659288232022) (lf 9597722763) (lf 9597722763)) (node (lf 846771849111306380) (lf 8265069182209072152622) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 136354476007636) (lf 134148203995216) (lf 136354476007636) (lf 136354476007636)) (node (lf 2023663) (lf 846770192460939306) (lf 2023663) (lf 2023663))) (node (node (lf 10134659219) (lf 1135026965952036954) (lf 10134659219) (lf 10134659219)) (node (lf 12282388647) (lf 14496292872) (lf 12282388647) (lf 12282388647)) (node (lf 7315693637) (lf 134148203610120) (lf 7315693637) (lf 7315693637)) (node (lf 3326251) (lf 8560235103986494619698) (lf 3326251) (lf 3326251))) (node (node (lf 10477894764999764770828) (lf 8265105194513416765456) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5839118407) (lf 860290893927120932) (lf 5839118407) (lf 5839118407)) (node (lf 16040943791) (lf 1044912086343876620) (lf 16040943791) (lf 16040943791)) (node (lf 3490145) (lf 118760812675146) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1089541) (lf 95668450738200) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447522) (lf 7822203205952626606120) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327135158341) (lf 105015977803836) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114409) (lf 846766895268331556) (lf 16712114409) (lf 16712114409))) (node (node (lf 86321394720907) (lf 1135014320159031342) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 8265096221399022469198) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1843413) (lf 1099005865245966440) (lf 1843413) (lf 1843413)) (node (lf 3326211) (lf 891816085010481200) (lf 3326211) (lf 3326211))) (node (node (lf 10182981044251920580612) (lf 6198808649475800924176) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 138001394393259) (lf 860290892316508172) (lf 138001394393259) (lf 138001394393259)) (node (lf 7986798631) (lf 107759387836424) (lf 7986798631) (lf 7986798631)) (node (lf 3244349) (lf 972892980850081852) (lf 3244349) (lf 3244349))) (node (node (lf 778263) (lf 100067101294616) (lf 778263) (lf 778263)) (node (lf 5436383241) (lf 90167202013220) (lf 5436383241) (lf 5436383241)) (node (lf 7986896979) (lf 7453250299084138692628) (lf 7986896979) (lf 7986896979)) (node (lf 3441009) (lf 134154915053676) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221798021) (lf 878301993364799516) (lf 13221798021) (lf 13221798021)) (node (lf 10920940892388331913224) (lf 819750801236213806) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16443449557) (lf 1044942872669577284) (lf 16443449557) (lf 16443449557)) (node (lf 16846250203) (lf 1098968476817162276) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301985295) (lf 963872585778118714) (lf 5301985295) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 9150566962934502342742) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1843297) (lf 891794094777597960) (lf 1843297) (lf 1843297)) (node (lf 3326229) (lf 1044943972181000240) (lf 3326229) (lf 3326229))) (node (node (lf 12282159239) (lf 9297915697060171284496) (lf 12282159239) (lf 12282159239)) (node (lf 16980091067) (lf 1098955282677751820) (lf 16980091067) (lf 16980091067)) (node (lf 8121032745) (lf 115455969345544) (lf 8121032745) (lf 8121032745)) (node (lf 3375433) (lf 909834884116725828) (lf 3375433) (lf 3375433))) (node (node (lf 8191210140627507527822) (lf 1135023662652096536) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478159274122) (lf 1004410480452206634) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727329415253) (lf 972875385979420692) (lf 68727329415253) (lf 68727329415253)) (lf 3187075))) (node (node (node (lf 1677795335) (lf 783718705078321192) (lf 1677795335) (lf 1677795335)) (node (lf 129205167038635) (lf 1135020367338766414) (lf 129205167038635) (lf 129205167038635)) (node (lf 135804116164807) (lf 122609103142986) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549821) (lf 1098969576328527910) (lf 16980549821) (lf 16980549821))) (node (node (lf 44533509398537) (lf 963886879429279828) (lf 44533509398537) (lf 44533509398537)) (node (lf 2007229) (lf 81370235961352) (lf 2007229) (lf 2007229)) (node (lf 1876131) (lf 90167201529864) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 134148204101680) (lf 3522847) (lf 3522847))) (node (node (lf 6107389979) (lf 9297942718657935556624) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 81370236452884) (lf 1597507) (lf 1597507)) (node (lf 16040943819) (lf 846753699786522636) (lf 16040943819) (lf 16040943819)) (node (lf 3424597) (lf 7748542346939895201862) (lf 3424597) (lf 3424597))) (node (node (lf 1335331) (lf 927836091707932700) (lf 1335331) (lf 1335331)) (node (lf 999912930287337614) (lf 108864469516336) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549845) (lf 891794097328144404) (lf 16980549845) (lf 16980549845)) (lf 107214597963811)))) (node (node (node (node (lf 1138821) (lf 981891930814890000) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 9298140883638609985564) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438020456222074355730) (lf 1044932977064927282) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1693419988264583272) (lf 846766893926055972) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11476787339) (lf 123158389948512) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 8043744282121173909550) (lf 26941189316623) (lf 26941189316623)) (node (lf 12765696389844702937114) (lf 1044957723190165586) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1958079) (lf 6936777505910978658346) (lf 1958079) (lf 1958079))) (node (node (lf 12013723795) (lf 1135043458626453624) (lf 12013723795) (lf 12013723795)) (node (lf 1499305) (lf 7248535560) (lf 1499305) (lf 1499305)) (node (lf 6778560549) (lf 1044932977064558600) (lf 6778560549) (lf 6778560549)) (node (lf 3277107) (lf 1044932977333436466) (lf 3277107) (lf 3277107))) (node (node (lf 10537361557) (lf 9298140877041540218896) (lf 10537361557) (lf 10537361557)) (node (lf 1035945575865442498) (lf 891817740586237988) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1076488969238724782) (lf 118756651925516) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3228003) (lf 1098993765584617552) (lf 3228003) (lf 3228003)))) (node (node (node (lf 4630585349) (lf 123156241842200) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 9150422822457658785832) (lf 1384489) (lf 1384489)) (node (lf 1531287650685304900) (lf 909834883244310596) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712016089) (lf 7305793448880598712356) (lf 16712016089) (lf 16712016089))) (node (node (lf 95118293082253) (lf 954863187500105782) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189333009) (lf 9150566958536455831630) (lf 26941189333009) (lf 26941189333009)) (node (lf 1745053) (lf 666609712007053320) (lf 1745053) (lf 1745053)) (node (lf 3244301) (lf 103361341259824) (lf 3244301) (lf 3244301))) (node (node (lf 10537312389) (lf 7600761199080276983824) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029098) (lf 1004411577950584844) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638257863) (lf 118760543928328) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 1044938474891575356) (lf 3408193) (lf 3408193))) (node (node (lf 1319055) (lf 117659287601176) (lf 1319055) (lf 1319055)) (node (lf 1477237857080344584) (lf 860285396503117862) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 16577896691) (lf 909808493555744788) (lf 16577896691) (lf 16577896691)) (lf 3539313))) (node (node (node (lf 2617319431) (lf 954852741669879836) (lf 2617319431) (lf 2617319431)) (node (lf 15637749925) (lf 1116988376643207214) (lf 15637749925) (lf 15637749925)) (node (lf 16443416773) (lf 122608700719172) (lf 16443416773) (lf 16443416773)) (node (lf 2072701) (lf 1098997067341004836) (lf 2072701) (lf 2072701))) (node (node (lf 13892722831) (lf 1135009371618508858) (lf 13892722831) (lf 13892722831)) (node (lf 16308986035) (lf 9150593986731289870426) (lf 16308986035) (lf 16308986035)) (node (lf 1585320401457250336) (lf 1044916484389896200) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490073) (lf 115454224498736) (lf 3490073) (lf 3490073))) (node (node (lf 13745439023113) (lf 927836090902626320) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091053) (lf 860280997248581652) (lf 16980091053) (lf 16980091053)) (node (lf 1117020816129425576) (lf 134154915053576) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3244363) (lf 1044942872669454404) (lf 3244363) (lf 3244363))) (node (node (lf 270365) (lf 1117012562409111576) (lf 270365) (lf 270365)) (node (lf 1613965) (lf 945860936517435434) (lf 1613965) (lf 1613965)) (node (lf 13724936103172250681428) (lf 972880883537641492) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3441021))) (node (node (node (lf 2751602697) (lf 981877088682983464) (lf 2751602697) (lf 2751602697)) (node (lf 8633913991695816810658) (lf 981902378054402134) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9076798002144061571222) (lf 111057922941002) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974959) (lf 846767994779959334) (lf 974959) (lf 974959))) (node (node (lf 87970662170764) (lf 1008922875703066708) (lf 87970662170764) (lf 87970662170764)) (node (lf 12684927125) (lf 122606552645640) (lf 12684927125) (lf 12684927125)) (node (lf 1892515) (lf 1044926379994693640) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 8560172053591711318066) (lf 3260709) (lf 3260709))) (node (node (lf 14698127515) (lf 7600896307069098344464) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 118760074805268) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 118756651433996) (lf 15772246187) (lf 15772246187)) (node (lf 3424599) (lf 1044943972181082182) (lf 3424599) (lf 3424599))) (node (node (lf 417827) (lf 1008900885000749084) (lf 417827) (lf 417827)) (node (lf 6510223439) (lf 14965932080) (lf 6510223439) (lf 6510223439)) (node (lf 8121147507) (lf 945837291111841812) (lf 8121147507) (lf 8121147507)) (lf 123158389325859)))) (node (node (node (node (lf 1138823) (lf 1116999919636250640) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 837764099965665320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605361377491) (lf 882810542942093372) (lf 133605361377491) (lf 133605361377491)) (node (lf 206716307144808) (lf 945846087204601892) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1155085) (lf 819750800632234030) (lf 1155085) (lf 1155085)) (node (lf 11142049619144025096206) (lf 8265096208204882935862) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 16846119115) (lf 127557845188703) (lf 16846119115) (lf 16846119115)) (node (lf 17249018081) (lf 882798992701292586) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161436819) (lf 783705503086870544) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 134155384815624) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 891816085010481160) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 972885284268572732) (lf 3424567) (lf 3424567))) (node (node (lf 10537312397) (lf 954848888546885656) (lf 10537312397) (lf 10537312397)) (node (lf 8486466157489704943750) (lf 90166329475108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315529777) (lf 7231862348601457147924) (lf 7315529777) (lf 7315529777)) (node (lf 3178861) (lf 127550597431376) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2483200005) (lf 138549404860440) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 8265096200508301541416) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311307530437) (lf 122608700489796) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389615675) (lf 882795694166409252) (lf 8389615675) (lf 8389615675))) (node (node (lf 11611119757) (lf 1008906383028650038) (lf 11611119757) (lf 11611119757)) (node (lf 3288670225) (lf 8043744303011894837332) (lf 3288670225) (lf 3288670225)) (node (lf 794719) (lf 76971182751752) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 945863679390810160) (lf 3457297) (lf 3457297))) (node (node (lf 1237015) (lf 774711504548462608) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 945832893937762316) (lf 1548349) (lf 1548349)) (node (lf 16577781959) (lf 1098989367538040840) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 7748524331441874059332) (lf 3522881) (lf 3522881))) (node (node (lf 1269903) (lf 954858784151683096) (lf 1269903) (lf 1269903)) (node (lf 12175328513094792527882) (lf 909832139229970470) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880275) (lf 1044916484390125588) (lf 16577880275) (lf 16577880275)) (lf 3309941))) (node (node (node (lf 4765048839) (lf 981874339434151964) (lf 4765048839) (lf 4765048839)) (node (lf 58827831894059) (lf 1008906383632629814) (lf 58827831894059) (lf 58827831894059)) (node (lf 1761367) (lf 108858027147334) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756268) (lf 765703199339659302) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 13892706439) (lf 963883580894396494) (lf 13892706439) (lf 13892706439)) (node (lf 1466533) (lf 105014367084580) (lf 1466533) (lf 1466533)) (node (lf 942181) (lf 90163174998024) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 134148203872304) (lf 3391773) (lf 3391773))) (node (node (lf 1261021641035644936) (lf 1116987275252531216) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1564855) (lf 882810540257738772) (lf 1564855) (lf 1564855)) (node (lf 136355080077480) (lf 6051198665889813790732) (lf 136355080077480) (lf 136355080077480)) (node (lf 3359055) (lf 8560235113882099269700) (lf 3359055) (lf 3359055))) (node (node (lf 6509830169) (lf 774711505353768988) (lf 6509830169) (lf 6509830169)) (node (lf 61028197556295) (lf 105014769844266) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905641320661) (lf 7748515297854340235284) (lf 136905641320661) (lf 136905641320661)) (lf 3408255))) (node (node (node (lf 1006739467) (lf 95669055676462) (lf 1006739467) (lf 1006739467)) (node (lf 103915460059301) (lf 1117015864433901664) (lf 103915460059301) (lf 103915460059301)) (node (lf 136903762043093) (lf 115455096930384) (lf 136903762043093) (lf 136903762043093)) (node (lf 2105591) (lf 8560172046994641551398) (lf 2105591) (lf 2105591))) (node (node (lf 10738606222) (lf 1008923975214694486) (lf 10738606222) (lf 10738606222)) (node (lf 1499191) (lf 122608700391432) (lf 1499191) (lf 1499191)) (node (lf 1990819) (lf 107756703318024) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 909824986633027634) (lf 3211559) (lf 3211559))) (node (node (lf 14698111115) (lf 8043708236831480463376) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 1044957719029415956) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 9002812825677532119052) (lf 1957999) (lf 1957999)) (node (lf 3440987) (lf 9002956972751445442630) (lf 3440987) (lf 3440987))) (node (node (lf 1466531) (lf 9297942725255005323292) (lf 1466531) (lf 1466531)) (node (lf 5436465169) (lf 14967046192) (lf 5436465169) (lf 5436465169)) (node (lf 7986798647) (lf 1098959680724140052) (lf 7986798647) (lf 7986798647)) (lf 756694357259911184)))) (node (node (node (node (lf 1335435) (lf 107212852920344) (lf 1335435) (lf 1335435)) (node (lf 127005338443943) (lf 981879288041783336) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929188018558074372242) (lf 103360469008444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303956283625) (lf 1098968476816900132) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1206973497100812292) (lf 981880387217866798) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 131403384971431) (lf 9298113878533520130106) (lf 131403384971431) (lf 131403384971431)) (node (lf 1794261) (lf 14967046252) (lf 1794261) (lf 1794261)) (node (lf 3260675) (lf 846774590507466800) (lf 3260675) (lf 3260675))) (node (node (lf 46731190509587) (lf 981863889643962384) (lf 46731190509587) (lf 46731190509587)) (node (lf 67623924949035) (lf 860278797688422412) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892455) (lf 891820483057057800) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 118759872921660) (lf 3391803) (lf 3391803))) (node (node (lf 221207) (lf 94569274605592) (lf 221207) (lf 221207)) (node (lf 7047094343) (lf 1044940127917113380) (lf 7047094343) (lf 7047094343)) (node (lf 1657385142991847472) (lf 747678905225494548) (lf 1657385142991847472) (lf 1657385142991847472)) (node (lf 3342701) (lf 118761349546066) (lf 3342701) (lf 3342701)))) (node (node (node (lf 11074117765) (lf 94568940011548) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128485) (lf 9150566937645734903848) (lf 57727649128485) (lf 57727649128485)) (node (lf 16443416787) (lf 118760410701892) (lf 16443416787) (lf 16443416787)) (node (lf 16980599003) (lf 8560181053094384680996) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301739535) (lf 927843788759089210) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 9150593983432754987092) (lf 1466419) (lf 1466419)) (node (lf 1843423) (lf 738671705165299720) (lf 1843423) (lf 1843423)) (node (lf 3195157) (lf 1098986069003108400) (lf 3195157) (lf 3195157))) (node (node (lf 5838675991) (lf 7822176171160722800656) (lf 5838675991) (lf 5838675991)) (node (lf 8389107741) (lf 1044912086343999500) (lf 8389107741) (lf 8389107741)) (node (lf 1908841) (lf 7248412680) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 9002902928456405270596) (lf 3260741) (lf 3260741))) (node (node (lf 1564823) (lf 1008919572671741976) (lf 1564823) (lf 1564823)) (node (lf 15772278987) (lf 1098983323579875366) (lf 15772278987) (lf 15772278987)) (node (lf 16309182643) (lf 7305712375291212873748) (lf 16309182643) (lf 16309182643)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 1134996726765027356) (lf 13355901063) (lf 13355901063)) (node (lf 10994736881380117200906) (lf 954876382243618894) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311441748167) (lf 1044943972181205062) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599029) (lf 846767993437683750) (lf 16980599029) (lf 16980599029))) (node (node (lf 9346855575561) (lf 1008919577168183374) (lf 9346855575561) (lf 9346855575561)) (node (lf 12013838485) (lf 14497079391) (lf 12013838485) (lf 12013838485)) (node (lf 1892581) (lf 909817289648668680) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 14496399408) (lf 3522845) (lf 3522845))) (node (node (lf 3959660571) (lf 7822203192758487072784) (lf 3959660571) (lf 3959660571)) (node (lf 21475328048) (lf 891794096455729172) (lf 21475328048) (lf 21475328048)) (node (lf 7315742795) (lf 738667307924226060) (lf 7315742795) (lf 7315742795)) (node (lf 3227987) (lf 1098997069488488516) (lf 3227987) (lf 3227987))) (node (node (lf 10805813393) (lf 9150341751067296202780) (lf 10805813393) (lf 10805813393)) (node (lf 113813078204559) (lf 103360468844592) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980582645) (lf 9002893894868871446548) (lf 16980582645) (lf 16980582645)) (lf 89619861889040))) (node (node (node (lf 2885804043) (lf 113261241720910) (lf 2885804043) (lf 2885804043)) (node (lf 846771849111306380) (lf 7822257252446690033710) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123159866687700) (lf 127556167467088) (lf 123159866687700) (lf 123159866687700)) (node (lf 2056439) (lf 9002920926362240368678) (lf 2056439) (lf 2056439))) (node (node (lf 3422724115) (lf 1008926174237950042) (lf 3422724115) (lf 3422724115)) (node (lf 65424633159703) (lf 6375997448) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852597349) (lf 115454224236552) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 118759201833010) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 8043735258429244735504) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295801989) (lf 860278799299035172) (lf 14295801989) (lf 14295801989)) (node (lf 7449927759) (lf 882782500026875916) (lf 7449927759) (lf 7449927759)) (node (lf 3375457) (lf 118760812445770) (lf 3375457) (lf 3375457))) (node (node (lf 10773348921001831055364) (lf 8265069172313467502620) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6510223377) (lf 134153237332016) (lf 6510223377) (lf 6510223377)) (node (lf 16712130775) (lf 1044916484659019796) (lf 16712130775) (lf 16712130775)) (lf 837759150552727568))))) (node (node (node (node (node (lf 155659) (lf 963859940119330832) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 8265105201110486532124) (lf 15369347237) (lf 15369347237)) (node (lf 102157552558725185994768402) (lf 118760075051058) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9150697582724241866934) (lf 747687703466000420) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10403029131) (lf 117660831809622) (lf 10403029131) (lf 10403029131)) (node (lf 103365704188044) (lf 8265096203806836424750) (lf 103365704188044) (lf 103365704188044)) (node (lf 1794139) (lf 118761350226002) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 882798990016774186) (lf 2023647) (lf 2023647))) (node (node (lf 10403094675) (lf 1117015865977405536) (lf 10403094675) (lf 10403094675)) (node (lf 12282290327) (lf 14967046152) (lf 12282290327) (lf 12282290327)) (node (lf 7315693605) (lf 882803388063301640) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 1044953872751984690) (lf 3359023) (lf 3359023))) (node (node (lf 10478020867438799962132) (lf 9150548910053085855760) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 98531217821735768159698950) (lf 882810541331480612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911055) (lf 76973062357004) (lf 16040911055) (lf 16040911055)) (node (lf 3514795) (lf 9003056054142271029322) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 102265520603160) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 9150368779262130241576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734814781461) (lf 1098983325056270396) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114393) (lf 972880884611383332) (lf 16712114393) (lf 16712114393))) (node (node (lf 9731940491) (lf 837769597188259894) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176664227982) (lf 8043744299713359953998) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2072801) (lf 1099005860212703327) (lf 2072801) (lf 2072801)) (node (lf 3350935) (lf 103359462211632) (lf 3350935) (lf 3350935))) (node (node (lf 10182981046450943836164) (lf 774704907478597648) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102816351084699) (lf 882810539720867852) (lf 102816351084699) (lf 102816351084699)) (node (lf 6912794663) (lf 1098986069003108360) (lf 6912794663) (lf 6912794663)) (node (lf 3277117) (lf 1044953873423073340) (lf 3277117) (lf 3277117))) (node (node (lf 10551960966120767406094) (lf 102266124582936) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 7046995977) (lf 1098983323445657636) (lf 7046995977) (lf 7046995977)) (node (lf 7986896947) (lf 801722100888240148) (lf 7986896947) (lf 7986896947)) (node (lf 3457393) (lf 1099005860212736104) (lf 3457393) (lf 3457393)))) (node (node (node (lf 882795696851353733) (lf 837759151358033948) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11342766245) (lf 837765199745728558) (lf 11342766245) (lf 11342766245)) (node (lf 14564368533) (lf 1044957722250641476) (lf 14564368533) (lf 14564368533)) (node (lf 16846250171) (lf 972892979239469092) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956875) (lf 981886984287633466) (lf 9731956875) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 9298140915524447191126) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 193520556818512) (lf 909808493555515400) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408153) (lf 108858899480624) (lf 3408153) (lf 3408153))) (node (node (lf 14429642887) (lf 783720902826508304) (lf 14429642887) (lf 14429642887)) (node (lf 103916399599773) (lf 860277698713649172) (lf 103916399599773) (lf 103916399599773)) (node (lf 860201) (lf 1098993765584617480) (lf 860201) (lf 860201)) (node (lf 3424585) (lf 9002920942854914785348) (lf 3424585) (lf 3424585))) (node (node (lf 1318945) (lf 981902372551442456) (lf 1318945) (lf 1318945)) (node (lf 1663173) (lf 909832139498405930) (lf 1663173) (lf 1663173)) (node (lf 68727597867093) (lf 8560090972305744085012) (lf 68727597867093) (lf 68727597867093)) (lf 3219847))) (node (node (node (lf 1677795333) (lf 819747502097350696) (lf 1677795333) (lf 1677795333)) (node (lf 102816082649227) (lf 963886880033259604) (lf 102816082649227) (lf 102816082649227)) (node (lf 118211661586583) (lf 118760812568650) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606975676) (lf 6936777503711955402790) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 82208726765350394861289480) (lf 963886881576763476) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1351829) (lf 122605478772744) (lf 1351829) (lf 1351829)) (node (lf 1925351) (lf 1098968476816801800) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 846774591849726002) (lf 3178789) (lf 3178789))) (node (node (lf 85232590957988797898440714) (lf 7896026197850478526480) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 565315) (lf 122605479264276) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 882782497342357516) (lf 16040943787) (lf 16040943787)) (node (lf 3490133) (lf 9002920943954426413126) (lf 3490133) (lf 3490133))) (node (node (lf 303139) (lf 954857689472204828) (lf 303139) (lf 303139)) (node (lf 1071978770998050958) (lf 111063492804656) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443547861) (lf 9002902902068126203924) (lf 16443547861) (lf 16443547861)) (lf 102265520676922)))) (node (node (node (node (lf 1204357) (lf 1008895936393117712) (lf 1204357) (lf 1204357)) (node (lf 30239724199943) (lf 9298167905236374257692) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410953392339) (lf 1044957721042681906) (lf 120410953392339) (lf 120410953392339)) (node (lf 1693419988264583272) (lf 882795691481890852) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11476885643) (lf 136350985904248) (lf 11476885643) (lf 11476885643)) (node (lf 25841409253391) (lf 8265123225404600696878) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698569931) (lf 115455969452114) (lf 14698569931) (lf 14698569931)) (node (lf 9445859000902036996286) (lf 846770193803214890) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161207443) (lf 702640708586242064) (lf 14161207443) (lf 14161207443)) (node (lf 2039991) (lf 14966161416) (lf 2039991) (lf 2039991)) (node (lf 16443580645) (lf 97863783038984) (lf 16443580645) (lf 16443580645)) (node (lf 3309875) (lf 9003056040948131495986) (lf 3309875) (lf 3309875))) (node (node (lf 103914386186381) (lf 9298167898639304491024) (lf 103914386186381) (lf 103914386186381)) (node (lf 963883583311200390) (lf 1004411579561197604) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449976937) (lf 1044912086612508684) (lf 7449976937) (lf 7449976937)) (node (lf 3260771) (lf 127557845188688) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1409392645) (lf 123158389325848) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 9297996775047603634216) (lf 26940786663461) (lf 26940786663461)) (node (lf 1531270608053633044) (lf 1004413780731969604) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9445854497302812360920) (lf 882795692287361060) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10537279629) (lf 954870335600754742) (lf 10537279629) (lf 10537279629)) (node (lf 3288719377) (lf 9298140911126400680014) (lf 3288719377) (lf 3288719377)) (node (lf 2072733) (lf 738667307118723080) (lf 2072733) (lf 2072733)) (node (lf 3260685) (lf 891820483057057840) (lf 3260685) (lf 3260685))) (node (node (lf 14295474325) (lf 8043483056850111528976) (lf 14295474325) (lf 14295474325)) (node (lf 9224227824150620029082) (lf 909832137485139980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638257831) (lf 1044943972181000200) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 9003056046445689634876) (lf 3440961) (lf 3440961))) (node (node (lf 1564833) (lf 123156845821976) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 860290894061338662) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 81369229557780) (lf 16846332147) (lf 16846332147)) (lf 3178869))) (node (node (node (lf 4764803079) (lf 954870333855924252) (lf 4764803079) (lf 4764803079)) (node (lf 127554691580068) (lf 1135002775152721966) (lf 127554691580068) (lf 127554691580068)) (node (lf 14295802005) (lf 1098986074036666436) (lf 14295802005) (lf 14295802005)) (node (lf 68727732084845) (lf 1044925280752042020) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11745222795) (lf 1135014320964337722) (lf 11745222795) (lf 11745222795)) (node (lf 16308920467) (lf 9298276025712291807322) (lf 16308920467) (lf 16308920467)) (node (lf 17248821465) (lf 81371108376584) (lf 17248821465) (lf 17248821465)) (node (lf 3522841) (lf 14496170032) (lf 3522841) (lf 3522841))) (node (node (lf 18143619751945) (lf 954857688666898448) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980091037) (lf 105013292957716) (lf 16980091037) (lf 16980091037)) (node (lf 128108541542568) (lf 127550597431304) (lf 128108541542568) (lf 128108541542568)) (node (lf 3260747) (lf 107759387934788) (lf 3260747) (lf 3260747))) (node (node (lf 6509830173) (lf 1135026961187029016) (lf 6509830173) (lf 6509830173)) (node (lf 13557596300) (lf 118760074985514) (lf 13557596300) (lf 13557596300)) (node (lf 13724918087124272316500) (lf 7305793440084505690132) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3539325))) (node (node (node (lf 2751668233) (lf 1008898686447255592) (lf 2751668233) (lf 2751668233)) (node (lf 8633859947400709554314) (lf 1008923975818674262) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9076798002144061472918) (lf 1098989372571549770) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974943) (lf 7453367402570055188518) (lf 974943) (lf 974943))) (node (node (lf 87970662170764) (lf 1008922877850550356) (lf 87970662170764) (lf 87970662170764)) (node (lf 16443220117) (lf 105014500835336) (lf 16443220117) (lf 16443220117)) (node (lf 1990891) (lf 93461709930504) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 882803390747803698) (lf 3309861) (lf 3309861))) (node (node (lf 12550627475) (lf 8264979093723850162192) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 118757188689940) (lf 1614019) (lf 1614019)) (node (lf 8389501035) (lf 1044912086343614476) (lf 8389501035) (lf 8389501035)) (node (lf 3490135) (lf 108858899562566) (lf 3490135) (lf 3490135))) (node (node (lf 1351843) (lf 1116987276057837596) (lf 1351843) (lf 1351843)) (node (lf 663631) (lf 115461539381296) (lf 663631) (lf 663631)) (node (lf 8121147495) (lf 118757188567060) (lf 8121147495) (lf 8121147495)) (lf 138551552344099)))) (node (node (node (node (lf 1204359) (lf 1134996725959720976) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 927836092513239080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605092909203) (lf 882808887433527356) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130805) (lf 118758262046756) (lf 16712130805) (lf 16712130805))) (node (node (lf 15944059559947) (lf 837765199141748782) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328842871013457934) (lf 8265123229802647207990) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 9224371956382669815962) (lf 127558315868264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304157634784) (lf 118758664962090) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 7748434236364146507923) (lf 837748699420622864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 860268902083624972) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443547813) (lf 103359462211592) (lf 16443547813) (lf 16443547813)) (node (lf 3506487) (lf 8560172059089269456956) (lf 3506487) (lf 3506487))) (node (node (lf 6936696433977169445004) (lf 981870486713761816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5436399685) (lf 945860936114782244) (lf 5436399685) (lf 5436399685)) (node (lf 7047094321) (lf 738671708118220820) (lf 7047094321) (lf 7047094321)) (node (lf 3244397) (lf 1099005860212703312) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630683653) (lf 138551552344088) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128487) (lf 9150539916047970631720) (lf 57727649128487) (lf 57727649128487)) (node (lf 134704738771155) (lf 945863686705791044) (lf 134704738771155) (lf 134704738771155)) (node (lf 8255135803) (lf 9002893903664964468772) (lf 8255135803) (lf 8255135803))) (node (node (lf 6346382602072256233604) (lf 1008913531129298998) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 401449) (lf 8265105231896812109908) (lf 401449) (lf 401449)) (node (lf 778331) (lf 118756651139080) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 118760409694256) (lf 3490065) (lf 3490065))) (node (node (lf 1677910035) (lf 6420223621556246741008) (lf 1677910035) (lf 1677910035)) (node (lf 4094124061) (lf 118760074739724) (lf 4094124061) (lf 4094124061)) (node (lf 16577781927) (lf 115454224498696) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 972886384317087812) (lf 3547567) (lf 3547567))) (node (node (lf 1564827) (lf 1116994970222805016) (lf 1564827) (lf 1564827)) (node (lf 12175328519691862294538) (lf 105014501179430) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880243) (lf 81371108605972) (lf 16577880243) (lf 16577880243)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 1008895937198424092) (lf 11208351879) (lf 11208351879)) (node (lf 10994520702000933650442) (lf 1116992774689718326) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12617996332616565440534) (lf 118760544133190) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 14020088513050675347516) (lf 6936741474914936373286) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 13892968591) (lf 963883583041880142) (lf 13892968591) (lf 13892968591)) (node (lf 1466517) (lf 12818571312) (lf 1466517) (lf 1466517)) (node (lf 876647) (lf 846766893925957640) (lf 876647) (lf 876647)) (node (lf 3440925) (lf 118761349333040) (lf 3440925) (lf 3440925))) (node (node (lf 1261025489527685128) (lf 1135001673762045968) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1564847) (lf 882786897200971796) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 6567707499954620760076) (lf 1925227) (lf 1925227)) (node (lf 3440975) (lf 9002956971651933814852) (lf 3440975) (lf 3440975))) (node (node (lf 270353) (lf 6862945485923151052828) (lf 270353) (lf 270353)) (node (lf 100949364644900102929465358) (lf 1098983323848310826) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712114419) (lf 972885281584218132) (lf 16712114419) (lf 16712114419)) (lf 3441023))) (node (node (node (lf 1812045835) (lf 100067102187574) (lf 1812045835) (lf 1812045835)) (node (lf 95119232770189) (lf 1135030262943416416) (lf 95119232770189) (lf 95119232770189)) (node (lf 136904298930391) (lf 14497079376) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105583) (lf 882796793678037030) (lf 2105583) (lf 2105583))) (node (node (lf 10738606220) (lf 1008923977362178134) (lf 10738606220) (lf 10738606220)) (node (lf 30239992635415) (lf 108858027065352) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929278100447367282850) (lf 108856349163528) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 8560199075189475590194) (lf 3309863) (lf 3309863))) (node (node (lf 14698373275) (lf 8265069165716397735952) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 105013293449236) (lf 1613893) (lf 1613893)) (node (lf 909391) (lf 846753701128798220) (lf 909391) (lf 909391)) (node (lf 3490139) (lf 1044953874094161990) (lf 3490139) (lf 3490139))) (node (node (lf 1351717) (lf 7822257242551085383708) (lf 1351717) (lf 1351717)) (node (lf 794705) (lf 127556167467056) (lf 794705) (lf 794705)) (node (lf 7986667575) (lf 972892978165727252) (lf 7986667575) (lf 7986667575)) (lf 94568939913232)))) (node (node (node (node (lf 1335443) (lf 92369915805720) (lf 1335443) (lf 1335443)) (node (lf 100617059360903) (lf 1008900885806055464) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206032956583854226) (lf 945860937725395004) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303956283609) (lf 801730900873592868) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1206980094371930122) (lf 1008913530592428078) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 131403384938639) (lf 8265105217603160948794) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698586269) (lf 134154915053663) (lf 14698586269) (lf 14698586269)) (node (lf 3285391) (lf 97861903990832) (lf 3285391) (lf 3285391))) (node (node (lf 15944596496389) (lf 1008885487810838544) (lf 15944596496389) (lf 15944596496389)) (node (lf 11585104750433446281242) (lf 860280996711710732) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7449944167) (lf 107757508788232) (lf 7449944167) (lf 7449944167)) (node (lf 3440955) (lf 1044938474622943292) (lf 3440955) (lf 3440955))) (node (node (lf 221199) (lf 837761893560287256) (lf 221199) (lf 221199)) (node (lf 5436399625) (lf 1044925280483532836) (lf 5436399625) (lf 5436399625)) (node (lf 1990771) (lf 6567788569145960087572) (lf 1990771) (lf 1990771)) (node (lf 3285391) (lf 1098997070428012626) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 94568469520412) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 9150593959243499175976) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916693) (lf 118760409915460) (lf 14295916693) (lf 14295916693)) (node (lf 16980598971) (lf 118758262308900) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154239499) (lf 927848738104918074) (lf 3154239499) (lf 3154239499)) (node (lf 32439284424723) (lf 9298167936022699835476) (lf 32439284424723) (lf 32439284424723)) (node (lf 1827035) (lf 81367081844744) (lf 1827035) (lf 1827035)) (node (lf 3227925) (lf 909835981346619440) (lf 3227925) (lf 3227925))) (node (node (lf 5838921751) (lf 7895963147455695224848) (lf 5838921751) (lf 5838921751)) (node (lf 1423205656064114716) (lf 105012756578316) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 8121032807) (lf 134148203872264) (lf 8121032807) (lf 8121032807)) (node (lf 3293509) (lf 909834882237677636) (lf 3293509) (lf 3293509))) (node (node (lf 1826967) (lf 1117005965339246616) (lf 1826967) (lf 1826967)) (node (lf 13893197963) (lf 105014769352746) (lf 13893197963) (lf 13893197963)) (node (lf 9224480056519836713138) (lf 7453286327881157722132) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3473785))) (node (node (node (lf 13356032135) (lf 1135014318951071772) (lf 13356032135) (lf 13356032135)) (node (lf 102816082665643) (lf 981897980007891022) (lf 102816082665643) (lf 102816082665643)) (node (lf 135804250415315) (lf 108864469827654) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980598973) (lf 91264834207782) (lf 16980598973) (lf 16980598973))) (node (node (lf 26939175837705) (lf 1008919579315667022) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443138197) (lf 127556167467103) (lf 16443138197) (lf 16443138197)) (node (lf 1925349) (lf 90165322481672) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 134154915053616) (lf 3359007) (lf 3359007))) (node (node (lf 6107144219) (lf 7895990169053459496976) (lf 6107144219) (lf 6107144219)) (node (lf 21475328032) (lf 909832138022010900) (lf 21475328032) (lf 21475328032)) (node (lf 7315742763) (lf 738667310071709708) (lf 7315742763) (lf 7315742763)) (node (lf 3277139) (lf 1044942872938086468) (lf 3277139) (lf 3277139))) (node (node (lf 15100813469) (lf 9297915703657241051164) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717199) (lf 107764957872176) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114405) (lf 891794095449096212) (lf 16712114405) (lf 16712114405)) (lf 107212852977692))) (node (node (node (lf 5033287691) (lf 113262785298510) (lf 5033287691) (lf 5033287691)) (node (lf 103365704237220) (lf 9150422825756193669166) (lf 103365704237220) (lf 103365704237220)) (node (lf 1117015867454570708) (lf 127550328922192) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2056431) (lf 118758396526630) (lf 2056431) (lf 2056431))) (node (node (lf 5570207763) (lf 1008926176385433690) (lf 5570207763) (lf 5570207763)) (node (lf 1396146124410372118) (lf 14965932040) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 7047258181) (lf 14495907848) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 1044932977064804402) (lf 3244331) (lf 3244331))) (node (node (lf 33537319477269) (lf 8265096187314162008080) (lf 33537319477269) (lf 33537319477269)) (node (lf 15369543813) (lf 860280998322323492) (lf 15369543813) (lf 15369543813)) (node (lf 7449927727) (lf 909804095912099852) (lf 7449927727) (lf 7449927727)) (node (lf 3408225) (lf 1044946171204337738) (lf 3408225) (lf 3408225))) (node (node (lf 10773348921001831055364) (lf 8265096193911231774748) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1728595) (lf 882810542271004722) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 9003056024455457079316) (lf 16712130743) (lf 16712130743)) (lf 878304191582781456))))))
set_option maxRecDepth 524288 in
private def p24775 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1da63e987688eab1f4c3aa471b8fa61c6a389c7d30e25059e3cf81668f671e7c3d947278f3e1c9a3a6c7b70e991c963db87248d5b1edc35646e58f8a1b9234cc7c50d311d6e3e2875a8ce31f6c33847938faa19c23c8c7d90ce11e3e3eb86708f1b1f4433844db8f1e136a3c5c78d09b51b963c584da8dc71e4c26d46e18f22136a0d3c6e3034d1b7e37281a68da31b840d346a58dbe069a0b3c6d102cd002635280088d431a84004469d8d3a002234cc699001108060f385030401122e25b848a88b312e422c44578972115a22dc4b908b50f6625d83d887670dac1d943b786d60eda1d8c36b0761102e1b6840a898f12d4263508383b61322837c35320dd41860f99060a0a70d4c829505d86ea417280cc5392031132e0ec84caa06f158c81b501d8b7a40727f2c3671fc942062838feaa0ff14447db4fc38a323f0a151c35705450aa61ab82a887d7130c1f5426b83e609aa137c1f304dd09b60f9826c878b0dcc1e243e589860f921f1c4c307c50fa626183e886170d54185441986ea1062199c35306650cb61a9832c86570d4c195422983e208a2112c1f1044908ae0f8822a84e307cc138442186ea108220dc3750835088e0f8822287270dc41c94471898211c2237c4c108dd11b6260846c85a307d4168427383e609ca1cac37107290e461b88390871b0dc41c6438f86e20e3a20fc375083d11a6260846888d713042354497897e125a82cc37520b141160f990449fbf13047ef4fc783e23f1a83ec15320f71e04364c7bd0d911bee3de86fa8edf1e1c3b747158f7a1c5283cc6c30f690a7e347829f038941de0fa863f0c720b42804c0d3019e008a264c4b509913d4e0909067201241da6fbcdf7085210946eb4df79bee10ac7a9441d86ea107283bc1cd066e41d60ae81868dbb1cdc36e506383b6418a839c2bb126941c60b286370802122a837c63f065941b6134832c899b12d4266506b8a5e1542834c7810f771ef43dd5067896a073c2644cb99a3632e40c08ccc84131464104441d8b7a107276cc37506de114a52dca5b13dd36e675e8db9084e3b6220ec1150839419619b89b6a0c712d42648ffd06c141861b9856d09ed296e19b8a5a865f0d4c197505f8abe01e426d825b0f261c163948704a0bb042c20f505b898212f423f5059897e130420c45378a6e14cc347505784be0cb2162c1ed058941561ba810b0839414e31f832ea0a30dd420e504f86e214b41c8504d9e7a3d1c1e98f50a09707c42978224a09302ec14c46a78a4a169c17c84db042e1a9c3c9433186a60cc2823c3530c7e0cc2822c56d012609c2821c1dd015a03ca153c357054d24de1588936a0830a8c81fc5890b0a13da81ec1eb00f2097281dd03b1eb20e8479b503b874e0e6c7bb4fbb86d6158c7dd9036a07300cc81a503783d6020c12e50358a0a0de239fc77b0e7d40ce7ec81248d871dec36146c58e521b12104c045041140c627384e90c953ec629c8fb087cf12f406683e6a05f15e415980bb052d1e8e3e487cb0f4540b606580f2899712d41fe84caa05701e47f84fbf8a063efa814cfc10dcd409e07b86baa04b18ec348868ea0470784803461b8c3618ac34747098106096a07bc7c50e1103c607b81ad01e1408606680ee9c6f38dc28585071ec538de71a85031c6d407e80f8f4f0a123e6280fc5030a0a3d4280ec1150841406e2898208a0330c147d850178a26405613b9013807a0822808c4c1028a008c0b481c4a01f1cac383c7d30e0d40360d781c101dd402e25a84cb030a40263bf86d58f961b5231dc63b0c7213da803c0cb01e940167098e5f046233ea104c1ef0411089e0f882269f6307c47d850038a1e18942a6500182be12327dec4c301ae3ef27ffc4b503b63fec2658ffd8e661e163c387849ff7076c1b14ff98c6e059418f4ff7897e0d4c324868e9fdb136c7f685728f8f10ac07e812683ff14040ff46a98f8e1aa27fac1e70dce07fa7f9c7970dd53fc601380e101393fbe11e81fc9fdb1e543e2878a9fd7079c01882009fd3079c10047978f6e1e5a7f3c6530ba11a7e34f87b30ba11d2e3a587c50e713f96284803708560de27f1c42901fe049a7f0c50b04013f7e302814908d93f760e781a709921b7c3e9877c9fb7049c7ecc6ed0d831e7c3604fd78e961f143554fd5827a17c47e9c1571fa3184c7e7c6cd0f0e1f027e6c13b0be60c0c3098fcb8e261f4c3dc4fc9811202da269c4bd09a5186630c86290d1d3f1e297824b060e016c1144fc58aba15ca082c107020a07127e1c5111c9d3ef62c583e6854b0d5c15247518986162c1f546f989860f9a353c6a70df11bf63a886fc8f4319c42ce87d10fa61e823a1c7c50e951a6e34d8742800b00140018fbc9f831f1437e4fbf8ca615ca3afc69f0ebd3ef618b85a3058d1c3634f870c9f770ed435187029f7315cc3a587518f8a1e5237ac7c70de90a861ab82a08d471a8c3a84fb788960e02379c7c50de50e061b783809f6b1c2c37fc7b70dfd1ad63d486b4828b050c0a38022828305140a080229f6702ec15780ea9f63017c1144faf897e0eec1f34fad87320e9c69641fd83ce07f24adc2b10576256a756cead0b2a16447554ead9d5a165c7964fab80ae016c0e24d5585620aec4b14caf848e0a1a656ccaf195a009c0158d54995b32bc65e8031195932be014802f006a32ba7d4c1db06bd) (q (ReplayFast.packedGroup 6 0x3140d34b7d86aa0d5c58ec53900be08aa577c0390a1a0de43a086f11fd109ee5db827b16fa2bbc5d883c7079a2eec5da8b1d175200c4840807b22f31b9c37787430d620ed41fa809c95df2edc1d28aeea2ef40440c3516b80f645aa8bac0830ac60eda8b9c07b1fe145c619e8572a2df1cfc1bc516d8e2e1b340a9516b8dde45a635880a0a2cf1bb43d985caa2c70f340cb515d8c4641fe2d885e8a0371be48274fb586a60d545dec1150b7a0b425dcc04320fd2ebe3cb85729753157c8b18ba8975b07e45d5d16101392d2e000800304ba3ed41634a8186a60d5c8ae49f5808a14641c0427b84f607040d781b705c20b9c5d78b4b13ea2c740cb818117562bbc07680df124d27d65d58a81049a27d2540c03d04f6406c4facbb90b262eea13dc68306a619ec1ab8203040e27d480a827b17562ea45dd8baf05d20b545de8667175a194c18b8a2f05562a024facbab05ce2d2c58e81af036e0b841748baf032e06041018bbd175e1a0c33d83571776199c32989f50556277a8b2c0790141458e1a983570aae15741398093176940f62af903ca2c31ab43754451808611428afc51107014576044826aa2b700d40928fd903f9415622e9054a2b311742968392a2af16ac081840888a31454228515580860e028a9c5a30b9d454631a878ca21b06b40da910ca29f1c4c39540e983ae0aec074514d8e6a19c22ddc1f303e20a8a2dbc5bb0b6d452e31a865aa1f3008c80490f8a29300d40fc5147839606228a2c2a5054e098c10e84f6a28715e41fd82b30b3945060d98496818f031c0648022a12f425c1b1513f82ba18d418f513d8bee04fc181513b8de21b8a89cc2bd0b820bca89bcee11a9e08ec72750b7867642da38cc4cd226a1c643c446d98f4e1b6289ac13b0be60c0a899c9af14aa44c62a18fcca25f0524238512d8c6640d2895c1d502ad044e2f88610821f044c08781c4a2530d4c0b581c4a24f0fec1f78978a1db01ac876512587de2ac2891c0af01e144862c580d707d1441609f91048e3b0c8438e872ca23f076c1b0511d8c6e42b288dc203050d15560eb902f0e0e1cac1b145538aa613742aa5119809a085a883c58b220d445e15081bb061544560358156a22715ac138511182ae1b3438b50ffa1fe061a887c13d034d443605a8196a2170524237500b8992402c32c5109a0120a9a883c0d7054d44162fb8300a1a33ef482290708eaf43443ab5103827e17dc7f05101a16a062287fc6db0e4142de0ae8635216e0622368c6c90da143f685a8658a1f700ec05b50f984c20a9287bc53900be0e4a838c0d720e137367958dcd08563c5287ac1b501e943ce36490f18e5e0d8a228c451070142460ed9090830b04840c250ef8802122285ec3610312404636d87328d3b19fc85e41398152404209bc139026e0b14386869ca1b3057419d90d8a1db04ec0ab479d8d661e722dbc5b70d1d437e0b590dea1d700cc05050e98c8e0cc2873c69921cb1b9c7f4504784be42f40da9046a1c7057419b8188a1c30cf41b050df84be42f486ec67f0661436e0ae90d98c6a0c8286bc515070143561b0865b21a71e7c39650d18eda116a867c06b01d54336105824ea1970a84153858504e1421e1af908702ad43263248496831704640c550c7870a17dc09f845aa18b0ff415d9090a18702f41ec83a10b3903a61b0909701d1430606480f4a17f032c85ec25f054942ee3648152a1730f141e750b78cb642d636e87cea167078406680f4a163059431b8320a15f08c407350ad82ca123281ad035099942ae2978226a15304f40ab50a78a5a0f8a845d08b02a10f5e2bb83d6a14b06d407750a38c661232850c50721023fce7f98572a13f02bc0ee9020a13b04840c3509b839e133284cc1cd06c1425e35b8732a12b032c152509382be0622848c361211f3ff4266508d8f4e16723d6c7350f59422e36a86c6a1130ad41ad50878d9a1cca842c15f0c66100424547ab8f0a1eaa35cc6b901d541c62c582a4a0db14442968550a0bf1d7c39e50578c66122a820c4c9206b196c805c79f0efd400611c8e189fdf1c143714fe1834e1e4235cc6b90f593f7631987b69f7710946d54fb38e461e223edc6590a06196a14fc357053d1f660f5905e8faf12d47ee46a783d21a9a3eac35720811f4e0e7900a8fa3142c7f347cb896e41c23e4c35720d91f1e0418fba8f8b0d5c82b47bd86ce40d2384c5630e111ede25b90008f5300d47f047878a163fa20ffc1e703fd1dee01b87c68eef14047f742c383da0b0a0fcc1e703f109660f5825884bb07ac12e425b83d6096a1dcc36b07711cde0eb8fb2842f07a410b421583d20852109c1e904250ed61b583b483f7079c0fd425783d6095a163c1ed058d0de61b3837888130db4204438786d20e1a202c36d080910361b6840c880f0db4203448d896e12321ebc4bb07ad122625b84888dbf1cdc36f47358e6e1cd2391c7370e451c6639b87188d9f1cdc36746b98e6e1ae20d3c787034d1d9e3c387668db71e1c36d47598f0e1d62394c7870eed1ade3c386b68d9b1e1c36640098e520022378c7290de11ace39486b28e231ca438846a18ef61a82358c77b0d611e9e3d487a68e931ea43a447658f7a1d923b6c7bd0ed91d1e3de87468f3f1f2c3e447738f961dca3b1c7cb0ec51c763e5871c8f1b1f4c3c646a58fa61a923b8c7d30ee1) (ReplayFast.packedGroup 6 0x30943de8c25007214345a981010dd61e5c213842b183e309c2d8817f1782317c2ab84df163505fe01c850d02021b9c7e0827b03d20f2c60d8fe70e11059e5d48790820309ec0fe822f17b50206028807f02022c9c5918b17007214347f486e70dde1bb437586c30f2e0bcc0b38b3f01ee03f4163859f05863f041b38ad104f607a41a9835701022c7c5978fc50c9a2cdc31385e909be143c1398b3b00e6150c34c820f14fd059e18b8b2f167e0ce47e2410180a201fc0b38b55006a2ffc56c82f304ae31242838fe90dce1bbc3768fc101ee1b0c0408bc318be137c2778bdf0bd218942c98c4281031c9c07e827b062e157c0bf82c70586096412e86510b4e0bdc1458291051e02043c88add034e0724080425796aa1934624803515b2141c7f486e70dda1bac7e080f70e4e1e5c0bf8bc3171a317a0bfc0fd04f60c5c2af825904ba0b1c19f82c305220a3c04085a70b5205fc17b8fe082cf00e428682f31fd21bac3cb816716a2095c3828427180a301c2d886270e2229f42f447118a1e302c1d18c008e0b094413d835717b209fc1458a4884af00e42868fe90dde1cfc388837882cf00e42868fe90dd61e5c37380f71f822bbc3828167169a317c5bb855709be13bc5a785730b2619345b886250bd1059e18b816704b2095c26c899f800e0b1a0b3cad504f5040618b81d306c61ccc39581a70f1a0404040863302cd1c1601c850d1fd21bac3cb86ed0e4e1bbc36186e701ee3f0413d835301fa1c4418b82c3206e0b1c17b82f909b2167c2d4825904ba08341458291051e02045a3899f0e0a17a428789b915ba074c1b1872f0e661b240d38157074e2b7a56ec33d024526e619f81211371267e1a983110c4e267c56e81d31fc12d1e1e58c6a8e2300e42868fe90dd61e5c3888c5f0aae137c2778b1b1932189c62f84df09ce2d1c2a58ca0968f0e8c6404b1b8ae619342f486270c4a2fc42c98c928e23109c2868bcd179e16c43138b1b0bd219345ea85730aba1c4258dc50f17a60e8c5e44ad585162d3a53ec64d18221f462af85728e230f2c5e3407d8e6a1f0a028c07f170e2c6c03e8b8517061c445a382eb174e14242d18a7d00a22dfc62f8ba30aae463a028c2eb174e29f42d18509170a0c5c3e8800302062e5c0288353032a10fc19e89f68fa30c5c2d182c701ee1ebc3e84a7d8076108c64847d18ba2194c5d14711970604643e882f28dc70b1c38886e28fa329f42118427172e2e64313848108ba1f445c94a7d81fa2e1413d835306ae2b545bf8317172216ac5cb8b81051610f453e4b91970a03f456a8b7f062e0b1c38586ff206e0f2c5c84ad598be2e8c2ab8505186d01f603f8b8700fa2e0a382c64d0ae501f68bd835305c60b945a38ba701fa00dc2d1870515aa1ed4361812702f601f41a84ad58a1200dc1a985d10c9a0d440bd81270d821cf41bc47058b46142401b833506ce2c6c56a827b04f22e8c5bf8b810abe0a2c382874106f11c1607e827b0d8a1c143888009024e049412c82c502ba072409d86a50da6062203ecba70b46142401b864d00a317448b787b4801307a403e8051001145ee17182e5168e10ac5d35171821604ca648c425172e042c8c14b8d8aae15ca3e8c397171901fe03f82d50fa20b645d34c37806e0de43a0873b0d8a1e5c8b881268fa301fc16a8b870fa22c6c61b9187168e3ed45cb8c91174631cc8bd4c37974613bc62f8b7f0abe3ed45cb84250b4230dc5a382db170a463e32985d10f621e5c7df4c379f6a2e5c21285a1186e1ed42e8865322f70b4c5c24fe785162f6a648cc370f6931f613b8a8096131bcc10a47d180fe1f4428482d5170d1f4603f82d905aa2e9a03fc07f0a1a142c584407f80fe0b5c3e88c7c990f08bc5904c7d84f63f9c6438c9118fa08bc5fb4c7d807231f2648c2d91949321e8bd860900723ed413d8c8708563f943a0873d0de21ecc0fe85cf045e16845f74c8780723ed413d8c8706f21d0437882d903fa08bc5fe4c87884e321c3118c90a2f73ed48bd842708560b646484b6380722d8a8bdc355062600e48bd517f846207f28bdc22d16c53f9e7da8b6905b22de42128b4f007209ec1178b6298fb07f43778c378e7e3f9203fc2d70fa23ed413d8ad9186e2d5401a8b0900fe07f41178bde80ff168421480ff06da09ec0f486e70dde1bb43ad86c30f6610242058fe3024a173c2e885f1027a18cc0af81c90c263f543e0804d0e52069c34c807f091930c62ca8c3098e710a42d08fe698bf0d4c1ab917e96c7316c0fe47d185ae1f4462f83a316c5317e3e8803904f608cc0ff8fb518be0e8c6394c5f8dde1cfc213837898b745bc37747d184f608cc0fd87d118912df65e1828b17bd1f4637687b30fa22c2616c8c4e8fa33ed461b85a105a60b5c60a8b5508521f4213dcb0904f62df462d8c5f0b262f9262fcb0918b60e742c98be898b709ec5848b7d18be0e746404b09a31e2c248c7827b16fa31f462d4b4b862e2d2a597cb1f22f62cba63ec39f18f946561708282a32716c482851918a1e11241c0518f84f60d541ab824b20954636311854aa2bb143c332915ca3170abc508518982061a628c3c35306aa042416851859f9e054a8c1c195026546062478418a2ff0224139517d80f202728bdc35306ae2eee2b6809304e52ede01581fe976b158c1da4bb181fe16842044ba98976))) (q (ReplayFast.packedGroup 6 0x54a621c1cd03ae074c4874ac9896a12e456447598aee02f439987310d6e1d643d390c301d530f62c184f6986f19fc37c4c2b817a0fd42bb83d8984f022413840f383c203ca60fc15f039e062260dc1cd21c530562d182c498271d6c20441938326022413c90fa982300d47ed81fc981f1da43dc4c0b83ce1ea48148708980f065c33384b0980b0e3c0058380980310a42e74bff8982130c1c64bb7847e2eda5f1c1eb05161c225ebc08904dd2f4e0e181b101e92df621e8b7c8eef00c43bb4b9997c6165c61a4b6796ce2f4c64e844717312f5608182c6974f2e9c0044bd3801216442c98bec978305ec32684b0975f1484026823904292e9e1d383a315fd2e860ed8b9386c62dfe7fe908296cf00245b383a915cd2dd625e84c1090517862808fea801300245d38c97097a13042f084828f6318343bac7bb0f1d030e2d08b971fc500260048c47192e2e642218c96801332a4004842301850026004803700722dd41738ba082032ebc3d84009995214241bc873d0f6600242d081010b9d1c8e8348612820312f42608609172500260808ca90a120de439e87b30e7203dc3a08bc1098212cc25f8c8d06ea4074607800916ea2dfc64b40098b461b1428483670ef603f42e885cf0392057c2d482c7058a122c19d813b0eea1de438a87230dbe44d400490da820332a4284837902022f4c6464b7f88722dfa5e9cca90e7a1ecc3a086c50a122f4c3268bd50866325a5eac4c1097e0dd480e8c0f097a2dfc2588b7502f61dea5e9cca9098212fc1ba901d181e2f3e2d185d0979b111c82d4101995214241bc87390eb6168420580ff16ea040416b8c0e9793013434c40c3885610940618b748d3f1a7c39e4bc7897e130c5e1c0930ada0f125e0cc97174e108c2238443086611145ba8c47191a32a407f8b11806e2c447f24ba7992e2e6625e84c108f9030e5bf8c8c818303040618698972f41e42e84b938906325a588cb110e812e465c883628f570ff426587ab0b392e468468730971b434c32c4b87992e2c1c1d48c7a97070a2c10a4b7f898212fc5bc4b7d8b6241625bcc10b08352dde324817706612db631990d48b5316a431a82c696d30d148294b5f81fa168c0929027058d2d6e0d490a482fb0df40be4b5580aa08525a8c62d0aa12c5e2978b1695ab42043dbc07b0aba45e2359c1270d5f1b04357417d82fa0f1c69a807b008a339c0128d3f1aa615748bc908086ff079c37887a882fb0dfc21485a101fe01141b6817d0a3a1edc67285030d6610243ae875f0e9a0f1c66f8cdd0aba2c7c26d83d303d2336c29c8cd28d6710a42d080450016115435987af0e860f1c56a46b38a0601143594ad599be337458f83d107a60e3c66d46b388aa173c30486b28f6f147421485a101fe00941b681e70a162b5484086e70dde1bb43ad86e50d861ecc204840b0ab215742ad8fe30b9e12e43db85f115bf1ca43c8417d86fe01140be8ce515ab079c2858ad50dda1ea256ac4290b4203fc3d9875f0b9e102430484550902352a0bec37f0852140c0be8ad515be35242c88d3895ab011466f804502fa164467146b3890233820bec37f008a0094005817d078e337c66e807b15aa2c7c3a986b307f6027256ac3d107a60e4466d417d8a7a140c21485a101fe00948408ad50dce1bbc376875b0d861ecc2048fe30b9e05f47ea437f86fe0114021802500160db465e8cd103ce142c2d08b51199a0f1c6648ccf198e2d545a98b1f07a20f4c1c88cc496a72d4c3a94b558aba1474296878b198a1d341e98b1e96a71bc40fe822d0a9d2d460218ccf008616446644b4d8de242025a3c1811fc52d0e0718d04937326e41634b3b8482387204dc06301352cde07080a2965f0a04143834104e52c9e03d809c82db05b424b4b1f80f615741da4b1b98e606043da86c31fc52c5e18282288dd31ba40fe4b118d8a049256fc5a101fe079c3d486e70dda1d6c3d98add8812173c22a860909012b56819908095a3178c3334a7f8c0a44ba53ec07b0aba3ee41da472782060b1c4dc8fe88e2300d418b80fd04ba1c047e0870d0dce0b1c26a8fe88deb08bc0fe46e98dea1ba22d3c0390a1a0de212cc42306f1095e163877b06761742040c05104ae02042118aee84af0204211805100fe2d542d387270e2200d403f8bff01fa2c9c12c8bc31fd21bbc3618127024a072437380f7066a168c12b47278a161c422d3c2f3088a30f2040c0810b4e1c9c5aa49b981ee1b9a393c051164e1c9c388827b04b22f0c0f487a90dce3f0438483cb18551c9e13d8b2704b22df2388c2e5189d169e040805100fe169c58b87110a1a00e413d8c5b190e07f238fd0e10d4a1caa388c42b05ca2d0a2d3caef0b4e2d4421582e518251c167f981fc8b4f2bbc2d38705085603f42d3850d00720d9c13d81e90e2207f437382e51622013434c8083079631ba388c27b045e0b945fe470584f60b945bc8705045e2d3a382cb6d084a2da4286803904f607f438286e709ae1474293874316b611741c6839307a2005c20d8487091e2d7c04183b88e0b143401c836704f607a42d181fd0dce1b942b183cb16bd1b5e0e690bc8b4f09645a6842b05ca2f5a161c7bb0e3d096613c8a8084af0b1c18d818920220d7a107c7bb0dad0406081810082ff143401c8fe8820316ac205408180a2020460a8b250072143408086ef0e7e) (q (ReplayFast.packedGroup 6 0x7341af87330f0a1b6c0b48a1f0932424c50e416987e213320a0c0cb03ba02940c78343053e432a054ca111f86138c26f8ad121c23ea450f81690416451461380890152275485e81cd06be1cbc3dd81410936461c791818b0b82185224dc1e10cee126c756862d09a5126e0f0867709a618b478f41418b26165c79040a983c228442c58a170976032c33f868b0aea02a4894816b0282051419791a514360af42fb910509361c5450e86330f1d05a656890e1012a01c40fb905b13aa42f40b491870a863c8c0c5850f1e3d3c8e2a98eac8317129479185c7143105a60e6835f0e661b6c39787150bbe0c3c8d291a702760bfc15e818b05e50506346868b028244a40e290cb02d2087c0114fa995a228442c58a1707e2416c0ccc9d5217a05667d4909a82ab05640cc8154a38306740c343078956286214fc67f0d1619dc3428307053d46fe8e085951a4a39dc8df8f3aa38710ac57751c19e6639c468f91bf809e149c10a51bd8722034c15051bb890a120c2198470a3730f3c24e8093078946de188848486f70dec28d51b599c238fc1d28e3099a7017c186822a844f017c113423799a608dc671430780b60c1a8d9c5f31fa240e28d1c0cf23451aa60e986a8a363074c8d7d1af06bd1af666f86bd1c5d46be03e86129f5b35247d68d20a32f01742318392a29f164c7a7513fa29e44fa8bdcf8f0b263e428b7c4ab0909453e2cb85951bf944fe6f985931be138a60ee80af1c51392e2f9813b1fc138d60e983ed211d387e0ea84cc9c1703c41e483e49b3717cc0e9835f0e5e1c543dd91350416093c29e8612860f0c1c11449a9926a01bc48949a38562268a35ec39b1c711aa689a914f06bd028e1588a4c80e3028c16982e305ca45ec19a84df0aea44fc04f85111c9646bc116824b061a01c42ca86a9136246744d282b10be6268c2c59145135212ec35e835f22de1cbc39589af0f761e340f0860f1c52193c613834513651af626f81c7039a38a44c98343184d1aa62ba833505ca0b8c169913f013e144403885951b2e15d419a82e505c60b4c89f809f0a2201c42ca8cdf0b2a0cd404f8e4b227e053c15882bb06be423c39787bb0d52184c2f98a451292408c52a46a9a30629348118a748b33078426f84dd2046465a038ce351ca6366c70f8ce51c1600dc21580fd009a0e942cc919d024a036c35e86a900e116660a78598a35f45ec04f8e4b0aa5393e0148cd89c9718b47278e4aa10f074c84351ad83c2134a727c5951c7d027e89f809f1c9d46ae3dc87c30e261cd4181819906bd44fe2c9913ea353074c84751a7856e26728d2c2b71425468e04482a0a34341f4266519f870a116a8cec2bb1225284615882b714211eb60ed908e8b3316643d6835ea3370aec4a74e299c5246660dd80eca32f03d4066858ca31f420c7d4cffd1f51423e8478fa8a30f0adc5105183857625528bdc2e10145422615882bb128d38ae15d8956814742240518e2aa2df1c8c2664e238d622c9a051ce23014538a626f84dd0d1a2d6c0768c4f01961632711c5170a1e027a66bc6270909081621184b0814719fc33b8667040a335c7118e290ca6027c2a480a314f10d662f98612814716541ac82b1149e0aec4ab902314ee13343c087bb0c260c342f98a58813f165472040018146000404f4e298b2a3912711c59521c2194c7224cd7840a38a42888e2319ae0e9471250e1856e288a7e1c2bb056e24d2102c67f0cee199c102851321c2165478f4e2ba11238ac28785171c9d1dd63ba86129c574224715820519ca3f0c8b78e348f4b17cc2cc86130f761e928b7c3a51c85451606582a09c574224715914522de393a8bcc7830f4e16628b7c5530c5a392a8a2c67f0cee199c870c2b721c138ae79685131c5544fe2cb8e42a25f0a742c6510b819643e60ee80f4a14b44d42f98713214943b615889e0a1c707740cb50e18cfe288c19c8a1521a6288c19c8a1502d642f2844c5972111437e2d180fd058d436e2a18a20a1a70b5419750c583ba03b2861c0fd182942f6511833d13a942262c99088a14b1ee4308508d9ea20e9c69f50899c8614647a783a71a792b4633f867715a141e61e48c5ea0e7164c69e505b815e41ca3acc3fb0eb1030e21480c28e4f16ac39350598b7643e282ad03f22892c6e2818b1a966f009c59b503983a243b2697cd2f0fed40ce01881fca04f00d40fe4b47805e2d1a80ec03306f13fae2828fc48aab0aec2aa4fe7868e437a7edc1d921893f560e890889f730cec89f4f6d887241523e4c1cd21c1191e32387c89c7b0d9c81c470983d61c223d4c1e70f5134d669a88cd066e217269ac339067a211a697c2ad10c13476155886084b701e42af825a81370dac03d809b0d313376302910a995314a4295868e994317cc1804c9d84be2dda275c4eb09c6152a64bcc97074a0e7c79b4c979a5a0e5c690497787f60fdc1f78976992714c41c84c8180b20712637cc6f190203840728d6c990332dc0718cfe98df3b3c69c80df1b05317e6498c5f19020e846374c5f9926317c68f839d1a45324e64b8c81192631ba64bcc5f1a39324e64083a91e653246720839f1c7931be6378f4c99030e946404c8d81fa3042643c521042932061d3839b1ed931be1d4839f1e71317e62f8d3b073234a262fc3a3072e34ba62dc27b046208bc5784c4f898603340e24c4783a6) (ReplayFast.packedGroup 6 0x285c12c84a90152028c3b48a59142e09648768c3d094e218a61ec0a9142e09642f9813b094a072432885c714c704848e34a178152298c4318a17095e43b250bc0a90276285c3288a630956218a531c1d5015219fc1fb84cd0f021c5415891c894b30ac45224a4ba0d218524a5d1c102a5221e25c90850c662b7a43cc5430c25218e1588a4e8ff33ee419d815d21fd1e96294854a8edb150c30a476981520c345084651856229222f3c58718791756166832e8b13171c30845858242133483d81508823375c6f1839b19950bfe346868b020a04ca054c5d5062202a4811919d2306150c2c59079097601242c485850ff23ea42ea8575061a38d42f3813b0be61e941ac87c10f721f0c36687130f1a1cd481c8ca112a20af40e9841106be466c18c865105fe252c715892702d62da22f3c76919a50bfe2f9813b03a619fc33b8121188e1b24366872f0f820d7c3088335067a17043338e2a815317541448049149602a418889af14ea16242a5858b14c212ec18681d30cfe19dc2ba8a55226621fc2f987a504161ee43e1878d0e6a0d7c19a8651049e29dc1748666815302a418885d481530a2452585d503b613343c087bb05fe02a443f89b085ff0a2452581db099a1e043dd87150eda45e48ec80cb0b0a16242c5804910c621e42f387ad027621fc53182ff21f2431c4f78a71142e29ac208c67f0d0a10442ed85be85ff032c15e82cd05fe416c8e5487f8a860d6243cc30d0ba9179e0ed84cd0f021eec33f86770aea295c2f385431a520cd430a85c10ca62962431c86310fe13dc669854306b20dd41b8888714fe21e28bcc5d506220a2452581db099a1e043dd85d52306150c8bc50d385c2434a8e5c20b228929663338a588ff30aec3fc51a986ea0dc423445a98b52174282dca5b184e4312446c095079d208e410882309ed21fe447889109ed218e43e887f09ed1b46445888d09ed17567e19023056e0a2452591a70092287c3688a2110c60c3c2ea4863a34e0a245258a1f0da2288450c8863061e4692368c1d3099a1e043dd867f0cee15d42a186d12352185432983350b82199c5114a1783aa048483e906690c7162c50b83f103a63f0c065813b234204844ea81dd20b603b23b4c5f10ed21ee430945d58b12153c2c586770d0a267450f8a1710c6284c8e581d50baa1334317878108ea1db48638a1a9c9308ec72451d983e607c48a247f98ff21fdc27b486390c2218c81f514d88de453423451d7811a09ba8eace7f05163a5a8e9c497036611c21ecc13f07b1474632c90b5a16a061a1ecc3850bee0f62676c23d045e33b2608c0ff1821473e21a8470a39b0cf44f651cb87da285a704c241046a08ec70451c9a3520cd419c833d148e27840b5832f057a0b2474c8a44a38f4614308518ba316471c1558946a38f24d48c5c2b52315468e0a4830a88b304fc22c50cba346432a8e2c3fd07e225323d2c5430f491d5e65a8d85074e35e2368c3f70da115261fb854887b31d5c1ec51bf867a463a2a4c1d50a9145e618683591c6945360a1841e94970fdc525858b07de2982669c13d19a5423e1648b688fa706743e9503b9c6608ec6914e0b9c16090411e8cde9f5b06cc1854e9982763282714c121188d382e720823b1a7534a62a181db0a91334e1c2845b8be2116a38cc1d50e31294609d81528da3150c2a4464f867a29622f3ca5514a20fc43d64599a0763eb22c6ccdf1c5e0e9c7204549a2f21332292c6d102a50dee2f3837a870f04440e2430187de0fdc53040a9861a2692038c5f302763f4a024c4e5060202a403880f10b3201241f783f714c2162c12cc2b11495071e29383868093334c1258549045a137c26e867f0b3201242c68bd7019a03d40d481dd0562423c52540498b32144428784f90aea0a242c580cb1c5203d40e382591a52413c0058049002e149469f8d1f007207f4377873f1fca1ef466484230265149601581fd0dce1bbc37586f30e7e1e5c7058c331ce23d4410a84d70a4a15cc7df835f0c9e4532705c7bd084612140998f931fca37ba694ce0b1a52347c67580390dd22d52705c02b03fa1b9c37786f30e7e46fc1cd8f6b090a108c3de42599a7a3d3c01581fd1f221bbc242873f04b1334e26f84dd1d320a242c681f7049e137466980cd1c16317a74cc4df09ba19fc2cc8e990b1a2f5c52580cd01ea06a40ee908f93c2076c8478335066e0cc45234e9983ee093c27c858b0436324c7b785931d313f3e0ab8fcf0c2145863798b548e8b0f643aa8744a2530fdc4a95105874a353a870c03903f92c2658486e6a127171c30a50798576253274cc58b051208b40fb824f1a760a7410d802b1d32324c0fe86e71f821c2483c8f7e9e473c8c69e4f6f9a7a3e541d08f6e9e473d3c1cd8f6e96ab149c5aa4301815201c479181f70622093c287830d230646742a18e350be604ec30987c10f721f0c36687130e6a0c0415e81d3188e0d7c08c833505e53c8e188918304163c8a7d4c3fb07de2532791c543061a46747e68e35857625224dcc1cd09370cf41af40a9856e02a20ccc7730e5902a67e180a91422032c2c58199142d0a7e2e286e4833303cc50f83f101da07744ce8199066a38d20cccad10331062e018818b22f9063e0188001031745840fe41698b4626e20a0c62d0aa502a615b8a110b16285c04a8fc309ba02a419a814113aa)))) (q (q (ReplayFast.packedGroup 6 0x12dc25c87430eb62dec2068c2d01f2022c0114c71993e31c461f4be18b2a2f82638c4e109ba31c264fc3a5072e2c34582851309c213745758af7007231445808c7188ba0e4c00b843320a1314625b84b9084a16843de905f08092dee25d84b70aba0ec25a2c07b07652c4e5a28c51074a2c4a5a2d27716f612ec58983a90052329c64f851124f200fc5a280e1078e32ac9308c70a4f3110c1c04407896e12e407f8406a4ef2c4c1d483a5194e31445dc8c9ea4eb16ac16246f58a1a1bd2939c33d1fb539860f58e608bff0d542ff868e8a73017c29c4fab9f5608aa29cc539072140a68148fe8a227180c2374325864a444a937d26f054543fe0ae90ff21b149c62dc85b50d1d49be0678270a4db16bc2d6868ea4d7092c8355269825204b480445fb95960ce454f45f98bf617e427b526786c6068c39786c92229425e0eb9096a4cb17c4309526383760fa2930cb271fae2c7a84bd09701d5497e15d836288b704f422d511583a24452336c66d0b3949762fe846ea4b7325c6969259807e457a8fdc2bb23f5495e654854a926f0aec49b5185a1ee0a9c2c59184a4ab0aec4a142a983e20aa2929c1d706c140060eb875906c13f6601a81fd1fb2048a75bd0011d6d494627490f8a49f150c51b51e5835a06d405690e323ca04b4063524d856e15dc1f7859ca4973ab475352498d2a134a923c52d0a9d49161258140a48708ec90652178a5246324ebc33913ad14c61b8853098e7140c6394b1b805e2c6a897c567225d10fe0ca843ea41b141c81942278a72089a5a9c50716a5026e013809a8dc707b43714137827604da298c53109ed3fbe29485110a9d36e61e682868487090c37d872e864f023c193811102f12a86906903e8a67485c5508db885ff111c17f42258a660892730c5631fde1c2211bc2371cc144be299912ea48314a4289854e929704844a5523f827646860e78121234148f6681823f1c35055e03781569c131eb450f4a3187de0fdc5184bb581062ed2024c04901e133b60f981ef04fd08de7048ced046d48ee1588a24a4730c4c91bc30505e548d62808fa69dcb3b942158db6a3b710e48b8446788ce125a685c5a10b46342a800cedf085636ca21fc03b087e45c2730ce611a02476c66a4e619cc240047004e61847e08c473052179b7210a42158eb4a3b708fc1198ce89f7716842e84eaf880204846f64cf799ee3acc7578cf499ef3eec757839719ed3eee90b8cfa9d5f0e7c1d28eae8093476c7dd85290a9e154c02485110c5a48828edd1db246101265688048a467151430a4edb9d8633fc1d08edaa4630f34915d22b245f33ec768922d874e3aca915d22b07460ea467a522b9a020e9475c4e1799fe385c11f8edaa42b0cdc90a52299bb20e946665227a44e346c68983a31a2d489e91383a9074e3c4a913cf17074a3c7a7ddcfbb01e148967678cff07523b6a7ddc3cd243e3eec911c0a924433b3c67f83a51d6d3e767d284251f390e1e0fa8386a43f02c490151f78b7a47da5d6c0791759487601a8cc2a437141c0fe52198a0a38da90bc39b1d813b162f1851a941f485c5078eb9072e3b1290bceb31d820e64768521582ba1b5a8e7c485239e120a30ac61506c5484e2f891aea2df0dc462f4fbb8622129c8b74db19db63b3c1d18eb695433eec6d84a0f873a0e8c7574185839206124ccc1db03a607344cc49f9941e0ce419e89f8941f2a8419b8a0ea42302c41e74115822a114a907c25f02d60d1c19850b58c6a057485a520d869a097c166906ea16b42d432d520b816203ca904c1d3039a266a903c25f068209fa7d9d09b1f664362892c3f7224948160588286a017171c8055203840648061a682868c2b01f430a51ff83e6085e0f7827c80ab015410b51fd81ca44428f8c2bb23e124ae19c833d125547ee158895c870f0e1c01151f9856224a28fbc115083d47d67a88f71073634fa568c34d15a1071e02a81c6a3e7129424051f1856225628f7c38b00c147b6158896492bf0aec158895ea3ab0aec8ea51eb85760ac448a49678be2259a8f4c55d1fd9475615889609efb33841cf8e3a9d2f17cc8d74c0b9c7e475474b8f7d1bde302c7c951e78406093a5eac5a317a947961a58129032d474e33f868523a50e1e346868b021a0e1a8f1c20323c30d2c14351df83c240828eec039006a375a8edc0b101513c8679085931e3d41ce8ed859720e5476e69d85951a9d472e06683e4a38f03240304f778cfe09e41978d389a5b471c7bb83a9073a34b27bbcd49073e3dda8bdd17b0b2e16547d051c99e4e3c541d38d189a73159c1394c97992e34e47a5839b1ed5471e69c8f8f07423daa8e0cd391e960e9c7c7519b8a1e1e928ccc5110f494616298838ca2f306ac8cc5133887a107a3b4c1ab0ed1445e0f981ef0501021e05880f0810b021c04281c4a1f301641c850f5811e0712863c1a921e9421600d8132a0f704d418550798be204f4834d1850c253f260e481210b8e30f201ec03d1f91416e33f86770ccd40e60f981f103ea445a703c1e108f2134a675cceb0476381a6f1c5290a9d34a60e6833d19a70d7c03e8588929707244a54ca18242074c19e894b86be1cbc39986c90db6252a649cc9308e130f609d85f3238d296619c918e942f06ac2364769837603d2054c0a9134602a450883110ed1218e83d84c88ed302a43b480a314b2) (q (ReplayFast.packedGroup 6 0x128c42b45bf811605441c3833105b626143638bb306e2118433f816d0846125c1c584b507f616fc3fc80111192215c1c0806710591fe60b8817503520dc450580228b7f19fc0cd84b5101e24c44b785e7123e16fc09087f8930b022c16d8151070e0cc421184b506ea11f422e841507c6472c2f383fb101d18a68e583fb13090cc625d84b502a212e45548b13070e128455985c7156226f42fe88df11ba0b6c570808b0966068451d845d092610542488acf094627f40338a9906a62d743148ca91fee13dc81f8567079e2a141988095066a0ac436b40678242019a567ca3b07fe12ec25a815109722aa41c389bd08462b8404583810086128c4fe812115ca2dca51dc4bb096a05441c384a1156626f421182db0116066c25189fd02421b1c54c833b216a019c1e683810086011458c802516c22b545a446c782ee4322033c1a10336069419d90b5030e019c845446389422afa1c3c15105b62b8404584bb096e12d4363838715562ae423a89cb159a2cd451d846307ca11745674463896a12dc25d8aab019a118c4c44acf896a12dc47e84bb155623fc1f286f908c219fc2f3830d0b7e2a5c15e8a8d86b23f2c74c438782a212ec25a8387093a2a921c3c08b05b6054436384b5070e0f8c1b88be1141b12744764387893a19fc342808b05b6054436384b511da23bc2f383fb082a25fc8e984970b7e03341c581a902ea0e1c505c0ab20411b2e20a85e68d8f054425c84b5156e12e425a815105fd0f9e25c84b505ff12dc24e8ac282a312640a84067874a019c0378c2d16ae305c5bd82ed0ea62e24378921a82a30bfc23c815105b612ec25b81a1033612e45538ab5138e3ef454684a9094e2814563833d213a1b5439682b106c10bfe0a88b13093212dc25c8ac5094a129c55a85c7158d054617f8b1315c20b6c23b8b9f094e12dc24c84a915d60f9c1f1838308ba05442e389cf141a0f060908b6a82a32b8458984b70342066c0d28acf139a282c4c5812100d6054436386cb0daa1d2484e83ad0ca60f0217fcb1301162b8416d8477173e129c25b84a90f4a134424c8aeb1f7a2c044e68a0b07f604844c58b73019a0bfc01d80ee96032b8458984b70b8e2c045484aeb897612dc57547f9857a1fe25f0c3e30df211741c481b50c82125a5d9d1d307c52e961fd897c8c83190432284f6973f11dc570849916812dae337819b034a41a25a0c473096e2b6455d89c1168201ac859897c96bb31741cb8c44966b01bc5a04b018cde066c158861300fa0d8a57cc42309092b965dc8ae516d60e7c22e8b5c95b731148aa8b7288c701ac5a042db897612dc25c84b505b60f2c2318aa715860fec8ef898288c712ec25c84b509320eec55443c1884a323a16dc3c705b62f8462542db85b60f04570808b15b6118c0da8091078a2be423b839716020fa43d28c5c960312dc58982db15f211cc23b83a515c2117458089c116822aea580c42516012be61d28af908ba2bde1cb8af695f312dc25a82db13960f0456d846301220f140da81b306e62b840458b1315f20fa42308389166a11d45cf4b35896a12dc47e81b709662ae459a842b084a06345b54adb85b60dcc0458b13097612dc25984b5035606b40d784d111fa2aac56d8af907d211841c48ba5157210ac2128b6b03222cd25d2c4b505b6134425b83a515c211d44e58b9f959a2d06337819b034a3f4a59ac4b1204a121257cc68507b611c2231c46315b711741cb83a515ed118e5cf82db07820dcc570808b162612ec25b84b3096a0f2c5d2842519162b6c59a8b4111fa2aac57c846308e245e458080e113112d06223837308ee12a459e8b41078a2be4231847103761e941f4446388c60f740e24ba5888e046433784b70336069425a8ab908ee270455d83a51fa205425cfcb130a120f2c5cf8425080a1d7c39e8fe506f200cc58c4b9f874a2c0256cc4bb096e12d4555847315450b6e1e08ae101162c4c16d8ad8892b0e9458542db892a123c1b984bb096612d424c84a10776127446e8aa5156610ac21285c71916323c56d8b6b15622be43298629184232a416d85bf09ed2b6624a848f07820dcc570808b162612ec25984b5078e126425083bb093a311456c8c39189623745528ab30852194c57c85c716ae305c55882db0c5216fc65484f69683004400f8132967b00348424af98a56180427b43c187822c4c25d84b7096a0ef4555847308ee129c5518aeb955a171c5574ae195c20dfe1d1837e95c32cf428c8b130116110c1e68381078e0094021804515c20ea457c8ae515d61edc3d44b3d87522c12220c04308820e02586c39d18512b861d48ae08eef00fc1c0451987522c321dcc4bb096e020c2b183b88117022c59e8519174a144465183cd078e2d0463687610ea61bc43bb8bfa967b14642888591173e0f1c6348b7b0ea61bc41e6908116792d161c68b0508ba2c02594c01702652bce1ee90f88117022c5894761897612dc5a24405896e12e42d084048117022c3b083a507462c2a3b0c08b188a0dfe1d48af28117327c0458c29073e2bca045cc9f0a262e246388c3901162d5c214840706fe1d82045cc9f18e230e46258513171213e4579802b194e2ca4045805f176608c47fa874316f60f2c6164ca78056168425b84b901c2420437386ef0eb61ac420680070139022e01585a109f200ec87284e509c6) (ReplayFast.packedGroup 6 0xe0400884f68773009423b919b06ff0dfc1dc44158b06009425b84b511fa14c41fd85150a2e143c4c483cf015e3b14258438b8a1e0ef2102c0250846043c1f382050715103e28785e887cf161c1c483e8877b2d741d18b0c87731254622438b86fe019c1dc8423021e0e2c01283e7077a31121f3c0670772108c087838b004a0e941de8b0a87bb063409943bd8a1e129c2f443b98846019c087848507170dcc01284b7096a11dc47e838b07d20e241de83b38bbe13da1c5c8fd06e6177c2f3410f80ce009408785d7076612dc25a8acd07f60e2c4c543b3804a12cc1d983b924da0f6c8cd8543078e2d721dcc2eb15a50ece21184850766009433784b70952265c2ec8d29139d0ece09080250b8219bc25b81a50c221f043669115095224bc1c5c3cb23bd043e03386f9004a138490b810e80e700942d885b30b3e01ca087c0250b6216cc2cf80730b221462039c4b7097231a46068c8b020610343ae874d16f6328a033c025097612dc25c8067021e1a142c1858b0716167c2d985b1035611b41ed81b318ce32246048103081a1d743a683b907661d845e8807316723ddc5eb438b8d0a160c2118025229a0e1c28a8381002214c2087c423004a12cc37c83e9021e0e241c3820586e614541c080110409019e0338fae821f49b42d885ad037a11b2033c2db004a043c2d886852352160c2c3806709ed0b6e01281a98a2a143c0b8cc3f07463252087c685071606aa033c67f00ce06cc1dd846707c9019e008868d0cfe1a1421184b508de11b41ed838109320fec40780670926313a033c4b50932128c42b81f503e606a42508333105a242403388c8804b043c24c802482a313a427683890661022e0b88022804b054416d802502a22b842968c94804b12d425d802509722aa4087815101162c4c1c8800b07ba127425a84bb154a0e046448425187d0f761c8800b021e054404583ff081e0e045a283a5187d0cc62f383e307d20f0c0dd911309ed0096198810f07ba1054207837502a2022c01283b107020eec00885e707c50ec661f839718ad009608783bb07ba0e24198810f082a103c1ba815115c2022c25d84b707ce0e040088025008a13dc2ab8c9518ce2e6c64d8b5307610f9e0a8838687bb05441c3810f07760f9c0a88ae10116325429683dc87cf12e425a862887bb0e4c00583e707010cc608783bb06610e1e61f83a516090cc625c84b50662043c570808b162626141ee8497036a1be41f38ab70b8e0e1c56483111bc50f7608784b9096a0cc447a88f715c2022c589867f0c820f8c2968387093a2ada1dfc1b3037630dc24b4331821e05440d583310d0a0e2e33f83db228211b2198c10f066206ec7d7433182a206ac087846d0cfa3ebc0efc1b507ba125a0d5c46b08d206ec34283e8821f0544589808b021e06ac25b84b503be2b841988acd077e05440878453078e0e2a1dfc4b7096a04645b589ca871706ac25b84b506622b34087815109722b0c7ef8a9709762aac570838b08da1a1437c80cd131246cc4e5438b866212d40d584b709762aac04581bb0df21e941c54331835612dc25a810f02a212e456185fd08da182421188fd09762aac47f8b1319121684202875d0eb61d343d78331187e14242e74331897612dc1be814500e60efc1d98c6683bf12dc25a8ab9191210942148c3f22aa2dba0d5c151096e06840cd81a50972129c0d58ac706622b1492481e103be12944e38983140a2ad4090806b067a422c84e4331897212dc25381ab158e2c4c2e384a5156906ae253810f02a22b840458b130356108c19883c115d60e242a58386878349242fe8a1683570f040a8810f08da06ac9248469094e022c58984a5082e0e242a5838a8783054425d84b70cea1a1426981ad07821be42528aa287830544087867509a606ac23583710c0617f430084a701162c4c25284b7082e23a41024331897612dc19881ab035a077c237925d0d0a0fa45518aad13760f044fd4331a492134c33a86770d2611bc9318416821f0cc4252810e871705445708c94821f0cc41c5815115c2022c25989bd235a078433d8695021e107c274896e941301ac58249bd8662129c25484b7174a12dc1fd898d125e328448e496f8a9632521c5c151162612dc0d6924909a61a4c2528417019a0fec1c54417897612dc5758aa2871725f44c585c713190cc60a884bb096e12d45558331019a262425b84b5160a01ac4e54331897612dc25a8aab12de1be425c8ac306620e241c588fd06ea022c1de83bf09ee105c01184b5096e0fec4c480ab01e125be25b84b509762aac0a8858b151e0ac45f9433182a20b6e62b839f160908161de84f682a30b6c0a884bb096e12d41988aab040a1be43fcc0cd0d970fec4c443878846322c212842915b5081625a833102a212dc25d8aab07f62624102909f1411081625b84b502a20cc41fd8989070e05ec02482048b7f0f8c1f28685037611c2198c33102a20b6c04584b9096a16fc3fc837512de128456589090d9525be25c84b507c611744b747f98b7e0cc40a882db011612d44c28bb306e21fe437c8be1036a242431e84968ff30b6c33f8497066205442df898517660e2c25a83fb0942263c48487f8930b12e425a896f89422b2a2dfc3870846054423e82db130a1b1c0458151070e0cc421184b517660dc42df8be1002223241c0882d00ce))) (q (ReplayFast.packedGroup 6 0x1e2439a81cf09351256128825f1f6626da249c0a905760adc49089a108ff02b48f1446f809211ae15d892088cf080c90344639836307c4db89cd08c30d0464e44318a1a4072216c72f0e621eec3d3866d0c25105e09d86de87cf09ec574823517010f8626484310ec61dfa1ecc15f0dad0f0e19b909902ba1c721dfc6430ba90a5e2ba80a9052d0ece135808d21e90ec615985790f550e2e0819274870f0fbc2bb83d886ff141427f85091f4d0cc60188ad485ff139c26f854c85df3e4c2128f8882a3054479b42df89ce137c2a542a983e60aa216dc67f065d099615b9232840b465414041eb81be02720efce230ddd06ae5ef8c31189106a60f580790d310686357812482eb1304261810e82a33de42128f7281172c240fe407389963ff492f40678ee61daa012c4b9034a066c25b84bb0cde00942e0806700e6022c0a88aa715b211dc4dd8aad02ea298c4fd417580e6022c25c84b700ce12ec0a88aa708ee009455689bb11b2236c2e0866f033606947e7806b075225d48d7833514be47948214151893201ca087c52d0719022e0398499004a0e1c03980670cd612ec25b81a10336113455185c1094e12a455789fb076626ea03ec175011501ce0128073070e11140398387004a01f4311848480fb0dfc039c1ab00e60e0401f80f100ce25da039c44d0049019e033815100fa19dc01284b50776128c330849d0df206d4066810f00e60fec4c7410f87f625fa039c4b502a2019c0d48673004a170433581a1033601cc08c82df05de474419789f880e712d40a881a900e6043a0d4c3fb126101ce039812116dd043e1fd891e80e7054403e80670cee19cc012861f077611141f1807308ba11fa03ec1a900fa043c25b84b509722b0c0d48609004a0fec2a18989019a328c1f381718a1e152a087c4b70972043c1fd8983019a482c536410f80ce1a4c0d48609021e00940d585e908e611341d881710712152a0d5c38b004901f601285c10cde066c2c8859500f906a60a88067004a12dc25a8621159905460878067004a1a54349815105b612942f44151899e019a087c06702a2133c03381510d2a043c0d484e109d212e425b8ac50a96150c64a41a980ce054434a80250b62138427486770cea11b42a581bb0df20f1c0b84151821e00942d880670cee19d425b84b9096a2b0c0a8846d0376272c37c8b05096e12d4035838713120f248bc415180ce009430f80250bb61212087c0250b62019c33b8673077601ce1f181df0df1019e012866b033612d4033810f040a054427085af0b6216b40d585bf035205b436383bf03be11b437c844508c627fc54d9217067601cc2cb859121a906a601284b7096a06a20d5c02502a2043c03384b7096a0eec0d4c5db15710546102810f00ce009425a81ab0352054422288ed04ca179c1dd8be084cb043c033802502a211140d583bb004a14542e0866b0342066c25a84a309420f3c4ff8abf012a0cf420a415185b608140d581a9021e019c25984b5141a05420d4c37506e60dc45d941518bce0544198864109ee0f0c37c81c103521a3a0d5c205021e019c01284b7096612d447f8ab911fa10f4226844503560e240b882db0bce13dc132867d0d1217f492b426588da06ec0de86f90ad21a3a102c10f097212d403382ff156d043e252810f00ce12dc25c84991569043e24c810f094a036c03384b71749043e012810f089a11141c3410f80ce12dc10291ad021d08160338499096e11dc55d89c1004a1704337819b034a2d041d48fce821f12644be406780ce129c10240678972043c0338205096e1264563410f821e081403384a904ca19bc6944265896e12e424c8a04840b019c25c84b507c22b2c25b8ac3084600942e0866b0342066c10285150776128c1e78a07012a105419a833b153e05dc363841d04c910568808658840b043c3048423004a0f8403384b9096a2b2c25b8ac30b8219ac0d0819b0bd216c41dd84a30d8e281c54f833b040a27221f0c4b7096a12e403384a115850ef60bb82658c920cba087c067021e2b2401284b9096a23d447b85c10cd6066c2ef85dd0bae2b2c2f38265077319643e7873506bd099625c84b511ea23dc25b8ac3066a17ec5378b7704ca17e47fb410f8932043a1d9c33d0409043e03384b709722b144e38415235a28244c14067896e019c0d680cd021e0ecc1dc84d308ee0fec4c543b9896e12d436543b3821e019c1d984b7096a1fe21d9c609084600941d983b90a2a0f1c253907f0b7d0ee61d980670c1207040dd80250b8219bc1dc853d0c1a1f043b383bd15ee143c2e084b3085a0ffc238867d24ad0ef61d2839f18510ee61de83b380ce06b426986090382108c01284b307c21184936868f0cba17a41c5c5150a1e0dfa03ec36300fa183a0d4c67d08ca077a087c10f00ce128424c81c1096600949368423071617a424281a88717043c1dd83e300ce12840e084b3004a49b433581a1033612d42fe8ff70d1e19141c483710932170425183b90765043e03381bb0846009434285870b060f84237847106ea16c40878623082e0ef2087c68500ce06ec1f08471004a16c421184a10bd214541c5406780ce043c57c841500cd0ee6484882d10ae0ee446444158c4e0092087c499021d0ee619d8205a1fa4272087c3e700ce108c012810f040a1be41f2858306e210541dc84178a2a) (q (ReplayFast.packedGroup 6 0x22942df819f120a15e435d88fa82cf12ec2a0866d017a012c47885230aee19c4367883710a638a205ec6f7009620ac37b85f1067618d40ae804b03921e8c3b380bd1132059c46987cf023602ec40247cf86e20dcc1ba87d711de12642df83e3033e15d47f041678976059a05ec04b0f4607243d588d3231e26e425d88ef0e66069c27f80bc8ecf1bdc02588828def0cec2a086350b8e1b5e32c86d38f9e1cd44dc46bb95be1f2a35cc1d324bd17c62a0804b06e20dd42f8466d894e170a22cc40108b117c62f885f30ecd17161588ffa8b87012c24288e68a831504473458187a616022a0c5410b5b012c24245a59bea10946e9458186de0dc46f384251b9d15161b8837306ea37ac6f683d31bc11506448854106de0dcc908454186de0dcc1e7898b102a1264480815f094e243404a833d05761b5a025c4ab009502b60ee80ad2059148e1b883750be226da28fc37306ea1e348a886331335127e06585ac85271ae48a140c18472265c2a187b08097012c25280c1095a216211cc37106ea17c42f985c4842b0dbc8b7419f897212dc47940c180960304252890a8183012c252882f120e0a4c40880c1113e046c46f80c50b02085208dc37106e6472a060c29303921b4c3f683650f56237c19e89b90e5e1ccc36486db0e52311c08d811f132e08540cf80c10d5608e47ee8b2703110a4e369833d00d6421a10ac2150473127447f421583921b4c1b88375096e18cc0af81a71c961e4445b85f10a4505862a29264809715048df804a825f0cec83a40fb86e20dd44558a7f11ad012e02584ad1039012e02584ad10b5012e0ea88630a820dc41ba804b14fe131424188e68097075426487810f76012c336812e8097075425a83650e2a012c07d812f027617cc74c8359226a054c30881ed01fa13f411c8521009a00a47f186bb0de603dc37284c9190e08543be857b22a104be256884481f716942e1861080971c540ea836f06e20dd40258153027621140978dd507363782025c1d5096a108c1b2802909921df43c4804b01f6049c35d80f702c222cc0b28163042a1f940328698842b17cc74c82c70c2105861b2837306ea1b1c24f88490fbe21140b08bc92269012e3b8802908460dcc1ba905711661b1c24f8849082a21148a886131d32105c89a82930a3e03f40258239042a049c36186f691670dbc1b8837511660d641d083a71e6915064c7883703aa243426487810f761c5436489a908460dbc1b883751376046408d8ed9137a115453f88bb1d3219b41ac85410226168c1d083a70ba23cd460987ae937b131424149bb83aa13243c086c902a6214e1b88375027a04ec429411386e20dd43088113136f17cc429441586e20dd42f885f30829059e2c0816693531114473499f856e3ffa4cdc8ff0d8e232a2cec2b10b39265e2bb857911be1eac44f40bd817a20124c7c4ad0956217a4c5c4a910b526268bb9252930b12a440e4983839a057c0c3497f8c6619624bec50d21c125d60b5832a92df18242a8415186de0dc41ba815107323e6c2128fa292630fec404492f83ce00c403d90e691fb079c283855d22763fa2476c50d16c5239e1b78371192d01562938054915f37dc7ae8dfb084e3e7a43cc67d0ccd214e45d8a7f11f520ce1018831816209f23aac0950a611b4e1b88375027604f42e2c8b70a4729fc47b4415908a29fc42943d78676057431a857707ea02f425d8531216e105436985710e361d543c685c521b20f5c61585231cc11fe619d914a8f57162c1b8837301ae0faa3d1c37106ea04ec09e87668ea3035c3a84767915e29fc47347639f62441a3aec33920151d361878fb08e3b126420f46fd85920c2a36fcf4b1f2610ac6f746cb9bea109c7c646af839e40d2048c091078919be0f092488cdb04ec895466ba37e249232ac7f5055e2192322c0a90bb511b615b846c8c87287c4ea91bf144511b615d89108287050c23646418c82165c8a746419e9a16547af4629856e495230fcead1e41183e6fc842b1f4918362b5832e8c03038c0c0800088db17f423642c78b460b1a2fdc0b12025179e143808904fd177e13b8bd684bb0c5c4cf825c8bb7032c15345d78d2a11dc8d6459b8caa1e8c2cd45d5935201b4035899c8b6f18148d145b3891e47da2d7c4e909c2152a2d6c219054d160e2f888788a9b15cc37e90368a63057419d81888a2f0adc15d8944892b0a2c12d446f99322fc42ca8c7688d731f4040446381ee07a42d180fd0dca1a641088c14856b0ad415d82b71242268490f89b087e713a42708550856b274c23589d10a2e248415a89b1134214c44cd833d08de035c4df83f3092a426c3bf86d50406118c04a828088df11bc15283f9092914c628b8921056a26844d88519816a478a28bc5172216266a28bc9d308d6274423780cb054a09444d890bf136e43643908785210512ce2db82d088d711ac27f89b088df11bc4e889b109fe248415d84b289ff032c90544b38966274c27f899b0f9248242c58759137d13fe23784a913a112ce23784a713a1124e5688aa088df162c4df83f103b613343c489b10e6a124c4e9846f0cfe0d843e483391336483c4db4493892612bc4cd44939362073c237858b137e0fc433f8677106620c426687890e6a0d8419a90650f8a199c2d98ad1207d11be249846f13a5124e2c589bf07e2124c4cd8497a136) (ReplayFast.packedGroup 6 0x22b40b281cb2205019e08f85bb0d0a40e403387eb10aa0f4e0e583d680cf1f2c03381650ef2210c36e914685831fec3fe880b1006019c40342119152234446a88bd00ce23620f2c1e50422210c423885500ce2132108c211118e0afe45388c1119a17dc4434211a22e222443b888100cf17dc03341e5a22e22120b0c6851925047e43a811f02c212bc4204161823e060c44b83d303ea07bc0e6815d066e0d34179811906be1ccc36d8160830707d40f9834920dd047e451841510820cf40e683d303ea07bc24d87330db6047c17981190306225c0b389831139060e19e81cd02ba05860c1809523fd047e451841510820d0444b8825039a126c39787bb03ea07c408f88950b6e0c3c186889b11420584432411f839a126c395871b21b23ee431a815d0e5a1e7c39986db0e5e1c5419e87e303ca0afc160813b07aa047c0c4865b0fb601e412d87d90e0617d4350821106050f560e6849b21761cba1e9c3b111460f5419e833910820f4c44b43d587aa210420ac34b06e50f561d888a30b820f5444e86d312fd0f561d888a30b82059c44b86350dad0f4e0fa81f3068e25d21d8c34d19d90dd604a911686e707bc0f980b5050905de0f781f31061059e0bb816686e307d40f9834520dd0dbe009849282a717cc09d86c90e2a1eec0a98e990c22046489c436588ba43da192c32f065615ac5eb4239a4ca303c22d42158d0a19dc317419f971a0d720b6cd0b1a2216ac6a3416783ea07cc324833282a30adc49b411b829218148dd8cdc82270aec15b893c81f71d6492f401391ce004c3168214817b09e4192404b82be1c7a010c25f1065004e2e184a7017a046c42f80fb033e044c27984e3009617a4010836f002620dc09981210b4a151208dc11b02ce02f60cf85410b8e05441b2819f0a82171c08d80bd06e60dd446582390d8e23fc319816c82a3067c2a085c7023603ec25d811309e6138c02585e906e20dcc0a882390b121ee47c18f7107aa147a0a8c8e702a20cf42a0819f0b8e044c27984e3009617a41b783751ea23e344c2842703a630f4254884482a30dc41ba8a7f0096120208dc04b11ce131424240fb833e150407d81510b8e238c08d890a82a303ec0cf84f309c6012c2f4836f0b5a13ac0a88f5c82371eac2a088a5023620642a183b081f70dc41b9837501f616fc1e940fb833e044c27984e3009617a405e854106e60dd447188bf0b8e1b1c7c688db0802235c25480fa87a7067c08980bd0a82012c010801306e60dd41b285c7119e23ec41b86c7095224140998eaf10bd0d960cf811309e6138c02585e900420dbc00983751ea23e3421385a5095204ca0cfc113017a1504025837306ea17c446188f10d8e23ac25b8633033e234c3d5811b1132201415985790a861e820cfc04b11e2067c254884f0aee012c1ba8373017a230c36388eb0c6612dc2f8878d0e5626e20cfc04b11de044c478837506e602f446186c711d6131c25b877d0c6617c42bb878c8227012c089837106e60fbc46991cb07f62012089c4f309c6012c2f483650226067c1e98397084e012c010801306e204cc6f343d386ca0dc40cf84f309c6012c2f483d2833f044c1b2804b0042004c1b88375084a10ac1cb81331bc1044e1b285410952044c2e3842b033d100e83e84c887a70dd41e9411386ca0dc427984e3009617a41ba811307a70e5c7ba4113894612a41b2811309e6138c02585e9084e0f4c20a840108b10f4e1b7837106e60f4c6f38195079d0d9620184a30806044c2a0836f06e20dd429185c70952242c1b28f3507a6238c08d83fd10310d962e3842906c9148e27984e3009617a41b783751eae100c1b98371209a105420084a908b311641fb88de88b30dc41b98375023616fc40483fd11ed105646d84a9023623fc1fe880c8807044c27984e3009617a42a0836f06e20dd42018f571e6a171c1e988e302360fec40c440389e6138c02585e9017a0dbc1b8837306ea100c826841509621b1c45f88cb02360ff43ff441586de13cc271804b0bd2100c1b98371209a150424c80fb082a100446d811b07f6203220ac36f06e60dc482688d7023624c207dc37106e60dd422a85bf01f6238c4258fc91051100e08984f309c6012c2f480bd0a820084009837106e60dd42e38429119e1b1c482840111f616fc47181330b01044e27984e3009617a42a0802106de004c1b9837502263d047a385c70852374409983658952067e48589bb106d044e1b8837306ea044c21283971ec9044e27984e3009617a41b88373072e3d9a060c5f30c2102f605e84a9018102f62a08113017a012c4278415067220740e98cd28183030405e854102262164025819f109d0306089804b0182296447740c189461504089819f018105b632c816d0f99067e31a81db0eb9030608985410c6a23fc25b85c7018105b63dd858880cf116403387ca822719b405e885f0226059e254890a822719b405e885f02ce1504291804b11e212d40cf890502ca420c3be87710f1a42b4245811311c61eac0b641138806158484187810f761fbc1b2836f06e215f41ea81130b9210947f68f3a833f19b405e84a310bd05b62bc88a482cf0dcc1ba86310c6e05b448240bd8cda02f40b3890b009623c47a9883682cf19b405e81670c6e126448241678a8219b405e804b11e2148c1b8837306ea059c47187ab0932))))) (q (q (q (ReplayFast.packedGroup 6 0x19343248019056605ec0f2416790f6059c44446498682001231ec00506961fda155c2ab0ca90a16142881e842308443fa463b80ba3202308c0930ada09ba302c0d5004506660af9057033226e22fcc2271f7a14e20efc0df0056077c921440b81fe102a2facd4b1eb60e947c845f189da14bc29680610045172631e86668b870d642f991aa8027004c884407d802601f209cc013027116fe00985f88b5b004c93445ab80264162063c013018d169600990548b3b004c81f458980261f522c2c0130c75051600981448047004c01144f7802613da2c0c0050afa0d3441a457d89ea139427884ed1045158e6488ce28ac303f42d186e285230a441e740fb857603ea2a2c2bb2001150619e897e8a4715e42ce451f8692411a1ecc33d07b101ce0ed807289e700e437a44eb8a1e485a1f3cc5b07cd138e0eb925e878311dc1e044c99a5e006205ec0890179131e0128b64896b00945f5449b804a30ca249c02515f912360128c7e88b700946014459804a2f2a20ac02517290f5e0128b3087a7009464143c5804a318a1aec02518e90cb60128c84863b009462a42fb804a31e2160c0130512006480442bf8392161209bc1ed026d0abe0188bac8553072484e429189460f12147c2e500090a3606686f8850b07d40f8813b027a219c2db886a80cf07d40f885b711ea04f4416400580ce12bc00242179c3e054c3c04211855600620b5c1f503e205ac43b85b7110a04f4410416b82762082033c067094e0012041d00f0531019e676816b03ea07cc002906f003207c40cf887b107a222c0ae81cf0422019c72e831d05220a3c10b808310ed085e00c828f052212d417c421183ea07cc002906f0421020e25a81f503e2447c399872b034e020c3c6419f856200620bbc2af003105ae0bb81f503e60014837801919da34740b5417783de07cc0bb827f111505de10b8177033e12d40fa81f3000a41bc00c81f1107a08440ed815d1cae3a34742828d08b2069c399835e842f07d40f9800520de006467687f704220abc742419f83ea07cc002906f19da21ea0b5c2111d09058617e81a682b3494c3e487f2823f0c7c08f8320827f0064186831110ee208444785f30d520a443c6400583ea07cc6768893000a0aa419e832b02d620f2002cced000a13d427284f109da208c18688770622223c0f781d306be054c3974067803207d40f881f31d1a3a741458e66803f009460e400580ce05dc00c801f0556001427a84e509e213b4449887b05522f741ae87330e5605640e9882280cf006400f82ab000a019c449887b0fee0aa40eb925317ba0582033c019055647fc03380b51a69007e0028019051207d40f881f310e62184434801f02ee19543fa8e5d17ba3a1474e80bb03ae04fc148831b0e661cac0d39151026a0bec2f5830b10cd0586399872b02b300640fa81f103e639747428e9d041a0a44147831b10ee45440d380838bd641ea00fc873067221a2002c01903ea07cc0b3832d065618c40ad816b003e21cc481885d05560734002848d0ef21cd41b14005803e21cc0b088b9062a006410682ab03ea07bc0f881f3000a397200fc1f503e60cac0b58161062a00640f781f102b2067c142820d0556085c00f80059c02395472d90370ac6020c38887011f82367438686e705d60014732401f803208341e58167062a13d40fa801f03de07c40f98e7b1c0a396473486530a0e157c73e82bf226639e210bc1f503e60cac0b582c1042e20f2002c0050f0d0dce019916485830cf40ac42bf8b562d2c3934285867a210a0cfc33d1071056600c8159033e0834676886082b307d40f9832b02d605840b3801903de21dc458886710860aac0ac83d8833f07c40f7831502ce07d40f9832d0c620cac0b58e571c0609fc00c8d1d111220f40e683d9033e2db4018850b205240f20b0c1f503e207cc196832b0cfa3eb20acc0950509047e12a86a680cf07bc0f88e0d1cba08c46794019823e00648ec82be8033006408f806703ea07c40f991d90b760a8434285750cfe02e40da903906661fdc0ed87fd0ff612d40b082c102b20d2c3f942c183ea07c40f98ee71d1e0f5c7364161866a0dcc1e940678032036c08f806705760b040b082bb0829116617b830d10ed10560fa81f31d3e0c5c7444161823e006415d909103de07cc19a816104fe21ea00cc019023e019c46e8577097607d40f881f323b216ec150880f057e1a1433f80b9036a40e419988b5119207d40f881f30576075c74f8e891cbe0f5e18d82f9863a0bdc17c8fe087ab17ac18542bf8032047c03383d5057e203a1eac019023e019c1fe83f511b90f4e3fe83370fe50b067ed9091057f0fc440042a9867221ea07dc1d701f5084641e833710f507963fb887d107a224c0eb87590f9105860fa81f306560cb40da867f055104fe19c925280cf035c2c582a8803312a408f91d90b7607c488381f305421a1481c84a503ea06d433f8333037615d427a801f003207bc00e8011094e126420f816104220b040f28095016e09fc19a806711ca23e446287e907a62142033c11f0b7607c40f982a10d0a40e425281f5036a19fc199857500ce231c15f884680cf12ec08f85bb03e207cc15080b90d0a40e4252857500ce217445c8903039605742fb813f0c6e3f82033c4bb023e16ec342903903e607c415080b90aea18d403388e9109a) (q (ReplayFast.packedGroup 6 0x110c1e38009096219341d490a10aba3192031d0810dde1ac43618507005612f425f81750c9a12c4211843318760db407f817f185e24bc5938063024905fe5e38bc5205630d20bad0810dd61e5c28387d121422f142ae8bc7185d04fe08f8ae3027e2bd41e38afb161e0cc457f413f827e047c571817508621d04378817e827f03b45738b670c5a2f3208fc11f027e2bfa0bac42b084e2c545be8b02827f03b408f83cd01d200241d38c34823f12f42618bd312ed03b65c38175023d02660768099049a2e9a076c2e901da060c1738bf5079a04fa0c1c099048e070c34582a70362080c07a908881db02641268b99001102661748099030e03b4173813f85c2060c2218433027e314a04cc187013200241e68b98830f02645d341838d0219e425e81b1037212fc60340ed81da02640048b07074e3102076c3cd0362070c25e84c301de25dc63d409981320b5428980ec827f30645ac8b2b189a2c6c61d40ed837e1a1c189926b06150266316813f079a144c0e181b101da1a2c0e1854f013214bc153413f82ea04fc62c41778c5a49aa0b5c44313e9059e22184bd098218b423d41658982130c5ff844309ba30120b0c24b162d056600d8270823f047c62c4099897a130c04c413f960e0e6c62041378a5e153a09ac17507362e3a08fcb07073e31ea075c50b179d03a625e84c10c5a120a073c1fb0dda1bac3d98797016f174426c8fbe813305444bb8bec8107002c5944071874e0022034c1d300e1019e2d185030ca6157c2e887af1f8203dc12e4053849a0822025c2d105a62dda00ec0530032020c156801d000a07d40f781f100ce012c1a0834b119a1f9c42387c90e561c1c03488a7041a0a3c1718e5b1c0241247328d9d0a1615fc2bd856080d3001419a81f503e216dc4628827027a01a4843404b80ce014c00c8083055a02ec00e80e907a2001419a81f503e61f84449887b02ce0d0c25b883d03ae0f640af81590096025c04c89890e661cb4394879f1fba415c2a087c708521684741813716bd019e029808300ce02dc034857c816f014c00c8083055a07c467480530032020c15681ef19aa014c00c808303ae019c1568005066a07d40f9835b0e6633bc678831b01d5019e029801901060ab405d801d000a0cd41a581d700ce21740ac87330d6e02dc1ba80e6816f01a440d4067a22e020c002834b03ae014c00c82ad003a019c04a80530032020c15680bb000a0cd40ac87330d6e01b40734083803a014c1168005066a084440b87f706820d2c0ac87fd0fe61ccc0e686db0eaa445a00ec3b1003a00141a7883c803b00141a68371039a00740ae887a803b00141a687f70c9a00141a68371023e1adc00e817b002202dc029822d099200640f781f1017621ec09a80830afa01a466a4083800a0d3432680830e561c1c00c80bb03e203ac14a82552142398a075c01901761adc0fa81f1041a08c42be887701d616dc012910f110904d66ae90af1ac1047e02987330fee020e00283351faa1602029c00500a6020c40b834d0fed020e08f800503ae05dc19a80830d9a20840b59114823f014c0bb800506960d041a688cd10ba019e0ae81d7003202ec002833503ea07c42bc90990e661cac383871b209240bc0338903096e3fe431b81a705f21e3409a83d51171019e0028335093224241fe909080a7067c1428005066a006402987dd0fee0d2c1a087f302b21ff40e6872f0e661cac396863502ba1c5436d871b0f3e0f0c18f825304aa1fe42b88659242a061c017917d06220c3435588130fe21fec231913480a7001409f80e906820d2c1e883350032014c423909924e61ccc39588c90e521c1c24c902f118e1f1c7ee4053803215e4002813f069602ec19a81f503e218d403381d706c21ccc39587350e0e41240298855096e05940d3878d02c204d42f5830b1085014e00c8579000a0cd40eb83610e561c1c82487350e6618d405d815d00a612d40fa81f1034e1e340b081350bd60c2c458405382ba001419a83610e5a1e7c395871b0e661ca431a80190af212dc0258fdd0f1a1f6c029836b023d019e002834b066a126417e806701071ccc1b04067800a0d2c24c82fd003215e405d833506c2020c002834b09320bf431a80190af202ec19a83610e6a060c42b815d03ca00940d3816100ce22d20f2c49903c904fe14284b5000a0cd427a84e509e213b40eb8361027e060c368413f8032001419a81d706c21cac383902f09322224319813e850b21843fa8005068221a41a58839069a21cc15587c90e5605740e6801901760a6401282850d490a66002834b10720d3443982ab0f921ccc3c2909b10de126414c886c8557006414482aa82c3058433841e583ca203a17ec1d90396215a14cc37507b103a607483fb07de2002074c0e90032001419a82b12121060e3998785099503a600c82990176060c002833505fa03a404a911710790bf6002834b0caa0a660c1863d0fe5060e00c85790306192440087fd0cb6205c0cf815d0032031425d8005066a07d40f881cd06c21ccc3958ba90e0e454409a82990bd60bf418587fa8cb70ec43fb46498c92060c0f2817b06a20012324c1e5094e222a0f2c005066a006405d837501d1060e002833503ca192432d81830a8a238232dc1e50c92195600283350a8a21f2324c005102e0d243fb41e5800a07941a087f683cb) (ReplayFast.packedGroup 6 0x24aa150d0710a720f0c92882a08f970c3458e47c78432093a302c1b5035a065a160ce0b1c263b4411f8cfa854b0b04152453b9a4e0ea47b043eb844e088c112805707d503460688604871342347cb4191871214ea0c6ce47084a393204ec191031a02723d5cf4d1f1610947cb47a3885a1392368c9ff067a2afa194c6d11481060e0198d5e82b315ac19481590305161619e90908637161433340e38636038c0728cb28f43359475380e119e518f60d58be9074a2bc21cbc3970c7a33621cbc397074a336a3cfc55d21411c7e38f83ce8f1b1e342128d37072e34aa3c6c7711a7d1e1e1cb8cc4828f251419c893a81ab051c06a4771872e34ca3b3cccb0856353210bc1d5042d1d8e3d689408cd72504335894481ab03548f7475d924a0cf44a241d983b2073c4874207840e146a3acc51120d502ce7958f15084a3c92023c0b3008d1cb628891548e3f0eec25840ed81b203b200ac017002905f6658817d19f91c468478a148ba704d427b405ba382016c6a483a31a41016e1d483a51eb1005600a817900b51736288813689ab174c26a85cc89cb074c1b1413182621392381c511248d0f7622383dc8e031774317830a8b7716ec19e833715391bde11981fa8deb142c7d346458c8a2842342c5911b6d15a689f8dae82231a142ed410d821a04422b2c1d317210bfe2b28569020a0bfa378c3f714691b8e05490951421106e247841a822b042408a43d58ad6159c1ea46dd835a0faa273c7632241071627384df038919f627384df0a9d19ce15b923a8c5f19f4339862e8daf37bc6c181811e3913be277828088c7118c1e746d3836a0a92368c33914551b3e51c833d13b1063e280818e84130fdc10446cd8d2a381a363c07b013116ee4fb833914050cbe2ce82a685930b24197867d0df9047e24c84cf2062047a2d2c2e5050d0dc6015917e86df0dc41b740138b76004a2c4c6bb0b490f0e35d8588807b09dc01e41c384ee0f0a067c0cf03851aee8ec801c823f082c08f46b386d624ba355c54724991a3e19d90fe80cf3aa476e8ea11dbe019c74544ef8d1e0a1a0e2c4ef03891aa67248d488d4b005c827430b869a0c2a088c11101391a8635286a08d4f2d6c82946a5867a0cdc51746a193ae277a347c34117760f3a047c08f04e51a2e19a8d9a8d0f43048274681841609ec863805a8cf326bc4d991bf132519c67138aef1e2919b67068aef1d4519a6120823d19c1198e7098aef1d65197e4f7833d14f1196e7ff8a748cb326cc19c89a6825b473453b4129825204b4011465593660cf44c946499a323c9c1d48f1c8c7b0e7c71640998062026208fc27b023d18ee4f683d914e518de1b588fc8c370e8466f414b8296027230cc0ed0265180e8f984828a77180c29d433386a20b24199411b8236120a2f4c4dd09d217a230bc3a919b50e761ce839f19c5183e7b7860f1ef60ea4698460f873a0e7c6a745ff9efa38fa2f5cd53084a35122f0c39f1a05177e7558cf307423a922dfccd5074a383a2c6ccff073e3b0a2c0c13b22da44d22bfc1bb1f8e0a9a2bec06b124915ee24c90b88af310d44fa454d88562c422a4c5090a1a486472945418cd2152229bc16702ea114a27ac2d305c6045a278cde50736333a276c52d222513960958022899338c41cb8e3a827316fc31740a5814a04e20a5c0150295130e1a882d306650e4e00483928863197c21844c18a023f6225ec35705460a9402b84bc827f1a4409f44bf80863eda25ec11f045112ce18480e888f7280455e91bf1581118e2478bc28863198c0744421a2422f0a1fcc60f1eb50f5630b862101d1052e00d814a8787177c26f9012876743e4153429985320ecc68a83971a250ece1cf83a51e210ec6002858506150dd60d781c101e90d6e5cb8126869f0d3c68d835b1a2d0d3e1a78f1b073e3c7a1a7c34f06b70e741d48d14869f0e8478c42ab8df20aaa1a1cb5b21c50c6e18d8d76863f18fc185426b81120c94135431b81c6037c68b430b8bba0bf6348866685f304ec0ec91fd22690ab62c682ad19b20ea471942ad87460e9467142ab8a72317a14ccf191a2e0e6c789429582ce13da147c109004502161a982cb010a008a142c0170841099e7548d6d1dbe3b7458d8ed684ab02a4153908882ff11d423886750cfa1a240bf42538a16409a108c031164d083601786b3000108261f789fc83d7157c2a6407180f601c20d0c02f03422c9a0b9c2d305aa0a1a0b7c17302de008a013c02703d507961fc8ffe838b41841e741c384ce05cc86e82a4837f07dc0df823b047a354202dc05b00ae02720dfce1d1dc608fc68241b9853a34e20d8c50703f50026004863a833f002430c418780120eca0c1c009096505fe0049256810b00240424175801249c20b3c00924d905960048faa827f00242ff4135801232a208fc0090a6d0416004861a81db002408240e980121a3a04ec0090389001e004863b0721000e0038003013902665d585e080e342040188baa80c713a4270854e8013026403180ed00e22e2c0b3800902ca2e3c1d08aec80e302640318aed074e04d4004406381da04fc0318b750c5a01c2031c0ed00c603a45b34063823e03b409f80631656059c0b28009165a0e74599406380c631340b3816500120e8463040638056420437786c30d62018c0bd80010142001c035812280c712f425f806302ce))) (q (ReplayFast.packedGroup 6 0x171c3b640bb8d1a03cc1fb89ed13260fbc4f2858707f6249c0f085d70d9a03342538499017627a44f389f113d60f9409e840107060e4c22b815b0ed61dcc82b40f3932602a42ba831113aa151c2b240bb93260f7c2c589e101520f2c0c3853d01e6249c1fd80bb03a201ac1494187894e27c41dd89eb0c660f1c25b83db0aea061c2cc872908ee1e444f485f7061e278a0c3c4a513ce0f1c253859913e211dc4f483af077627ac31990ee82ff075420141658a161faa0a9c5030e1a03dc26d87af028b14fc2e5412d8baa1aa4680411f9dca3aea06ac30909f5031e883858b0965021618880c9010a03c4863808704960b9c18682e305ae047c19280f1015e021c0a280c701061cb4242925b2442413c05483cb0519031e04380f1000a02bc053803b0ed214f4211812b026212ac06385f1025a19e42a58511041203543384145800a03c405780a70ed207848598687238e04c43968342823f032c2ed82db2195032607880c9010a0b9c171830d023e0f348db805a823f093c10580af014e02c401d812b095607c41a78edb0896283a064c0850076029c0f080f501920a3c3b490c7204602bc058830d05c60b9c0b28005030e0cac26e8131023e4554915411f8b6a187a042c31101e2047c12682fd061a0214902824b05be05141e692230bb62f5c91085f5079616546054145815e02ac0539205000a14f42428483084612ac0a2817f03ea04b4336918f04b104b609682ab07ee054a104c22d0fde19b4892820904b2366c8df83f083eb02bc04a92050bb6441c054849d03ea18ea0bfc511086a152c296817e810b093485981e10d0e48143b482f3015603d40648085079a078480380af068733dc2da829882a709644d181d5099a1e043c187a70686054c2918a448687148c52642fd862203c404382fd015e26641868335231e181a17ec11f010e092c85981e1015e0cd434384a5079a0bf48118cf71346252c87642fd8a6a33da0bac62f05f9047e078811f0622129c25583cd090a016a08fc17505a6047c0578342823f03c408f83cd00b50aae09683f70c9d09ae22183ce83eb193c1f683d8823f05d4135811f01e202ac053824f0416021c1698311061a07d41e180f105560f3450742ab8c1e0aaa0fac24f041607d410d80230596434429c834f0bbe2e84096434f869e183e30785950c7d047e07880ab04d6093c3b48175061a078481181650d02021408f44f589ea3612303c81314aa3a5c53a45c3901e3baa27ace4110323e52261cd3f1f2e0e847b843d994ca27941ec8a5e82eb05d4135824f01e20f0c232c3cd18bd0aae8c785c282eb021c13582f306220c3406586bb049e03c48638769043a086c1e680a7079602ac01184f502ea0124155445f99f6104e1d08ec082eb03c405e90232216431c2618697053a03a40ba860708ca104c22f925a8c9f200440181d30cb6054c87840bd8cfe02f484a463f8cf2197c09687190c9e278a135c0f105c2080c16a90c70d2609ac1e6922b095a431c19285b5244d09ae07882e104060b54863869304d627d431f46938406091c06585db219619fc869463f840603c412380af2456451429a89a321da048489f40d581aa120a306cbc3065516d615889e1066e291a1cac1811af90a1614283948a6b02a42ed865088cb119429a85b50c0d05968638164831b0634718422f845e33aa09cc51b0271061e8eb860d030d18862838ff32419187e30f924a87ab18fc3498666852b145431083d505290c6e002851b063508fe3ea823e903301c47bf407d80fa40c240bc547249d20568828f5e8a93152471b41f183e2017c01143f187e22a4a2e1ca5514ea170c409c54314e913ee89780e886ff0dfc27d8f610a063d7a27dc4fb09fa3d8a408c39b1bbd18ee31d8a76901f203c68683a31a0d203e1d483a51dd920367af880b87523492354c54721b51a7e284869e8cd3385c33486a8885b150c21646f583fa486c37a48098be6259a403ce9500f235f23eac7d520752016054908906ae03a20ebc1d303ae246237bcd17030232d235ec94f124e25244ab89551f92244a0a5c36706d23cc2047cd3f1b12037c76a408d84e6023c046814a81db2cf4076813281cf194c0734397872e1af21eec5010ded041e08383dc865f1aec19743718a160dc20c8c58703210a3e0fa828e810b07d404240e78a06039a264c4c91c7d0fd68e2895307ea2982401cfff135d20067ff8a5482b3056407447ff81520a8c84447fd8576254a0ecc1d503b11fee2128fba8ea30fec4958971066e24ca1f5cfb10ea20faa3fcc3ef12e516ae2d5802f006a357a2d5cd970062356a115c5ab04551fde0c08d848feb3cdc5aa8e7281a303441f447f39d661fc64768e128fdf3c4c4768e248fdb168c3f5d16703f51fa66c98aef1b5514ee125813687130e2429d83a3074a35423f3c3c323cd1f9615d91ec854341c415040d7a30a034c06b838e8fc7374c6f883a719910a86150853909ba46f23f0c24f0786317a3efc0e103151f7670e8e65046234123d0c24d0aa5038e07187a0845f08d41178cde8fb735342128d408fb347546aa91eb042e47c20dfc1bf1ca22cec673416582ca093a3ebc419115d1f56120823d19b1147e34a813886df0dbc28f47cf805a00dc65e47cb827a468211fce0f1d7208fc67a46a1813a020a1e1c7cb044d0ae635085170572) (q (ReplayFast.packedGroup 6 0x153a022c24d0a26011480980b1202a0b8416a82e905ce154c92081370c5a0a8c0a88067084627d475b40539a3235343298d4a808b11144fa84ab00a606dc0da81b3008a144c12681ef0b9a154c2a7924100c204140b7807c80a70b8422289f505d212ac0298513049a040416a849d02d610ec2a9854f24821224195825f01e205441334489a06211bc08244458f4210b63168c96882f105c3e18358884335e40c08f12816f194c28180b684af142407e85a304ad03e607c8022883306045ed435b86ea0212080c2e70202333c1ad8dfd075237ca207c7e324521f8c1d4844486b70b9c0808df906b60404173840e882318b43d0440f9be637941cf8cce86cf0d9c1d2881086cf1e1c664410182020d9c173856882030b9c0808377049a144c2a9854f0c5a14b4208436785ce04042ca83a5197d040608083c705ce0d9c6ec8dd30752330a1b3c2e706ce330c1ad8dcf073e374a1dbd0450c220ef4210436785ce375c1e3810189120ba4173840f085a194c28182d502020d9c26c859f0b4616842b98d571b7e36ec6e187950f3601ec01987430e7e0edc3de8487084610646e2845d09f50d9e17384d506ce37a41d28cc686cf13541b382e705d2103c21686530202140c2ae8feb0f321e5c3d985cb0c1212cc3f183a50889135617382e9081e10b432984890202140c6ac8dd11ba63f143cd86b122e6330a259c2d505ce0934289855120d614743c581e903da367a080c2e905ce103c21686530966168c26a855d081e140c4fa84230202174226ac2e71b5a16546f444b389120ba4173840f085a194c28182d51aae36fc2ae807b0ae61e6c3588da7004e3302244c3cd07960ba4173840f085a194c16a8489049a144c25984d51b7e36ec6d08da71fd61e547e0870917c60a246cf822709f733041cd8dbc89ab194c28181ed0b46136c6d28da306d615747f58fed0f3214743d9896f0b95122617384d505ce12242c88dd289130ba4173840f085a0f2c24484fb074637a227dc3670b4607b432985030aba3fac7f681458f321ecc0a2448985ce0b542448dc689b7194c281855f0fa21e5412ecfc101ee09720f5c31703d513569148df08967093480b425d8b460972244cdbb07463702216c2e705c236a42ca8dca8387070c07843ed885a365c0148cde86db10dc24242978ca613520f9c36d07d907760f9829681d3074c074414b86d6052a052c1dd014911c628587ec88af426c7d9877f04a21b543aa8280873b158c22b839d0c2d115e30d8e38850b11741424445999a0e8c661442d805600d4664440f881e37d209bc513026d103e207842d1bb9103e6fd8df5081e3344288862d0a9614b41cf8de6881f33442078dfe885b0e94668440f875237d2201ceed1ec2437c6ec43f1969e109c5f743ed83da46221f2c3a71a6d0f7e59e90fa837b1964035895680a302541e681bd05ce01420dec1bd06220f340e081af06ae03d40a8863c837b10fc1aa831303ee09ec105824f08de06f434681c10d120654223848101060f2c80d847087b702d48f043d988924962148c0b505210eee28485d0872b0e546ed43b58d3a1f121c9c5a118010d8e04a8286848701bc0e98547048603a21a7d0810dde1ac437387430062157403d83b7214202842438bc0849314542248776826f092409b43438496173211cc52d0463143c8c641258b4203fc36087b3024a08e42e741779e0605dc78783a91a2105de6888f0306c605dc5dc8f0a82ef3444781836302ee39ac1a78e210462372478183c71df20f346ba80e104221ac4377914882ef34440bb83431e1d05de1c98ef10a2205dc78543939a220e947814363874a3bc21adc513049a14b45a8434f9e060d3c787824d1a220e94778839f1de63c2c316906c869f34441a1c3a91e0501e603c86ff0d5a1e5c81e80a106761f42192c64523150bf631a833b0d5d0b6e2878623088a08bc20742ab80f63fac3ce90ea852f167469c42939496387a146c67510f108be330865d02ce174a104d14d0fad07d6018916b206507568b2879d0fa1061e1179004827b0aec1fd80ba81e70aec21684e2804b264c01289ed03aa0fdc70f87890e6a03cc07489d481e700944f683f71c3e1e2439a80f30279056e2d180fd06b504f618889ee81e700944f6854302b63fea074c2b706c5009601280f313dd009601290ed01d201bc18889d481d3074c07489e921e642a2012c0e913d20094493813d02af4454364872f09c500960e980e913d200944ea82b709ca1cbc36480fb827a055a012c0e913d204f401285db0432082c4f185f7227a1c5c3b7919f21662792074c0f313de11dc074866f124d03a607989ef08ee17f434a802524920f040d681af07fe03a415d80fb0c6212444f289eb0df20ebc24487790e6a13920adc02502b503ce07980250a86056e87682bb056e249c4ea85db041608647e689e2829334fc2158cc881e7129c4f880f3094a279a079c1d306c61cbc3dd80f2817707440359267212d009605d89ef0a86009405485750aca264a012c0bb13de02a434686770aea20fc41d802507ee0fbc4f689e50b1627841fd8543124e07848d684a5094e180c24c89e713e227ac2e386330f62166c2f785f30bda15bc2b889e30dc205243518c4f02b6061c3e087b90e521c1c8518bb5076a02fc14b4187817627bc1fb89ed094a279c25389f101e7) (ReplayFast.packedGroup 6 0x105c05f8b5480ff09ec2378af1009a2e040288b4f07ce094c373807d0a22142c01a835306ae10d492c83811642002c359915917ce2f945dd836903522efa028cb8104f601fc5fb852100a22c8401882d717b201f42288bfd0103168c5fc8637078e2f9a03fc07d177211ba03ec63d010200a41ab835300fe2eec03e9089050e0b8c072407d86ae0d4c03f8bbb00fa036c2c98b3f17461b1c635407f80521a0c33d868905024034402407d814201f403f808501860254028846a818700a4143408580fe0204014827c81030254042407f86ea030a03ec07d014206ac1a981af036e0d5c5ed8bbf17762f9c03f8a8104da2fe459085570a0a02040cb80b782020092040c2e707ce2e040fa833d0c4101fe03f805105ce0a1a03fc02906c6020203ec02900fe01f412880a104f60d4c0d781b706ae020404a819704fa0094080828b148e0cdc612407f80fa09440508051005209f45fc827b06a60d5c1458a47184a0cdc19c8025095e293a03ec25101421a0c33d812300a20a0c03e82f105ba199c03f8bdb17fa136c5ec407f814209ec1a983570516291c5278339016d01f60508251024601441418119035609ec1a9835707ce049c1458a4700fa01fc5928317164501f61a9835704f60a2c5238505006601f406e8b8506720752093c1ab170201f4590412384a202840d581af036e00a413f8081012a065c01280dd020310645a740dd84f60d4c1ab828b092a291c7e083370dce13cc5c240b7816e308a050c2e3014200a406e8081012a0d4c1ab828117760396446808081bb020404a900d01870d5c84440b784f6082c1ab824d0649028617180a1169e06ac0148b8123862bbc5fe842307e24574237407d8a1a00cc0fe86ef0dd61e5c35886e71f82062c03e837281430b8c0d58029173a2dc417291c3194902160288029010101f60e5825b207a0dcc3e8812f0db2450a033c45d232501866b880e11da5014e06f80e51b0d01162f98774807b013c2938235170500a6174806700c200f40148d271a7e27d42118045079a32ea022c2e902020b540bb80fd16860832014c2e9007a01140148f971f32164c76a4029820200a416a82e9007a05dc07e806100ce011417083a91ec23cbc4fa8423024e1afc3568ee30c020f346c8403d80ce040416a807d09fa02140298029007a27d421180a10ca6030c0ad83a91df615e477e40a185c2011401e816b0c9100f602282e1244e04040298029010a01f427e806100ce0b5417482e70ca6028405b8eeb03da168c0ad84230dbe0f2c79f836b0aba07ac0a98e9121be09dc18a8c2709be40541ad91b7095200f205bc07d0752014a050c0850202014c03e806100ce0b5405083a91af102861e7802909fa194c061849b03aa16447758f491d2203f42d181c508c602dc387870b01ee1b0c35887250f5e048c00080a1067e172c0a6814f01ba01dc18c858f0c163f8205bc09321be430c18a82f504e609c410184e680a7021403e806100a6164468f405385d20b844fa842300fa13f4022810105aa0f340b5843b02da014c2e887b50c921b0c65b8b471a81021617082e9010a02dc09b816b00a504de05b807d075205ac7c840b780fa018405b408580fa018404280b790163d3a042c07d00ce27d4211810105aa021469e85971a05021627e802902b60ea4780407d80c2019c022810105c20b5403e8f951ebe3c347968d4f13ea03f40148423024e1afc3568ee10c020f346c7407d808a01f469d85951a0101f603e842313ea011403086411d7101f608080290a060184033804505c20b5403e815b0ca63c5c0b5808480fb00a42818eed1dd2194c0618f050af23c1a030c067008a040416a807d1fca1d04362877b00c234341d28efe80c30b54080807d00ce3f943a086c50ef6018409b810100fa3f9439d87970e7a1ecc21580b6826f01141bb813680fb0ba402283770711019e02282e900fa0e240a582e705d20b541708101008a01f40338145012a0dfc2158fe50e7a1cec3d9879703663ba405b8f0c83673f9439e87b30e7203dc21580fd0b46430c86f91530a9a0eec0b7c1c906b2083c298414b85d20b54170810100fa019c0a583a31a2e34fc6848d3d0ca610ac7f285a30d3d052e03e83a700cd05160a283a3074e1bda0a2ccb9074a1fdc78f40898856095a03ec045020201f41e6816b010a06046c5408585c23c9a03ec9f500fa0f1c17082e7079a09ac36b407d878e16444fa810105c20f341358f2903023632033c04505d20e2402282d50b8601f40b7804505ce021404481451ebe0e5473b83cb048e17e4033414580fa05bc0428045028a35ec73a83cb048e17e462f414582de194c2d182e9008a0dfc0a584d7028a3efa0a5c07d02de194c08085a3010a0224170814b075210820a5c2e9008a0dfc1e581c303660dac0a58e6f048e17e20e1c55d07523cfa0d9c1ed1fd902260228088810b011404280899a3e34942c88d22810b01140428f4f07523d7a042c10103560ba4022837f02f60b8416a82e70ca606cc6bd83cb1e860dac2ae81eb1d2609dc044803d010a17ec0e184dd09be13847de8271062a0ef4201856101ee149c7ac87af1e7231cc1428f548367194c2d181ed0a420ea421083cb1e7e0dac8f4416f808a04de170922680fb011408082e10302489a033c3a11e7501861d38d0e808b01142968513049a)))) (q (q (ReplayFast.packedGroup 6 0x5541ad85c107c20c4452b83a70525032609081c90152254c52a831104b2071c53a40c1935e2694489909b0f021eec0548311134626c42ed80c10496170406441c78bb6082c2c041c3933a287c91f8a12836f05ec1868643133a287c3228e09066e04840cd8305066a285404a86a683371f4c8d041378a1e04dc27b403392ae01ac4d9401f85f6007c01982390335007e246849305f6007c1d3849a80cf10dc033401f836e007a0e0c43708ba1202019c31d05f6007c01981b7807e04bc0cd40338386126a00fc01f098e0bac0cd401f85f6007c2468033063a066c0e0835d087a06dc2d8837708ba46041e74033873206da00fc19b03820d7421e83d7036e0f4c28285b10066143c17d862320fe193432e86610cca04d4002801f09ee06040ea82ab08b215b41e241c187ae06dc21384070ebe1cf471e83d2836f126c1e383d7078a06dc25a41b5894e12120d2c22d11d9066e0cd832d07ae06940da835d0382126c215843f098d07060cd83cd07ad06d621281b4834b066c1eb81a5036b0f3424d41a5865a0f4c281819b07ae06d420a8039034a0de20dac19b07ae0cb41e982e7098e3f940d2c7390e862dec1e583c483370cb41e981a506ba0bec21981b5082a070424d819b098e042c0e383c50836117418e81c38736124a0e0c3c7038e0f120dac32d07a606941ae82fb086607040cd89f50935066e0d2835d05f610cc2818095096e12e41bb8fe5085606d439c873d091e16cc34d80f70f662ad422d845d2186454c18e819b138107060f7832d07a606941ae82fb0866140c04a84bb096e131c08582ed0082007c3298a7d078a0f1c24785b30836116c22e84db08b2118c068912120b62a4425a80f1056626320d2c1a5093607041e383c48383069424d84bb163e1d3c3af84050846070c4fa8414834b00cc628419b833606940e08fcd226a0e8488841c78976070e58f8b4d0ea5070625d84b9038d06d61eb83c50936142421581b4836f124c03d87611fae009a0dac7610e9640720d7c23b03f9044e101827e81f719cc089828901d103be11380f4819b00844ae813d1369008607480210ce606bc4da84e5036a2a1c0f087310f4e03ec3558a83019a02c407741b5804203a433989b502b72dfc27240e981f603a41a68029240903a607d80cb208606bc27f815b056e03a44e2899507ee1612074cb7f01d1056e0ad89c30da20adc1b087310f4e0adc12186ab0416441c55241af81f6008451280cb035e482c51a41af8196410c0d784c50de21eb20d7c9d90d9e0cdc1b78a2882b7076c0e989c281f700840ad8a49143226ac074872f0e621b243a386fb0f4e03ec355806f0a8e2974122912107060eb48e1815481f726ac07487330f0a1cbc36481d301f6420c5338a690bae0994535415b856e2862010c019035e00841ad815b0a6a0864529820b135644c41888a6a83670294862415b82b606cc2ed919b010106ce12581b32046335a0d9cdb10a2a1ddc078415b8c4a189c76d8db1054227d4127821d053a056a010c1af03660cd401080cb08fe16ec1ad85e30bb216220d9d21f035e13fc188847f13320c341af872f0e661eec3c2847b210621fc54a41af86222a242a189b5035e1e8c0438650835f2a240d7830d14f506be1fb8a87094e2a2c1f78a83136a150c0e98e97067a427c4f941ab86b6154a0d4c029240106862a980f4833f141c382419783fe1bd2091c21d0245062e1fd87f882db0734012405180a218620b3c051045d058e02882da8193014406440c780a2031a06ac05101a9056e028829481db0144076415980a20562046c0510119054e02886a0813b014404e401580a20052086c0510219029602880a4829f014417f414d80a210c20a5c0510a6d001e028800680130144004414580a2067a09bc05102cd04d60288134825f112486b412783a2433a092c3f707f62502091d26f065d04160288104820317cc7e881c914a103e674c80c1057a17040724085868e021207ac029046d039601482f281bb168c07c82c4817f0aec3e440b78c66057c0e687330db61ca44c181892146122c07f81a08143168421480ff15b9025e1a483d4810b097c19581b5076901fe8aa84e11ed901f604b869880a3014403e844308dd014602881c1035e0d5c03f80f502a101fe13d820b00fe0206014824e80ff01f4288802900a207040d78357070203d43bb800d211211bc31682df165d014601483e701020144304827b04160d54127831280a311bc03f8bfd00fa0f641728b2100a201f40d781b722c60a1c05b408180a201fc5fe807d06a606bc0db80810c4a0b945ed916314b611bc1ec8286810311bc13d8bf7170201445a7807f17fa0b645ec803503fe1b9c37980fd00fa082c0e081af0492189c578824f01ea2c840268baf10e2250c0d4855480ff2e040288b4f006a01f413d807f17ee14840428bef1f6a02045ec408584f62e0403f8bf7046601445a7803503fe1bb43d986e70eb611bc285807d0b4203fc21483930812182422a8443090101fe5c08051169e142c01a827b0a7a0f9c12986e70dda1bcc3ad87b300fe2f647da8bef0b4203fc21483930812456c0928a8d00a901fe5c08051169e0f9c12986ed0f661bbc36186e70eb603dc379827b15e2013429e850b006a2b5c07e85a3218601fc5f7842903e6102c8ab8fe30726456c0b181250392) (q (ReplayFast.packedGroup 6 0x1aec144835b0bca178c2ec80e909ee03041348071a1a20c02033c02106b61704038807f0152019c2ed821b0416032c35d90a514f2408c53a9083237e1e040128715036644f4538407f80e203c404a8067136217cc05480210bb6086c10580cb0d7601fc05289ad227a1c4c3dc858280ff26cc0128655039a26e439787330e2a1b6c181819d0311019e01080a9093e019c1888a5680e30c4401040678152008424f89a5204602a4010849f14aa0fdc2a182930b820d6a02fc2f9042d0166113822507d100b60168ece805f017c0b0402d805a00bc02c8bb919ed016606c802d805a00bc219807f2456010e2198f6d09d2465c8ac805902a500be0338029005e00b4021802d078e3b24709843324b218b48af85af1ad63b4c007871d069d019e6d780291c2600bc1168eb3245e25f4377873f018a013e172800503b5010e127836501b100be67d802d011e108c02180671d82013c1b4809b1daa038c5dc92590af236bc6b585ab078e384c76987a91d92079c03886e70dde01ec017916881c700b40478423008633dc033c45d22b2005c82884e10b720fcc6f181448087023c211802d1da2010c6d780d908ba107474f80e31c26019c76a842b0b463acc1b283c71cbe3b4c0f48ec880cf00b4033800f025e48ba021c0f9008648aa07cc02d0216023c211813301b211742518b7881c700b42bc922a81b3117c768408f805a0364917857901b20b040478daf01b248bc021802d0872042c17582e31daa04cc75384af1472194c76940d9811e36bc5dc802d0c5a33dc1f98f6c811f050467d8ed10052104c06c8e9f005a11747688e13011e14043d9922f086a1204304862722a63b5206cc02d08ba107421a922e811f1bb467d8e13011e3b545db8ed10137188c2a9408f9c261bb401682530582061c316875906ca33da016c029011e00b476a84490846026c16080f88137023c0168ed508920472016c08f005a00a4709809b089636bc129822d0582061c316875881371704047844701b236ba016c08f08861bbc39f808f084633ec759802d0a120de2047cecd011e3b540148e130a16026c6d780e30dce1bb43ad87b30141038e04d8daf0052384c0478ed504a608b416081870c5a1d6406c409b99f600a4709809b1da22edc04d8ed119f61b9c91680f71d9a023c014809b1daa0b5c74f8bd5062a0b5c74f82c11c2633ec1718ed31d4e194c2388609079a12140788287094e06f204dc029011e3b3476a8bb91d661094331408f811e3b3467d82eb1b5e109c07f8eb3026a0f3416c8ed11ad600a40718e9f1c260b045db81ed09821b9c37786b1013607aa047c1230052061c04782c0824704ac6d78451024504d63118231036a17a2095cecd0c4e04ac75981351da2464411882df002213a42948162826b04ac75989f51c26140460883cd01c504ae1bb8123a45e047611c8cf6821b14b48cb40f99d6600a43f840e39ad606041728ea681b33b3476a80291d66036475984270fe5036607f8cfb00de1532068c52d0a9503167f28ed4811f14bc118403780721f3a01ac037006a393a03ec1ef23e9012e8188134805f00bc08e807c8067005c828401b879a030c11483cd0a2246642a9854b003600cc297852d0a56010c88382a70546039418681bb0c0a0564012804b099e473a025cfa90dad00ce1e682290a22152c88d801b00860c34072800f001a14b42d782df233209bc844804b00860c34007837d078e107c1f1817d01f246dc25384a900661af402980e31f52194c047401ba33214442a5852f079a08a416f85af0a5a14ac00d8013003a03441bb853d01b22ee4220846918de25344a389510aee03147d4821881b34664288854b0a5e0f3411482df0b5e14b400d801d01a20e042528381095a25dc01284430dad006e1c0801b002e04ac072822f02e6048c06c810d095a12940f1422f878e0f8a091c123002604ac16580e484530f3407841f58a224664853854a838738745778ebc82bb05740d387210641066e01491e0802b005411441558a0e07d2057c345063d00867e1823302aa08d41178a110512191410582b7015e008423a8a1b21061e0438a830f227a284a057c23302aa0fdc05782b71f8608cc11a864514221b8c14d90c5004a0c3c0e140afa34e3f0c119815507ee0254057819b004908d6119815507ee469c11a8233056e38247e182331422442c86380250c860cdc38842359f8608cc0aa86450416461c38c91a4833704840cd42339f86408c508422fa2f63f0c322822f0b9a1d3464b422f9f8619142979003035507be0f783a50ee107a62ae836b09fa14840f486e50dce0f720cfc55d06d607f40cf829f0dcd08661c287450755083e1718286841b06541ef41ff9b3210ac72641f3805648720f7cf511e7a0e7c69340619d6a23b470a405380a601820f5c3c71d9107862df8e1283b7188c27582df0b5e058a0eac2bb23f101167e1815104be09fa00cc2890032167200fc01f0089074600f8524838f007c3c741a7803e069a0dbc01f0f2505fe1fd912881f3099c6d940c9922604ec8c7908302fe0cd43c081190e2a1eec07c40c1818203241868fc28193030418680c902ab0adc50f40c98182032409081c9099a1e04364815500de06da064c0c1122602a44d182b7093e2672060c0c1056e070a060c0c10192468409d89490392048426687810d92) (ReplayFast.packedGroup 6 0x36040948d851b0e039c6bb915f00164564007800d0a221d0c8fb8153090e16f48ba8d630932124419182d103ba051408d4153878e35fa094c0971b0d049e2218d78823b01fc016410fa20e0312042cfef04290206285812680ff03c403f80f1016200840b380b1010a00841e18080810b02c40108c5f22f609241ad407f816201fa020cfe7010a033c069804122190306060810304763ada081c7671a4103760aa807c818307fc718409982ce093a04ac37718bd022e22980fa80f73da42128f7080f3441c5974053825244da018c5430a8e019a003c2e3007a0134228808b1772112c25f89f509ba13e427080c100f60f341e380530ca639146c48f83023a06c4018834f02f60cec37386eb00f2134424c87431d36417458f8f8d07a21c9c0bb8327000e130a03dc03d0116112c4fa8bb900f6037401e804d05c6022c225845113ea03041e6807b078e025425f84f9177204640d880e70dce1bac07b875b0f2e15cc26c85590aba156c0b28f7f0c12182c0e381b705ae1d943b98ef50c0610bc081845517aa4474206407b88960f344fa83c71772014e6c38e431f2a3e0403d809900a634f206ec0971c8103060458bb90c3d025e2c9802c812b3e646c48f830f3e3912045c44f0e5a45ec016405d8a22152a02ac55f04b90136014822d007a0b042e68186807b00f47a5404180820a3a01ec03d0282058a01ec055051200f40b1852d011600b41168d1f049a02b41258e2f1ea2407c738910701fe013437386f30eb6084c17a809508aa0e4415090f9002e017412f8f4b0c5a11742d78f4905a23bac8ab84230852054c6e9409580aa058c125803d220e043a02ac0291c5e058c29e803d070605b401680ad203e0154116824b1a3e39c407f86e70de63d2c3168d5507561d243df83590c2617bc88c405582c605047a5403d805a190464b8d1f0c5a02b480f8f51007a0374045802d00520c4c71782f5047603fc37386f301ee01548558179060a374c77583db010610e40b8403d8116080c06e808b007a0254277403d845a3d3c7178507005a347c01581fd0dce1bcc62f8f33011635e404b82791d2200f41258e70812f08b47a78e2f0a0e00b468f802b03fa1b9c3798c5f01ba05b40458f1304fe179c12580ad00aa3d4417a8653018209cc3f28311012e1f6206ec02901ba38bc144822d1e6600b47a785071a3e03fc37386f316aa0e84738824b1e99037604581811ba6010468f8f4f1e6600b4717850701fe0e847a680ad1ea20a2411d86e70de62d5473880f702da0074216831305ea0c1410f82e31dd6179c06e41819a3e3d3c799802d1c5e141c07f83a11e9a02b47a8828904761b9c3798b551ce203dc64b862d062605e617a830521863baa0b8c38b1e9105b6043808b82c600b4010824b005a008411680a91ce2058c1268e2f02da0a2488382a701a602b480f8d1f009a00ac0458527209e3cca0b6c02d0042058c8448167815a0d6a0b1cf4f005a164c7a641619f2e3e2c2148df082bf00e47f440ad815a1894287854b0a5a013c64b40ad8c4a0b94002850f0a9614a416f80ad089a17a20acc05f0059045e16c8116806b00d46ca415588560d9a09bc3ef1769036e21a845d01b5034628880d080b304dc30e817080af139c111805700b104d614087fe825f04ec0e8403388ba00cc8ac40c181820b7a095c3fb07ee247a093c5072469036e1c6838f09d200ca004c1790011009601283f7143d00960128a1f0042424425090bc804b009450e864301b624d44ce8307143e057c833877f0daa061404a80f081b7287c012812b07fa132c3c186b51432036c010899d0baa049c0d182be825712ac3214129a47a090411e8ce482471f6c690411d9f323e0c72281551b11004e011821b00250246048860c81e703cc8ce40ff805606ba01cc03903e503e60e9835e81e701fc4d140ed88460822074c08301d9038e1fd80f2815b143c0b34067815a28fc25380ad147e12a403340ad81c602b403340e381c6288407482b106de289a074c0ad13ba073c5c940e3895628dc51680ad13ba3d4c4d040d987d6441a056ca2107ee00b431482b1015a289a035c0b50335019e52189dd00d6038c06c808700cd03664d08499147a057c06c84a5146d038e4a18629017f0fec016406b93ba290c51f833d20c627745218a3f00d6165424b406b93ba290c51f89a1067a07340358541208101ae52189dd067a074c0358a3f07ee424415880670b26289c17e912d145a118451e406b948601ac24c8a3c80d701ac4a1815f144213fc51382b101b2129440b406b867a01ac1fd80e3017e15143998a330d6e1ca424c8737147a289c7ee83af1f79038e2a18a3f01b618a40f240d98f920cf480882a88193142c2838f9880ab39c402a8f32818b25dc01640c18ace15ac08240a59886145c051868f05762492051c2bb127500460088041808200ec107405f80be4222008c0a300420044006800b02320c340948311004a029429e9183233a040471a40a580420104127820b00420c4418680a3230638d4008800d00160464094919d02da1602051c02101370bac1ad408f811e00e40188d78811f060c7174067a306019c051405f80fe008402f83112305017e03f87fd00420c34014919d1c6a0324345807f00be085c105910707e901fe03384a700ce12bc01280210152176c10e909501b6))) (q (q (ReplayFast.packedGroup 6 0x1a442e480db0cfa018c25584af009a0ec429d852d229a129c0878167011a33fc13f818881b717740ba40d98a121fea048c3bd012102de19e80b681af154c09640a5807e05f203dc00700f60292064c03d07121eac21283e481870fec1f780fe8167037401e407b80f60e6c3c640a59772001c5778396807344fc01c8db4811f01342a9408ba46e412a026c151004201ac010808b009a00a42d2404d81920134010808f014a18bc10a80b30d2204fc25e826304ea04e2059c1cf014a0134064808b004200a41879207040a081c0ea859904c606dc7d8910701ea03e40518a3108ae0452052c08b0166032402680210186035c0149207040a03040cf82510149035e061804d019202cc07d84530c56022c05980c9009a00841e7814f091e035c2c59071020a052c12f864a81af118c10240c3811606a4010408f8042030c045c0b3011e035c0148021240e0c3c064804d011602b48e440d78192013401082790542325a045c0e51b9a2ef4045408f80520084903830f016603240268335036a1a442ee870106160a3482d85c90c72039406d80ed011e41da059c0c9009a00840088029061e481c17582e3033e0a1c0b080fb22e204cc091818d0166050c1e5823b036a036425380d682c300a4026802105c6481c0648423095606d433840db9f6214b488383b2819300a406440d781f2055451887cb0229032601083db019203e40cf80db0c5a013462f913f024203ec23a80d681b703240109207014603e431682e3066e187a064c62d009a03d41878fb118bd013618781610a22378c0b085110a760584315828906ee00a406d8141015a448415381ad09a605bc2ff804d000e0fb406481fd0dce3dac8b08e7e82c3058406d8d2c82ab0aec0aa416181b600840358029033e058423c80fb031e41cc89f806f0242076a0b0c02100d600a40b0818f85c636e20b0d121033e05840b78e0a82c344fc07c8121088603ea06dc7031f6203d4883802906ee00840f3862701b6027c06b82a108ee11d412f819f057628c407d80a30196001c0b08f53079a063c00641e78e0645ea052c0a5024203e202ac0550079045615d80ca81f30aec0a6408f822a03ea044c089011e03e43e1887e81f30cd439a80f901dd00e6342802c806f0a6c2c44035806e00e401a41e59d6a14cc5d84005800a0832095c0050255043e002810e82b300140ac4059800a256a00ec01d00b104d6002813480270074009405f800a017a0f1c0051f51031600280c483bb001471a40a3800a028a0edc0050af9029600280a48273007409c41d9800a38aa0ebc0050ea1064e0028192808b0014022418b800a062a0bfc00502fd07560028c4283a300140ea41cf800a145a096c0050259073600281d6838f001435e41bd800a2022074c00501d106ee00287e4824b001409241b7803a147a0dac005057106ce002866a836300140ec41af800a1d8a0d5c0050eb9051e00281468347001412a41a1800a42220cfc00508d9062600285d4830f00742d64183800a460a0a8c00502a1060600291f082f700148fd4179800a257a0bbc00523d505c60028d5482df00144bb416d800a449a0b3c00503c505960028918804700740114163800a24d20aac005127d054e0028938829b00144924145800a244a098c005122d04a600e84f6824f0014494411d800a251a08dc00512b1045e0028964822300144b0410b800a25b207fc00512f503c6002897881df001449140eb800a261a06ac0051279033e0028980819700144a040c7800a244205ec005122902c600289628157001448f40a7800a246a04dc005124102660028944811f00144b54089800a2642043c005121d01fe002896880e300144964049800a247200ec01d000b448c024809b0009012611480f10052001404c90c70ed2029c055816706b6317c0f88117000a0d6c0b3805b0c4e01fc1b64005811e00a4189808900fe1da400280eb01ea0c241138c5f239e19a2002d0c7009200140478029062601fc0588305043e01c45b483bd019e021c0569239026212c2043c049011e0c4c058830500e2191c0028221218e0efc27b83bd16d200a403f837b096101c603f811d010e01c2058c0cb218e1da4024808f062603c416480b121950126047831301e201fc05880490d2e0d443b490c701de02f4063833301aa044437e40ef81e20f3404480eb01de317a075c08f0aa501260478313011201240d083090299023e07880b1004203c404780f101120c3c07a8fb108c9023e31683cd24410226078807f023a0fdc0588a1e80ff03c4044807f2461022605681670356050433740558d9610942158dec801b00a409380eb1b12360c07f8d871aee194c0068377011e357c10086eb0f2e3fac6bf850d0dda1ecc3fd8d810dde1b0c37380f7000a00b414380a9086616cc6b9808900aa356c6b1801102161844049801281ff03ac65a802d1b1200346af850d01fe1bbc171873f023503ae05680ea824f00341bb87570282360a08dcfe51ab500366c18d87001a013c04b8d84801b00340148d5e801b0034075c1291b0900366bc8d890a1607dc0f3804d177216ac6c3862d00ba147400683c7033e35fa006c0071ab63624094804d04a61b9c28586ed0f6603dc0068d7301fa323486f90c301d6454c0b7915a801b01340038d5b04a61b9c3ad8d79024e142c37687b30142) (ReplayFast.packedGroup 6 0xb408e82031b360172050c04f010b04f4088406d862200b2027c0730162013c08b84af024e00b4186811b0be6150c050404f80e6047403991bf009e049a02ec30d0235013e28c802d82a2003a00dc1c52371001e027800f000e00a405680f306220c340c1801b0d160772003c05d009e02b400380210aa61c0c042802d2492078c1e386dc80bb012c027c0ad009e0166188809a809f013c28887a500ba154c003853d079a066c0d48205061a006c128800f00da13b42bf8171037601640e880a7030101b603680a9066a14f405b81bd236101b61a185110f4a05c403682b5220e0a9c09d80b9015602dc1c380f0816f001c63740ab82ae03aa027c3410035001e316804f079a06a42088287068201742218485099e001a054c0e30029029e86c82c306b1013e0278411028218b4186801b066a003c052c18301e6366c0ee404b82fe0562003c49900950016002800f000e008403fc029061a4334038c02100df0c44005406d857601fa003c02905c6001c1434061a36a0bbc476402580da01bc00a4009801e129c00483cd004a078c06185970b2a0fbc1fd806102da110c0c589f50b8e0a04143825f066a042c31a86570f9a1eec8494061894e030c23c84a9002a062c6508070804b00241e38fbc801707740c1913101e50026004806103c500260308025054214e4130825f04c6479c827800b002e0a4426884990011009603084a518be013c03e84a70186062c2e3831100490186883824b20e60e94030404381f6010c0e78ca1033d024604880b503360242050c72320cd026e026800e810f072c0e4801480d705bc01e80b311da0e5a024c60900610096890816c802b009400a84a701de01ac05480490332021a012c0150142059404d80a900920ffc20083c1014d00560958015033e05dc07980ab013601ac0ea8087004a119c10180a501dd0056055809b00d6021c09585852122005407740a180d6021c25580ef067a129405580a1094a02ac25580ef00d607540a2808702ee067c2338203026204ac22b409b813603bc25380ab016e02f44cf80c6817b129c055806b010e05141a690670f121cd43be871b01520124064813106de171405e40c9866e42c41288112816f026c07784a70255026e03580a90092021c04d80b71371026e0358087067a02a40248633013607542e383b8815305140548499025502a606480a9094203bc035808702ee1612054c0a9094203ba054c0a90193126405540a9898a04ac03580870b0a067c03581b1010e080c23080a588ae04c2035c06b028902860959090802b0cd400a40918042035a031c03d00c3190475c80518b2e014201fcc5f009e1322009cf97085637c2007c02d001e48ac1e6803f0052004c65880af06620f1c67c403f801e48ac01f816b001e48ac1e6802d075235bc05780130662024201fd225001f00b4054802d001e05bc208862d00c60f1c0fa400f815e02b429e802d01920014208862d028216bc116800f19ee48640f0803503fa1b9c376875b0f6600fc019853307f6033c4768061039a18540508daa807f11cc301400f8b5e0344007844322bd003e007803f06fa036c1cf871d0149036e7088d6906620f1c75f40c9805a02a6910858d01a24884016858d06221c0a031c02d015e48ac9108cf703c20014283815f0dce1d6c031409d9a0a32fc7f28cf480c7013c3168141236e018c2418423074a115422e87e903ca070a041c029010502461e38eca810738641e68d6f015e0f1c3cf8eca80f73b8c329861e80a316440574023805209fa004c0090045010e15b80f8800f0b9c0028043000e0e74156844b079212fc05a84dd01060e447de87e702a1001e02882eb000e0ddc02182e7000a382c01d819523b6032447640518086001402883a3079a16544064051800a010c1e685951029010e1738005005a010c009ce1907523352002c029000a2ee402181e0800b00a4002820f05c6023c0ca84470052001413f80111772013c21f8083248a46dc26884a7002603a4827825f0532075c03d401383aa441c0e881770a7a046431682d702e241e40bc85b702020602002c013088e0012009c02905c62ee41e780a9004200440d0805102120a94049801280a32ee41e7801100a2491409a4051820e111c5dc83b7038a4114296810d15e60244829809d00a2134438f404381ba036c1e6804281bb0bac06d8d05079a037206dc0db01da341407f80dd81ba3af207fcd051772023477140ed88a2013c91540db81b60f1c02140db805a010c5dc80af0b2235bc06d8eca808702bc0218cf501da359c84086ef0d62036c75881f7005a40ac1d48e871d72083c30881e3248a441a076c02b015e140c1e5802d1d6215747f486e70dd61d0c3cb8fbf1d46064c09b8e86808700b4577842519ee48ac1d2804319f9036e198802c815f340c06d80dd1d763b745dc80ae81bb0e9401640db818a3aec06d8ee1015a00a408f8e1b1dba06940a040c5818a3b8406dc08d1a05031676e802d0c5a03442f08ec6815f3b84046c3a90059018e67a8cd519fe2be4577401d8a5a0b7c00e405782d20dc2012c34d002b0c442538015011a0c3c031804d018a12ac1d8847d00ae064200ac08d061e12bc2ee869109ba129c2e480af0052059c18d80151b7203d4012408d8c5a018e06d804d00c61444910406380520c3c2ee828d015e)) (q (ReplayFast.packedGroup 6 0x3600083968017034c027400999c6000600082b7001d0006000802c800700940164001845a0004004830d062223b42118003015e013428c800b015a17ac034801122e1002e00480010006353c1d18d3c8007000411688ed084600240058311074e0e947ca80ad0b5e02bc00183f91f3a004482e84a322e1000e2d78423000a01547cc8033238613c2000c00b0012000400285f48003002c006803d002e02b4072833500160024692824b1cee07dc00080af061a0c441cf8f3b014a09e474a82a100cd000600480af001634946be80df005608b40fc86ef0d621b9c07b80171dde0c3418881f7004e08440018001055e01dc40380751e8a021c00680ad04963d8c73b8057182a0c5417b9045034e0a1c901872121b20222004c22d00120bac0098015003200ec0ca800511da108c8b887da803307dc00482e3050e0014009830d0622013467f401380120bac009819500760054116800b03ee23b41d2842322e2001403040138026002c0fb800905c60a1c002824b002a08b4186831111da108c91082bb0346068402f8187094e071a009c00905c6002c18683110026082c6578005006d004e00a822d0056486c37587970dda1ecc37386f300120bac17183a70c3e001400f4009802608b40fb800b006a486c377873f00320024056831111da108c2078c5f00b6109c240845d1a6e0e8c6a1400980160c34188822d002e0394476842302061214253809d009a0d2c024800902910066005803d0016004c2ca8cf4802700541888023002602b41d280191be1004e0058311045a005c072801311da0e9421186df00aa02cc2d7803280470e9c00a4019845a23b41d28095084e3e3c0e08f8a802708b417283a711da0e940094015801600f42ca800e801b018c005c1f7000e093c00682e3001636e4057820b061a01ba005c3cd000e003417582e303ee093c105830d062232bc017800b000e01ec041400d800e003400a907301890056006802f000e41cc680400d879a07dc003824f04160c341888019018a00347d080710886008c8f1920300920024242400d8a020064062801700720f1c00680df002a01047848f8501fa0194359404183ee001c127820b061a0c44038844323c6480c024821d04363ef42cb83911edd0036028800c8073001c01c401983ee001c127820b061a0c4400c8caf005e003c07981831f9a077200cc041000e005c0fb800f078e011406f81df09ea006477b40458b2a0032020c593011900be0288096803f3a047d18507045a3efc32984d709b215642ad9119003e172a011c0071f29006611682e5000e0b8c0fb8cad032e1bbc3588081066a0ea43db80e10fbe3fc459b8003002a01dc03a808700320f1c7c340198dda1ecc37380f70b460b1c60a813b025e057409085a8802f005c1e6801902e600840074019802e0f3400b800703ee0b4c143824f060a082c038800e802f008c169801705b207dc16b8019018215240af86ed0f6608b40478c97005e0262011c019002e08b407a90190b31006600b822d028201cc00b81f7045a010400c8bbd240e008a00cc1f7002e08fc169861f00a60b640df865305ae15240af86ed0f6603641168085047608f46a14017805a006429e82d3057a0b5c18882d9061a011c00b807903ba03cc5468182802f011c16c81f70a9201cc00c824b061a0c4416b9207177a22bc0fd86ef0e7e01cc88382890b5e0b4400b904f0b4e0112023c0730032092c88382d905a6011c025852d21f2068c007404b8496441c0f1804b001e01f414c8f23094e194c0ec4047861a01cc0fb9207177a006412582d906220b5c2d782d1220e005c827804700120154476803c808f441c0fb806a8033006401640238042021200cc07305a607dc12782d9043a146c01182cd0252006413486d321d1008e03981f7049e082c16c82d70f8e0b4c5de802300e214cc02e4037801636c2011c1f705ae0b6403987c70a36093c10d821d05a6179c01181b9006e0b3c023822a80e70b4c0fb82d905ae15240af86ed0f6601cc0a880911d6e36c40458099815e07dc7548553005a182414b87dc812301cc0a8808480830c1402040858282283c80c804080f33adc02e407386220c3415e80730a7a01b4007407383ee1f82036c17702e22a340c04069999e470c6a940678516013a02ec8ed03ee02bc75e80e70cd90136079818303ba150c034404982ee06040b881d103763f240bd401b879e0a042b68079003615ec8db4045a3ba1ba43fa404382e23a5c0c0404181ea00b604d804500da00b42a980410086003a020c163069601040a3861e8087019c022806d013201740248553005a058c02681d303560534021835f0c3e484c74b872b068205540a9871b014611cc66e90d904a20a82036c13d00b9013602e804d02b604f4065404d809a011415d81b2809b01b4026809080db01140398335010a032c50f832909c61cac383806c810b04947ff4073824a017405d81ae80db008c128825f205e013a022c4af094e017402289db00e60532022c02900da01cc0b1834d095603545d08f53008a028a036c4a701961ae4255872f0e6628d436486db1c5206742538a1f069a00a41b1818480bb067c007404f809e00540bb80be809f013c02e84a7027a045a02ec06d0141013e036804f010a04f402e80cd194212a4093405d895a049c19e806d0162) (ReplayFast.packedGroup 3 0x6003c000802080070004014800f0032000c12581a3002a002c003904f0019000e000807f001d00060148005000201642a98002800b016400080308007000c0044001840600440038001000a004a000c20300b200440038017233600740004017802e00440038012802f016400885af000e14f400d824b061a003c006801f01ca0af40128017002a1a94168401f80b20cd405a827903aa008c00f401b8022001c1258281079e024c00d40118022003a012c28900d9008e14480428003000401f401f8542013a00cc2890341005e233804e802b441c0274013800246d2008c001013d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24775 : (runProg 6 (evenMask 217) (s24775,get4 s24775 0) p24775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h36 h44 h56 h68 h76 h88 h90 h92 h100 h102 h104 h110 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u32 Z1606 32)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s24775 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4018,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z5176,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2084,(R Z6422 u104 104),Z2084,Z2084⟩,⟨(R u127 Z3056 127),(R Z7174 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4286 u22 22),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5453,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z6646 u104 104) u118 118),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3255 127),(R Z7389 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4704,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z6007 u68 68),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u49 Z2545 49),(R (R Z6803 u68 68) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3522,(R (R Z7616 u104 104) u118 118),Z3522,Z3522⟩⟩,⟨⟨Z688,Z4887,Z688,Z688⟩,⟨(R Z1762 u100 100),(R Z6178 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2826 63),(R Z7016 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3760,(R (R Z7801 u104 104) u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4058 u22 22) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R Z5206 u22 22),Z961,Z961⟩,⟨Z2135,Z6511,Z2135,Z2135⟩,⟨(R u92 Z3110 92),Z7226,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4362,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),Z5704,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z6702 u118 118),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨Z3325,(R (R Z7496 u44 44) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z472,(R Z4749 u76 76),Z472,Z472⟩,⟨(R Z1471 u31 31),(R Z6046 u88 88),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2598 49),(R (R Z6843 u44 44) u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3595,(R (R Z7716 u104 104) u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z734 15),(R Z4935 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1828 36),Z6224,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2920 49),Z7069,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3826,(R (R Z7846 u44 44) u118 118),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4130,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,Z5309,Z989,Z989⟩,⟨Z2171,(R Z6552 u44 44),Z2171,Z2171⟩,⟨(R u127 Z3162 127),(R Z7275 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4486,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1248,Z5852,Z1248,Z1248⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6735 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3417,(R (R Z7532 u88 88) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z550 79),Z4780,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1531 90),(R Z6095 u118 118),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u36 Z2661 36),(R (R Z6869 u44 44) u68 68),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3641,Z7742,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z754 79),(R Z5037 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1905 102),Z6306,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2965,(R Z7100 u104 104),Z2965,Z2965⟩,Z3863⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4190 u22 22),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1052,(R Z5393 u22 22),Z1052,Z1052⟩,⟨Z2223,(R Z6596 u118 118),Z2223,Z2223⟩,⟨(R u110 Z3215 110),(R Z7317 u88 88),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z366,Z4646,Z366,Z366⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z5955 u68 68),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u113 Z2527 113),(R (R Z6759 u44 44) u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3463,(R (R Z7564 u88 88) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z632 15),Z4809,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6139,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u49 Z2712 49),(R Z6918 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3706,Z7767,Z3706,Z3706⟩⟩,⟨⟨(R u79 Z793 79),(R Z5073 u22 22),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2022,(R Z6363 u88 88),Z2022,Z2022⟩,⟨(R u90 Z3007 90),Z7139,(R u90 Z3007 90),(R u90 Z3007 90)⟩,(R Z3911 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4028,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z913,Z5183,Z913,Z913⟩,⟨Z2107,(R Z6431 u44 44),Z2107,Z2107⟩,⟨Z3071,Z7185,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z226 65),(R Z4294 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,Z5492,Z1129,Z1129⟩,⟨(R Z2316 u46 46),(R Z6655 u44 44),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3259 127),(R (R Z7404 u88 88) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4718,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1376 92),(R Z6018 u68 68),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u49 Z2549 49),(R (R Z6811 u68 68) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3553,(R (R Z7625 u44 44) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R Z695 u46 46),Z4894,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1808,Z6195,Z1808,Z1808⟩,⟨(R u127 Z2850 127),(R Z7021 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3764,(R (R Z7818 u44 44) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4092 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z967,Z5251,Z967,Z967⟩,⟨Z2146,Z6535,Z2146,Z2146⟩,⟨Z3114,Z7245,Z3114,Z3114⟩⟩,⟨⟨Z284,Z4438,Z284,Z284⟩,⟨Z1181,Z5824,Z1181,Z1181⟩,⟨(R u110 (R u102 Z2389 102) 110),Z6708,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨Z3352,(R (R Z7517 u44 44) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u90 Z491 90),Z4753,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1491,Z6063,Z1491,Z1491⟩,⟨(R u113 Z2621 113),(R (R Z6849 u68 68) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3613,(R (R Z7725 u44 44) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4944 u22 22) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1837 36),Z6234,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2930 49),(R Z7084 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3830⟩⟩,⟨⟨⟨Z88,Z4144,Z88,Z88⟩,⟨Z1000,(R Z5320 u22 22),Z1000,Z1000⟩,⟨Z2176,(R Z6562 u118 118),Z2176,Z2176⟩,⟨(R u127 Z3166 127),(R Z7284 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4498,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1262 90),Z5858,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6741 u68 68) u104 104),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3434,(R (R Z7539 u88 88) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z557 79),(R Z4786 u22 22),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1535,Z6103,Z1535,Z1535⟩,⟨Z2688,(R (R Z6875 u44 44) u68 68),Z2688,Z2688⟩,⟨Z3656,(R Z7748 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u15 Z759 15),(R Z5043 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1957 102),(R Z6322 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2979,Z7106,Z2979,Z2979⟩,Z3874⟩⟩,⟨⟨⟨Z158,Z4206,Z158,Z158⟩,⟨Z1064,(R Z5399 u22 22),Z1064,Z1064⟩,⟨Z2236,Z6619,Z2236,Z2236⟩,⟨(R u63 Z3238 63),Z7324,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z377,Z4654,Z377,Z377⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z5962 u68 68),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u113 Z2531 113),(R (R Z6765 u68 68) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3489,Z7585,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z645 79),Z4836,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6146,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6950 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3716,(R Z7776 u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5082 u22 22),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2028 u104 104),(R (R Z6374 u88 88) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3012,(R Z7145 u104 104),Z3012,Z3012⟩,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4036,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,(R Z5193 u22 22),Z937,Z937⟩,⟨Z2112,(R Z6442 u118 118),Z2112,Z2112⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7206 u88 88),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4308 u22 22),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1142,Z5502,Z1142,Z1142⟩,⟨(R u110 Z2327 110),Z6670,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3291 127),(R Z7446 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4734 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z6026 u68 68),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2570 113),(R Z6817 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3561,Z7688,Z3561,Z3561⟩⟩,⟨⟨(R u110 Z710 110),Z4903,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1814 u100 100),Z6202,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u56 Z2871 56),Z7035,(R u56 Z2871 56),(R u56 Z2871 56)⟩,⟨Z3773,(R (R (R Z7825 u44 44) u104 104) u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4114 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,Z5288,Z973,Z973⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6542 u104 104),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3124,(R Z7252 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R u102 Z289 102),Z4450,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z5833,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R u110 Z2397 110),(R (R Z6717 u68 68) u88 88),(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨Z3378,(R Z7523 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u90 Z505 90),Z4764,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1497,(R Z6075 u104 104),Z1497,Z1497⟩,⟨(R u113 Z2632 113),(R (R Z6854 u68 68) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,Z7733,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4950 u22 22) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1892 u38 38),Z6254,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2946 113),(R Z7089 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4166,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1023,(R Z5344 u22 22),Z1023,Z1023⟩,⟨Z2182,Z6567,Z2182,Z2182⟩,⟨Z3186,Z7291,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z341 79),Z4622,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,Z5879,Z1287,Z1287⟩,⟨(R u110 Z2493 110),(R Z6747 u68 68),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3446,(R (R Z7549 u88 88) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z587 u44 44),(R Z4793 u22 22),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1550 u96 96),Z6118,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R Z2697 u100 100),(R Z6882 u68 68),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3668,(R Z7753 u104 104),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z763 15),(R Z5052 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,(R Z6331 u44 44),Z1977,Z1977⟩,⟨(R Z2990 u26 26),Z7129,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3880⟩⟩,⟨⟨⟨Z162,Z4247,Z162,Z162⟩,⟨Z1074,(R Z5406 u22 22),Z1074,Z1074⟩,⟨Z2241,Z6627,Z2241,Z2241⟩,⟨(R (R u63 (R Z3247 u31 31) 63) u64 64),(R Z7355 u104 104),(R (R u63 (R Z3247 u31 31) 63) u64 64),(R (R u63 (R Z3247 u31 31) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4672,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u90 Z1334 90),(R (R Z5974 u68 68) u88 88),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2536 113),(R (R Z6793 u68 68) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3496,Z7596,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z657 79),Z4848,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6158,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u56 Z2764 56),(R (R Z6957 u88 88) u118 118),(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3733,(R Z7781 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5087 u22 22),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u56 Z2038 56),(R (R Z6382 u44 44) u88 88),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u63 Z3024 63),(R Z7155 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z948,(R Z5201 u22 22),Z948,Z948⟩,⟨Z2130,Z6496,Z2130,Z2130⟩,⟨Z3105,(R Z7212 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z258,Z4344,Z258,Z258⟩,⟨(R Z1154 u31 31),Z5683,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u110 (R u102 Z2376 102) 110),(R (R Z6682 u44 44) u118 118),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨Z3317,(R Z7471 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z459,(R Z4744 u76 76),Z459,Z459⟩,⟨Z1454,Z6031,Z1454,Z1454⟩,⟨(R u113 Z2577 113),(R (R Z6834 u44 44) u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3579,(R Z7698 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z727 15),(R Z4917 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1821 36),(R Z6214 u44 44),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z7048 u44 44),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩,⟨Z3814,(R (R Z7832 u104 104) u118 118),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4122,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z980,Z5297,Z980,Z980⟩,⟨Z2166,Z6547,Z2166,Z2166⟩,⟨(R u127 Z3151 127),(R Z7258 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z300,Z4466,Z300,Z300⟩,⟨(R u56 Z1201 56),Z5843,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6728 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3399,(R Z7528 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z517 15),Z4771,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u32 Z1504 32),(R Z6083 u44 44),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2636 113),(R (R (R Z6864 u44 44) u68 68) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,Z7738,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z750 79),(R Z5001 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1897,Z6282,Z1897,Z1897⟩,⟨(R u113 Z2955 113),(R Z7094 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4176,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1045 u22 22),(R Z5351 u22 22),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2212 u44 44),(R Z6584 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3200 u46 46) u64 64),Z7299,(R (R Z3200 u46 46) u64 64),(R (R Z3200 u46 46) u64 64)⟩⟩,⟨⟨Z349,Z4630,Z349,Z349⟩,⟨(R u92 (R u90 Z1318 90) 92),Z5915,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u49 Z2518 49),(R Z6754 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3455,(R Z7556 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4800,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u32 Z1620 32),Z6132,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u49 Z2701 49),Z6891,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3686,(R Z7760 u44 44),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z767 15),Z5066,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2002,(R Z6350 u88 88),Z2002,Z2002⟩,⟨(R u90 Z2998 90),Z7134,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4264 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1110,(R Z5417 u22 22),Z1110,Z1110⟩,⟨Z2280,(R (R Z6635 u44 44) u104 104),Z2280,Z2280⟩,⟨(R u127 Z3251 127),Z7371,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z406,Z4690,Z406,Z406⟩,⟨Z1356,(R Z5999 u68 68),Z1356,Z1356⟩,⟨Z2541,(R (R Z6798 u68 68) u88 88),Z2541,Z2541⟩,⟨Z3506,Z7611,Z3506,Z3506⟩⟩,⟨⟨Z669,Z4881,Z669,Z669⟩,⟨(R Z1737 u38 38),Z6166,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 (R u56 Z2815 56) 63),(R Z6994 u104 104),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z3741,(R Z7790 u44 44),Z3741,Z3741⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5134,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u36 Z2048 36),(R (R Z6394 u88 88) u118 118),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z3045 127),(R (R Z7165 u44 44) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z3988 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4022,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z901 90),Z5177,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2089,(R Z6423 u104 104),Z2089,Z2089⟩,⟨(R u127 Z3061 127),Z7177,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4288 u22 22),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5481,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z6647 u104 104) u118 118),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3256 127),(R Z7398 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4706,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z6008 u68 68),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u49 Z2546 49),(R (R (R Z6804 u68 68) u88 88) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3524,(R Z7617 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z692,Z4889,Z692,Z692⟩,⟨Z1765,Z6182,Z1765,Z1765⟩,⟨(R u127 Z2846 127),(R (R Z7017 u44 44) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3761,(R Z7802 u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4060 u22 22) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z964,(R Z5207 u22 22),Z964,Z964⟩,⟨Z2136,Z6522,Z2136,Z2136⟩,⟨Z3111,Z7238,Z3111,Z3111⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4366,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1177 u88 88),Z5818,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z6703 u118 118),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨Z3326,(R Z7512 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z480 u26 26),(R Z4750 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1478,Z6050,Z1478,Z1478⟩,⟨(R u49 Z2608 49),(R Z6845 u68 68),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3596,(R Z7717 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4937 u22 22) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1830 36),(R Z6226 u118 118),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2921 49),Z7072,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3827,(R Z7847 u44 44),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4138,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z995 u28 28),Z5312,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u110 Z2173 110),Z6558,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u127 Z3163 127),(R (R Z7276 u104 104) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4488,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1256 u26 26),Z5853,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6738 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3418,(R (R Z7534 u44 44) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z551 79),Z4782,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1532 90),Z6098,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u56 (R u36 Z2664 36) 56),(R Z6871 u68 68),(R u56 (R u36 Z2664 36) 56),(R u56 (R u36 Z2664 36) 56)⟩,⟨Z3642,Z7745,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z755 79),(R Z5038 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,Z6310,Z1911,Z1911⟩,⟨Z2966,Z7101,Z2966,Z2966⟩,Z3864⟩⟩,⟨⟨⟨Z146,(R Z4192 u22 22),Z146,Z146⟩,⟨Z1053,(R Z5395 u22 22),Z1053,Z1053⟩,⟨Z2224,(R Z6603 u104 104),Z2224,Z2224⟩,⟨(R u110 Z3219 110),(R (R Z7318 u88 88) u118 118),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨Z369,Z4648,Z369,Z369⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5956 u68 68),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u113 Z2528 113),(R Z6761 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3465,(R Z7565 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z633 15),Z4811,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R Z6142 u104 104),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64)⟩,⟨(R u49 Z2719 49),(R Z6939 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3708,(R Z7768 u118 118),Z3708,Z3708⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5075 u22 22),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z2024 u104 104),(R Z6364 u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u90 Z3009 90),(R Z7140 u44 44),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z5185,Z917,Z917⟩,⟨Z2108,Z6438,Z2108,Z2108⟩,⟨Z3073,(R Z7186 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z227 65),(R Z4298 u22 22),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1130,Z5493,Z1130,Z1130⟩,⟨(R Z2318 u46 46),Z6663,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3260 127),(R (R Z7406 u44 44) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4720,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,(R Z6019 u68 68),Z1393,Z1393⟩,⟨(R u49 Z2550 49),(R Z6812 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3557,(R Z7626 u44 44),Z3557,Z3557⟩⟩,⟨⟨(R Z697 u46 46),Z4896,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1809,Z6196,Z1809,Z1809⟩,⟨(R u127 Z2852 127),(R Z7028 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3765,(R Z7820 u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4096 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,Z5254,Z969,Z969⟩,⟨Z2156,Z6538,Z2156,Z2156⟩,⟨(R u92 Z3115 92),(R Z7246 u118 118),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u102 Z286 102),Z4440,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u32 Z1187 32),Z5828,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u110 (R u102 Z2391 102) 110),(R Z6711 u118 118),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨Z3372,(R Z7519 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u90 Z495 90),Z4756,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1494,Z6064,Z1494,Z1494⟩,⟨(R u113 Z2622 113),(R Z6850 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3614,(R Z7726 u44 44),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4945 u22 22) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z6238 u88 88),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u49 Z2932 49),(R Z7085 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4160,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1005 92),(R Z5323 u22 22),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2177,(R Z6563 u118 118),Z2177,Z2177⟩,⟨Z3175,(R (R Z7285 u44 44) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z334 79),Z4500,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1267 90),Z5859,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6743 u44 44) u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3436,(R Z7543 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R Z562 u76 76),(R Z4787 u22 22),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u90 Z1543 90),Z6106,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R (R Z6876 u44 44) u68 68) u118 118),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3661,(R (R Z7749 u44 44) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z760 15),(R Z5047 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z6323 u104 104),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R Z2987 u26 26),(R Z7121 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3875⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4230,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1070,(R Z5401 u22 22),Z1070,Z1070⟩,⟨Z2237,(R Z6622 u118 118),Z2237,Z2237⟩,⟨(R u63 Z3239 63),Z7331,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z378,Z4656,Z378,Z378⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z5963 u68 68),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u113 Z2532 113),(R (R Z6772 u68 68) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3491,(R Z7590 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z647 79),Z4837,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6147,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z6952 u88 88) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3718,(R (R Z7777 u44 44) u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5083 u22 22),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,(R (R Z6375 u88 88) u104 104),Z2029,Z2029⟩,⟨Z3018,Z7146,Z3018,Z3018⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4042,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,(R Z5195 u22 22),Z938,Z938⟩,⟨Z2113,Z6446,Z2113,Z2113⟩,⟨(R (R (R Z3096 u28 28) u44 44) u64 64),(R (R Z7208 u88 88) u104 104),(R (R (R Z3096 u28 28) u44 44) u64 64),(R (R (R Z3096 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4310 u22 22),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,Z5631,Z1148,Z1148⟩,⟨(R u110 Z2328 110),(R Z6678 u44 44),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3293 127),Z7450,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4735 u22 22) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u92 (R Z1445 u76 76) 92) u96 96),(R Z6027 u68 68),(R (R u92 (R Z1445 u76 76) 92) u96 96),(R (R u92 (R Z1445 u76 76) 92) u96 96)⟩,⟨(R u113 Z2571 113),(R Z6829 u68 68),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3572,(R Z7690 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z714,(R (R Z4905 u22 22) u76 76),Z714,Z714⟩,⟨(R Z1815 u100 100),(R Z6206 u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u56 Z2872 56),(R Z7039 u88 88),(R u56 Z2872 56),(R u56 Z2872 56)⟩,⟨Z3774,(R (R Z7826 u44 44) u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4116 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z974,Z5290,Z974,Z974⟩,⟨(R u110 Z2163 110),(R Z6543 u104 104),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u63 Z3127 63),Z7254,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u102 Z292 102),Z4452,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u56 Z1192 56),Z5834,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2401,(R Z6720 u68 68),Z2401,Z2401⟩,⟨Z3380,(R (R Z7524 u88 88) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z507 u76 76),Z4767,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1499,(R Z6076 u104 104),Z1499,Z1499⟩,⟨(R u113 Z2633 113),(R Z6855 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,(R Z7734 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4951 u22 22) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1893 u38 38),Z6255,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2947 113),(R (R Z7090 u44 44) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4168,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1037,(R Z5345 u22 22),Z1037,Z1037⟩,⟨Z2186,Z6568,Z2186,Z2186⟩,⟨Z3195,(R Z7292 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z343 79),Z4624,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5883,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R Z2505 u104 104),(R Z6748 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3451,(R (R (R Z7550 u88 88) u104 104) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4795 u22 22),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6126,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z6883 u68 68) u118 118),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3670,(R Z7754 u44 44),Z3670,Z3670⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5056 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1978,Z6338,Z1978,Z1978⟩,⟨(R Z2991 u26 26),(R Z7130 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3881⟩⟩,⟨⟨⟨Z194,Z4250,Z194,Z194⟩,⟨Z1075,(R Z5408 u22 22),Z1075,Z1075⟩,⟨Z2269,(R Z6630 u104 104),Z2269,Z2269⟩,⟨(R u127 Z3248 127),(R Z7357 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4676,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1339 90),(R Z5991 u68 68),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u113 Z2537 113),(R (R Z6795 u68 68) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3498,Z7604,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z658 79),Z4876,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6159,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6964 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3735,(R Z7782 u44 44),Z3735,Z3735⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5095,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2039,(R (R Z6383 u44 44) u88 88),Z2039,Z2039⟩,⟨(R u63 Z3025 63),(R (R Z7156 u104 104) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4050 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z949,(R Z5202 u22 22),Z949,Z949⟩,⟨Z2131,Z6502,Z2131,Z2131⟩,⟨(R u92 Z3106 92),(R (R Z7213 u88 88) u118 118),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R Z268 u22 22),Z4346,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1167,Z5689,Z1167,Z1167⟩,⟨(R u110 Z2378 110),(R (R Z6683 u44 44) u118 118),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3318,(R Z7473 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z460,(R Z4745 u76 76),Z460,Z460⟩,⟨Z1464,Z6034,Z1464,Z1464⟩,⟨(R Z2593 u118 118),(R Z6836 u68 68),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3589,Z7702,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z730 15),(R Z4919 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1822 36),(R Z6215 u44 44),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R u56 Z2881 56) u64 64),(R Z7051 u118 118),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩,⟨Z3816,(R Z7834 u44 44),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4125 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,Z5303,Z982,Z982⟩,⟨(R u110 Z2167 110),Z6548,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u127 Z3152 127),(R Z7260 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4468,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z5845,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6730 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,(R (R Z7529 u88 88) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z518 15),Z4772,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1510,Z6090,Z1510,Z1510⟩,⟨Z2645,(R (R Z6866 u68 68) u104 104),Z2645,Z2645⟩,⟨Z3635,(R Z7739 u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z751 79),(R Z5031 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1899 102),(R Z6286 u118 118),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2956 113),Z7097,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4184,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1046 u22 22),(R Z5361 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2214 u44 44),Z6590,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3201 u46 46) u64 64),(R Z7307 u88 88),(R (R Z3201 u46 46) u64 64),(R (R Z3201 u46 46) u64 64)⟩⟩,⟨⟨Z353,Z4632,Z353,Z353⟩,⟨(R u90 Z1320 90),Z5931,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u49 Z2524 49),(R Z6755 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R (R Z7558 u44 44) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z618,Z4801,Z618,Z618⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),Z6134,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,⟨(R u49 Z2705 49),(R Z6894 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3697,(R (R Z7761 u44 44) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5069,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2015,(R Z6358 u88 88),Z2015,Z2015⟩,⟨(R u90 Z3001 90),(R Z7135 u118 118),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4266 u22 22),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1119,Z5436,Z1119,Z1119⟩,⟨(R Z2289 u100 100),(R (R Z6636 u44 44) u104 104),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u127 Z3252 127),(R Z7375 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4692,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1357,(R Z6000 u68 68),Z1357,Z1357⟩,⟨(R u49 Z2542 49),(R (R (R Z6799 u68 68) u88 88) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3510,(R Z7612 u104 104),Z3510,Z3510⟩⟩,⟨⟨Z671,Z4882,Z671,Z671⟩,⟨(R u102 Z1755 102),Z6167,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u63 Z2821 63),Z6998,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3756,(R Z7794 u118 118),Z3756,Z3756⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5167,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u56 (R u36 Z2049 36) 56),(R (R Z6395 u88 88) u118 118),(R u56 (R u36 Z2049 36) 56),(R u56 (R u36 Z2049 36) 56)⟩,⟨(R u127 Z3049 127),(R Z7166 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4024,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z905 90),Z5178,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2104,Z6426,Z2104,Z2104⟩,⟨(R u127 Z3063 127),Z7180,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4290 u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1127 u118 118),Z5484,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6651 u104 104),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u127 Z3257 127),(R Z7400 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4708,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1369 92),(R (R Z6011 u44 44) u68 68),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u49 Z2547 49),(R (R Z6805 u68 68) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3525,Z7620,Z3525,Z3525⟩⟩,⟨⟨(R Z693 u46 46),Z4890,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u36 Z1770 36),Z6190,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2847 127),(R Z7019 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3762,(R (R Z7810 u44 44) u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z35,(R Z4062 u76 76),Z35,Z35⟩,⟨Z965,Z5215,Z965,Z965⟩,⟨Z2144,(R Z6526 u118 118),Z2144,Z2144⟩,⟨(R u92 Z3112 92),(R Z7241 u104 104),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z275,Z4368,Z275,Z275⟩,⟨(R Z1179 u88 88),Z5819,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u110 (R u102 Z2385 102) 110),Z6706,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨Z3327,(R Z7513 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R Z483 u26 26),Z4751,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1482,Z6058,Z1482,Z1482⟩,⟨(R u49 Z2609 49),(R (R Z6846 u68 68) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3601,(R Z7718 u44 44),Z3601,Z3601⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4939 u22 22) u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1831 36),(R Z6227 u118 118),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2926 49),Z7074,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3828,(R (R Z7848 u44 44) u118 118),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4140,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z996 u28 28),(R Z5314 u22 22),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u110 Z2174 110),Z6559,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u127 Z3164 127),(R Z7277 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4490,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),Z5855,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2454,(R Z6739 u68 68),Z2454,Z2454⟩,⟨Z3420,(R Z7536 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z555 79),Z4783,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1533 90),Z6099,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u56 Z2665 56),(R (R Z6872 u68 68) u118 118),(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3652,(R Z7746 u118 118),Z3652,Z3652⟩⟩,⟨⟨(R u79 Z757 79),(R Z5041 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1923,Z6312,Z1923,Z1923⟩,⟨Z2971,(R Z7102 u44 44),Z2971,Z2971⟩,Z3866⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4194,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1058,(R Z5396 u22 22),Z1058,Z1058⟩,⟨Z2229,(R Z6604 u104 104),Z2229,Z2229⟩,⟨(R u110 Z3222 110),(R Z7319 u88 88),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨Z372,Z4650,Z372,Z372⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5959 u68 68),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u113 Z2529 113),(R (R Z6762 u68 68) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3467,(R (R Z7566 u88 88) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z634 15),Z4812,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1659,(R Z6143 u104 104),Z1659,Z1659⟩,⟨(R u113 Z2738 113),(R Z6948 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3710,Z7770,Z3710,Z3710⟩⟩,⟨⟨Z811,(R Z5080 u22 22),Z811,Z811⟩,⟨(R Z2025 u104 104),(R Z6366 u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u90 Z3010 90),(R Z7143 u118 118),(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4032,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,Z5186,Z922,Z922⟩,⟨Z2109,Z6439,Z2109,Z2109⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7204 u88 88),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4300 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1135,Z5494,Z1135,Z1135⟩,⟨(R Z2319 u46 46),Z6664,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3261 127),Z7412,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4732,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R (R Z6023 u68 68) u118 118),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u49 Z2551 49),(R Z6815 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3559,(R Z7630 u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u110 Z704 110),Z4897,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1812 u100 100),Z6198,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2855 u120 120),(R (R Z7029 u44 44) u118 118),(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3769,(R Z7822 u104 104),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4106 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z970,Z5256,Z970,Z970⟩,⟨(R (R Z2157 u44 44) u46 46),Z6539,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u92 Z3117 92),Z7248,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z287,Z4442,Z287,Z287⟩,⟨Z1188,Z5830,Z1188,Z1188⟩,⟨(R u110 (R u102 Z2392 102) 110),(R Z6713 u68 68),(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨Z3375,(R (R Z7520 u88 88) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u90 Z502 90),Z4760,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1495,Z6068,Z1495,Z1495⟩,⟨(R u113 Z2623 113),(R (R Z6851 u44 44) u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3615,(R Z7730 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4946 u22 22) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u36 Z1842 36) u44 44),Z6242,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨(R u113 Z2940 113),(R Z7087 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4162,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1011 92),(R Z5325 u22 22),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨(R u110 Z2179 110),(R Z6564 u118 118),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z3177,(R Z7286 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z335 79),Z4510,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1268 90),Z5864,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6745 u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3437,(R (R Z7546 u88 88) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z567,(R Z4791 u22 22),Z567,Z567⟩,⟨(R u90 Z1544 90),Z6110,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R Z2695 u120 120),(R (R Z6877 u44 44) u68 68),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3665,(R Z7751 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5049 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z6326,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R Z2988 u26 26),(R Z7123 u44 44),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3876⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4234,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1071,(R Z5403 u22 22),Z1071,Z1071⟩,⟨Z2238,(R Z6623 u118 118),Z2238,Z2238⟩,⟨(R u63 Z3241 63),(R Z7346 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4658,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1331 90),(R Z5964 u68 68),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u113 Z2533 113),(R Z6776 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3493,Z7594,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z648 79),Z4841,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6150 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z6954 u44 44) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3719,(R Z7779 u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5084 u22 22),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z2035 36),(R (R Z6376 u88 88) u104 104),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z3019 63),(R Z7152 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4044,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z940,(R Z5196 u22 22),Z940,Z940⟩,⟨Z2121,Z6494,Z2121,Z2121⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7209 u88 88),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z247,Z4318,Z247,Z247⟩,⟨(R Z1150 u31 31),Z5634,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u110 Z2329 110),(R Z6679 u44 44),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3296 127),(R Z7451 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4736 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,(R Z6028 u68 68),Z1447,Z1447⟩,⟨(R u113 Z2575 113),(R Z6830 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3575,(R Z7692 u44 44),Z3575,Z3575⟩⟩,⟨⟨(R u110 Z715 110),(R Z4914 u76 76),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1817,(R Z6207 u104 104),Z1817,Z1817⟩,⟨(R u56 Z2875 56),Z7043,(R u56 Z2875 56),(R u56 Z2875 56)⟩,⟨Z3810,(R (R Z7830 u104 104) u118 118),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4118 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z976,Z5294,Z976,Z976⟩,⟨Z2164,(R Z6544 u104 104),Z2164,Z2164⟩,⟨(R u63 Z3128 63),(R Z7255 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u102 Z293 102),Z4454,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u32 Z1199 32),Z5838,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6724 u68 68) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3395,(R Z7525 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z512,(R Z4768 u22 22),Z512,Z512⟩,⟨Z1500,Z6079,Z1500,Z1500⟩,⟨(R u113 Z2634 113),(R Z6862 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,Z7735,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z748 79),(R Z4959 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1894 u38 38),Z6262,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2952 113),(R Z7092 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4170,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1038,(R Z5348 u22 22),Z1038,Z1038⟩,⟨Z2189,(R Z6575 u104 104),Z2189,Z2189⟩,⟨(R (R Z3198 u46 46) u64 64),(R Z7293 u88 88),(R (R Z3198 u46 46) u64 64),(R (R Z3198 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z344 79),Z4626,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5887,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u49 Z2511 49),(R (R Z6750 u68 68) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3452,(R (R Z7551 u88 88) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4797 u22 22),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6130,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6884,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3680,Z7756,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z765 15),(R Z5057 u22 22),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1989,(R Z6342 u118 118),Z1989,Z1989⟩,⟨Z2994,Z7131,Z2994,Z2994⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4254 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1107,(R Z5413 u22 22),Z1107,Z1107⟩,⟨Z2271,(R Z6631 u104 104),Z2271,Z2271⟩,⟨(R u127 Z3249 127),Z7359,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z4678,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1341,(R Z5992 u68 68),Z1341,Z1341⟩,⟨(R u113 Z2538 113),(R (R Z6796 u68 68) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3500,(R Z7605 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z659 79),Z4878,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6160,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2806,Z6970,Z2806,Z2806⟩,⟨Z3737,Z7786,Z3737,Z3737⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5101,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u56 Z2040 56),(R (R Z6384 u44 44) u88 88),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u63 Z3036 63),(R Z7157 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4052 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z950,(R Z5203 u22 22),Z950,Z950⟩,⟨Z2133,(R Z6507 u104 104),Z2133,Z2133⟩,⟨Z3108,(R Z7214 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4350,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1168,Z5692,Z1168,Z1168⟩,⟨(R u110 (R u102 Z2379 102) 110),(R (R Z6684 u44 44) u118 118),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨Z3323,(R Z7490 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z466,(R Z4746 u76 76),Z466,Z466⟩,⟨Z1465,Z6038,Z1465,Z1465⟩,⟨Z2594,(R Z6839 u68 68),Z2594,Z2594⟩,⟨Z3591,(R (R Z7713 u44 44) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4921 u22 22) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1824 36),Z6222,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R u56 Z2884 56) u64 64),(R Z7054 u88 88),(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩,⟨Z3817,(R (R Z7835 u44 44) u118 118),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4126 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z983,Z5305,Z983,Z983⟩,⟨(R u110 Z2168 110),(R Z6550 u44 44),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u127 Z3153 127),Z7262,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4482,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,Z5848,Z1235,Z1235⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6731 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3413,(R Z7530 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z519 15),Z4777,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1516 32),Z6091,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2647,(R (R (R Z6867 u68 68) u104 104) u118 118),Z2647,Z2647⟩,⟨Z3637,Z7740,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z752 79),(R Z5032 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1900 102),Z6290,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2958 113),Z7098,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4186,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1048 u22 22),(R Z5390 u22 22),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2217,Z6591,Z2217,Z2217⟩,⟨(R u110 Z3209 110),(R Z7309 u88 88),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z354,Z4634,Z354,Z354⟩,⟨(R u90 Z1322 90),(R Z5935 u44 44),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u113 Z2525 113),(R Z6756 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3458,(R (R (R Z7559 u44 44) u88 88) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z621 15),Z4806,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z6135,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩,⟨(R u49 Z2706 49),(R Z6903 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3701,(R Z7762 u44 44),Z3701,Z3701⟩⟩,⟨⟨(R u79 Z786 79),Z5071,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2016,(R Z6359 u88 88),Z2016,Z2016⟩,⟨(R u90 Z3004 90),Z7136,(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3895⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4282 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1123 u88 88),Z5447,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6642 u104 104),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3253 127),Z7376,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4694,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1361,(R (R Z6003 u68 68) u104 104),Z1361,Z1361⟩,⟨(R u49 Z2543 49),(R (R Z6800 u68 68) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3517,(R (R Z7613 u44 44) u104 104),Z3517,Z3517⟩⟩,⟨⟨Z682,Z4884,Z682,Z682⟩,⟨(R u102 Z1756 102),Z6170,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u63 Z2823 63),(R Z6999 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3758,(R (R Z7798 u44 44) u104 104),Z3758,Z3758⟩⟩,⟨⟨(R Z887 u22 22),Z5168,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u56 Z2050 56),(R Z6398 u88 88),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u127 Z3050 127),(R Z7170 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4026,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z908 90),Z5179,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2105,(R Z6430 u44 44),Z2105,Z2105⟩,⟨Z3068,(R Z7181 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z225 65),(R Z4292 u22 22),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5490,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2295,(R Z6654 u44 44),Z2295,Z2295⟩,⟨(R u127 Z3258 127),(R Z7401 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4716,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1375 92),(R (R Z6012 u44 44) u68 68),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u49 Z2548 49),(R Z6808 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3536,(R Z7624 u44 44),Z3536,Z3536⟩⟩,⟨⟨(R Z694 u46 46),Z4892,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1791,Z6194,Z1791,Z1791⟩,⟨(R u127 Z2849 127),(R (R Z7020 u104 104) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3763,Z7816,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4074 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z966,Z5220,Z966,Z966⟩,⟨Z2145,Z6530,Z2145,Z2145⟩,⟨(R u92 Z3113 92),(R Z7243 u44 44),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u102 Z277 102),Z4422,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1180 u88 88),Z5823,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u110 (R u102 Z2388 102) 110),Z6707,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨Z3328,(R (R Z7515 u88 88) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z484 u26 26),(R Z4752 u22 22),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1490,Z6062,Z1490,Z1490⟩,⟨(R u49 Z2610 49),(R Z6847 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3602,(R Z7724 u44 44),Z3602,Z3602⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4940 u22 22) u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u36 Z1834 36),Z6230,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2927 49),(R Z7082 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3829,(R Z7852 u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4142,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u92 Z998 92),(R Z5315 u22 22),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R u110 Z2175 110),Z6560,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u127 Z3165 127),(R Z7278 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4494,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1260 u26 26),Z5856,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6740 u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3433,(R (R Z7537 u88 88) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z556 79),(R Z4784 u22 22),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1534,Z6102,Z1534,Z1534⟩,⟨(R u56 (R u36 Z2666 36) 56),(R Z6873 u68 68),(R u56 (R u36 Z2666 36) 56),(R u56 (R u36 Z2666 36) 56)⟩,⟨Z3654,Z7747,Z3654,Z3654⟩⟩,⟨⟨Z758,(R Z5042 u76 76),Z758,Z758⟩,⟨(R u110 (R u102 Z1955 102) 110),Z6318,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨Z2977,Z7104,Z2977,Z2977⟩,Z3868⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4202,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1063,(R Z5397 u22 22),Z1063,Z1063⟩,⟨Z2230,(R Z6611 u44 44),Z2230,Z2230⟩,⟨(R Z3225 u118 118),Z7321,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z374,Z4652,Z374,Z374⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z5960 u68 68),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u113 Z2530 113),(R Z6763 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3488,(R Z7581 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z643,Z4832,Z643,Z643⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6144 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6949 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3713,Z7775,Z3713,Z3713⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5081 u22 22),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2027 u104 104),(R Z6370 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u90 Z3011 90),Z7144,(R u90 Z3011 90),(R u90 Z3011 90)⟩,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4034,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,Z5189,Z934,Z934⟩,⟨Z2110,Z6440,Z2110,Z2110⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7205 u88 88),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4306 u22 22),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1141,Z5499,Z1141,Z1141⟩,⟨(R u110 Z2326 110),(R Z6667 u118 118),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3263 127),(R Z7437 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4733 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z6024 u68 68) u118 118),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u113 Z2569 113),(R (R Z6816 u68 68) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3560,Z7631,Z3560,Z3560⟩⟩,⟨⟨Z705,Z4900,Z705,Z705⟩,⟨(R Z1813 u100 100),Z6200,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u56 Z2860 56),(R Z7034 u118 118),(R u56 Z2860 56),(R u56 Z2860 56)⟩,⟨Z3771,(R (R Z7824 u44 44) u104 104),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4108 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,Z5257,Z971,Z971⟩,⟨(R (R Z2158 u44 44) u46 46),Z6540,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3118,(R Z7250 u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u102 Z288 102),Z4444,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u32 Z1190 32),Z5831,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u110 (R u102 Z2394 102) 110),(R Z6714 u68 68),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3376,(R Z7522 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u90 Z504 90),Z4763,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1496,Z6070,Z1496,Z1496⟩,⟨(R u113 Z2624 113),(R Z6853 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3616,Z7731,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4948 u22 22) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,Z6250,Z1871,Z1871⟩,⟨(R u113 Z2943 113),(R (R Z7088 u88 88) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4164,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z5326 u22 22),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R u110 Z2180 110),Z6566,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3182,(R Z7290 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z340 79),Z4512,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1271 90),Z5868,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u110 Z2492 110),(R (R Z6746 u68 68) u118 118),(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3439,(R (R (R Z7547 u44 44) u88 88) u104 104),Z3439,Z3439⟩⟩,⟨⟨Z576,(R Z4792 u22 22),Z576,Z576⟩,⟨(R u90 Z1545 90),(R Z6114 u88 88),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z6881 u68 68) u118 118),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3666,(R (R Z7752 u104 104) u118 118),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z762 15),(R Z5050 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6330 u44 44),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R Z2989 u26 26),Z7128,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3879⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4238,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1072,(R Z5404 u22 22),Z1072,Z1072⟩,⟨Z2240,Z6626,Z2240,Z2240⟩,⟨(R u63 Z3242 63),Z7354,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4660,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u90 Z1333 90),(R Z5966 u68 68),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2534 113),(R (R Z6779 u68 68) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,(R Z7595 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z656 79),Z4845,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6151 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u56 Z2755 56),(R Z6956 u88 88),(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3722,(R (R Z7780 u104 104) u118 118),Z3722,Z3722⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5086 u22 22),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u56 (R u36 Z2036 36) 56),(R Z6378 u88 88),(R u56 (R u36 Z2036 36) 56),(R u56 (R u36 Z2036 36) 56)⟩,⟨(R u63 Z3023 63),(R (R Z7153 u44 44) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4046,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,(R Z5200 u22 22),Z941,Z941⟩,⟨Z2125,Z6495,Z2125,Z2125⟩,⟨(R u92 Z3101 92),(R (R Z7210 u44 44) u88 88),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z249,Z4322,Z249,Z249⟩,⟨(R Z1153 u31 31),Z5643,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2347,(R Z6680 u44 44),Z2347,Z2347⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7469 u44 44) u104 104),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z455,(R Z4739 u76 76),Z455,Z455⟩,⟨Z1452,Z6030,Z1452,Z1452⟩,⟨(R u113 Z2576 113),(R (R Z6832 u68 68) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3578,Z7694,Z3578,Z3578⟩⟩,⟨⟨Z718,(R Z4916 u76 76),Z718,Z718⟩,⟨(R u36 Z1819 36),Z6210,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u56 Z2878 56),(R Z7046 u104 104),(R u56 Z2878 56),(R u56 Z2878 56)⟩,⟨Z3813,(R Z7831 u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4120 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z977,Z5296,Z977,Z977⟩,⟨Z2165,Z6546,Z2165,Z2165⟩,⟨(R u63 Z3140 63),Z7256,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z294,Z4456,Z294,Z294⟩,⟨(R u56 (R u32 Z1200 32) 56),Z5839,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6726 u44 44) u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,(R (R Z7526 u44 44) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z513 15),Z4769,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u32 Z1503 32),(R Z6082 u44 44),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2635 113),(R (R Z6863 u68 68) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,(R Z7736 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z749 79),(R Z5000 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1896 u38 38),(R Z6266 u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2953 113),(R (R Z7093 u88 88) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4174,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1044 u22 22),(R Z5350 u22 22),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2211 u44 44),(R Z6583 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3199 u64 64),Z7296,(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨(R u79 Z346 79),Z4628,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z5899 u88 88),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u49 Z2514 49),(R Z6753 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3454,(R (R Z7552 u44 44) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4798 u22 22),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6131,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,Z6888,Z2700,Z2700⟩,⟨Z3683,Z7758,Z3683,Z3683⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5061,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2001,Z6346,Z2001,Z2001⟩,⟨(R u90 Z2995 90),(R Z7132 u44 44),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4262 u22 22),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1108,(R Z5414 u22 22),Z1108,Z1108⟩,⟨Z2274,(R (R Z6634 u44 44) u104 104),Z2274,Z2274⟩,⟨(R u127 Z3250 127),(R Z7360 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z4680,(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1355,(R Z5995 u68 68),Z1355,Z1355⟩,⟨(R u113 Z2540 113),(R (R Z6797 u68 68) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3505,Z7609,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z660 79),Z4879,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R Z6162 u118 118),Z1712,Z1712⟩,⟨(R u63 (R u56 Z2814 56) 63),(R Z6985 u104 104),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3739,(R Z7788 u44 44),Z3739,Z3739⟩⟩,⟨⟨Z864,Z5131,Z864,Z864⟩,⟨(R u56 (R u36 Z2047 36) 56),(R Z6390 u88 88),(R u56 (R u36 Z2047 36) 56),(R u56 (R u36 Z2047 36) 56)⟩,⟨(R u63 Z3037 63),(R Z7158 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3986 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4054 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,(R Z5204 u22 22),Z960,Z960⟩,⟨Z2134,Z6510,Z2134,Z2134⟩,⟨Z3109,(R Z7225 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4356,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1174,Z5694,Z1174,Z1174⟩,⟨(R u110 Z2381 110),(R Z6687 u44 44),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3324,(R (R Z7494 u88 88) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z470,(R Z4747 u76 76),Z470,Z470⟩,⟨(R Z1470 u31 31),Z6042,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2595 49),(R (R Z6841 u68 68) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3593,(R Z7715 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z732 15),(R Z4925 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1825 36),Z6223,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2912,Z7055,Z2912,Z2912⟩,⟨Z3823,(R Z7836 u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4127 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z986,Z5308,Z986,Z986⟩,⟨(R u110 Z2169 110),(R Z6551 u44 44),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u127 Z3154 127),(R (R Z7273 u44 44) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4484,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1247,Z5849,Z1247,Z1247⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6734 u68 68) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3415,(R Z7531 u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z531 15),Z4778,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6094 u118 118),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u56 Z2652 56),(R (R Z6868 u68 68) u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3639,(R Z7741 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z753 79),(R Z5034 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1901 102),(R Z6294 u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2961,Z7099,Z2961,Z2961⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4188,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1051,(R Z5392 u22 22),Z1051,Z1051⟩,⟨Z2218,(R Z6594 u118 118),Z2218,Z2218⟩,⟨(R u110 Z3213 110),(R (R Z7313 u88 88) u104 104),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z365,Z4636,Z365,Z365⟩,⟨(R u90 Z1324 90),Z5943,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2526 113),(R (R Z6757 u68 68) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,(R (R Z7560 u44 44) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z622 15),Z4807,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z6138,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64)⟩,⟨(R u49 Z2707 49),(R Z6910 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3703,(R Z7766 u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z788 79),Z5072,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2019,(R Z6362 u88 88),Z2019,Z2019⟩,⟨(R u90 Z3006 90),(R Z7138 u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3902⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4284 u22 22),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5452,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2291 u76 76),(R Z6643 u104 104),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u127 Z3254 127),(R (R Z7378 u44 44) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4696,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z6004 u68 68) u104 104),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u49 Z2544 49),(R (R (R Z6801 u44 44) u68 68) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3521,(R Z7615 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z683,Z4885,Z683,Z683⟩,⟨(R u102 Z1757 102),Z6174,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u63 Z2824 63),(R Z7009 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3759,(R Z7800 u104 104),Z3759,Z3759⟩⟩,⟨⟨(R Z888 u26 26),Z5174,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2083,Z6410,Z2083,Z2083⟩,⟨(R u127 Z3051 127),Z7171,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4004⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24775 ok24775)
