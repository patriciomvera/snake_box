import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s28183 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 57349) (lf 57349)) (node (lf 10805813401) (lf 9298077833243826683932) (lf 10805813401) (lf 10805813401)) (node (lf 51132458688581) (lf 122604942622732) (lf 51132458688581) (lf 51132458688581)) (node (lf 17248952553) (lf 6567788564747913576460) (lf 17248952553) (lf 17248952553))) (node (node (lf 10268844169) (lf 89620398735384) (lf 10268844169) (lf 10268844169)) (node (lf 63225878470707) (lf 138552290541646) (lf 63225878470707) (lf 63225878470707)) (node (lf 2007251) (lf 122606955757610) (lf 2007251) (lf 2007251)) (node (lf 16712016057) (lf 945857082320945172) (lf 16712016057) (lf 16712016057))) (node (node (lf 9731956877) (lf 7526956208386795044880) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550665754) (lf 927853678659469376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 122608700719172) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 8560118010396182773810) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107389979) (lf 819738699360550936) (lf 6107389979) (lf 6107389979)) (node (lf 125907840311429) (lf 9298140915524447191126) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781959) (lf 9002641686692668473352) (lf 16577781959) (lf 16577781959)) (node (lf 3457327) (lf 1098981670956924988) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335435) (lf 3195245) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 117659421818926) (lf 15503581351) (lf 15503581351)) (node (lf 61028197556295) (lf 107758515421204) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 7231970430594467725324) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 13087719478) (lf 11476787339) (lf 11476787339)) (node (lf 499769) (lf 900815587818078254) (lf 499769) (lf 499769)) (node (lf 1761481) (lf 1044940128856637490) (lf 1761481) (lf 1761481)) (node (lf 16846119099) (lf 1044942872669356052) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422773267) (lf 138548129792016) (lf 3422773267) (lf 3422773267)) (node (lf 1548349) (lf 1008926169741606976) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 108864469827654) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 1098976173398655026) (lf 3260675) (lf 3260675))) (node (node (lf 33537050976269) (lf 9150503878454858579992) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486430125394151096454) (lf 1004379691844468744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016101) (lf 8560054936911655288840) (lf 16712016101) (lf 16712016101)) (node (lf 3473729) (lf 1044943972181180486) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 58827831894059) (lf 113262180548666) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893181585) (lf 127558314950676) (lf 13893181585) (lf 13893181585)) (node (lf 1135043461982863588) (lf 909804097791148044) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 112710479093899) (lf 16644595832) (lf 112710479093899) (lf 112710479093899)) (node (lf 93696104730989123407757334) (lf 900819985864589366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 945857083193573432) (lf 1794139) (lf 1794139)) (node (lf 139105000128700) (lf 134148203970580) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 3691175955) (lf 8043699229632225706000) (lf 3691175955) (lf 3691175955)) (node (lf 16912982172) (lf 8043744296414825070664) (lf 16912982172) (lf 16912982172)) (node (lf 1990891) (lf 1044950569250971730) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 8560181064089500958776) (lf 3440913) (lf 3440913))) (node (node (lf 516129) (lf 117658213859356) (lf 516129) (lf 516129)) (node (lf 15638012103) (lf 1004413776705437704) (lf 15638012103) (lf 15638012103)) (node (lf 1126030764498567338) (lf 846751502910849032) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3490121) (lf 127550597431388) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 123158724870216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1080977173958426768) (lf 1004418176765280294) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 66528440393833) (lf 828755793682972692) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5301985295) (lf 136352529055808) (lf 5301985295) (lf 5301985295)) (node (lf 4362543159) (lf 900822184887844922) (lf 4362543159) (lf 4362543159)) (node (lf 68725987057755) (lf 891820491177246788) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 9002893904764476096550) (lf 2056439) (lf 2056439))) (node (node (lf 18143619751945) (lf 8264843990133075312664) (lf 18143619751945) (lf 18143619751945)) (node (lf 614467) (lf 8265123241897275113548) (lf 614467) (lf 614467)) (node (lf 827461) (lf 127550597431391) (lf 827461) (lf 827461)) (node (lf 3440927) (lf 882808887232200764) (lf 3440927) (lf 3440927))) (node (node (lf 1237135) (lf 981870486714056732) (lf 1237135) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 76972189450252) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 1044909887320719368) (lf 16175194343) (lf 16175194343)) (lf 3342675)))) (node (node (node (node (lf 155659) (lf 3539297) (lf 155659) (lf 155659)) (node (lf 15100813457) (lf 8855401011470265925660) (lf 15100813457) (lf 15100813457)) (node (lf 51132458688525) (lf 105014500835348) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679251) (lf 8560054939110678544396) (lf 7852679251) (lf 7852679251))) (node (node (lf 1006739467) (lf 918841536568459288) (lf 1006739467) (lf 1006739467)) (node (lf 837769598262853778) (lf 136353804124246) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761367) (lf 860288695843356722) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 1098979471933243412) (lf 8389615723) (lf 8389615723))) (node (node (lf 88520417976457) (lf 8264843985735028801552) (lf 88520417976457) (lf 88520417976457)) (node (lf 138001394393267) (lf 1080976068271767616) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 909835989198389318) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 8560136024794692288562) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550643867) (lf 9150404799263056248856) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 9150593986731289870426) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 846751500763037704) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 9002902928456405270596) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (node (lf 1515687) (lf 138550143057966) (lf 1515687) (lf 1515687)) (node (lf 13893198023) (lf 122608834625556) (lf 13893198023) (lf 13893198023)) (node (lf 9224480056519836713138) (lf 846753703007846412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624500363) (lf 1597504) (lf 13624500363) (lf 13624500363)) (node (lf 958521) (lf 1080959575597252654) (lf 958521) (lf 958521)) (node (lf 15101255833) (lf 1098983324385181746) (lf 15101255833) (lf 15101255833)) (node (lf 70926889492573) (lf 1044943972181000212) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14161207443) (lf 7379535378184181071888) (lf 14161207443) (lf 14161207443)) (node (lf 4094124061) (lf 1117015860944044096) (lf 4094124061) (lf 4094124061)) (node (lf 843843) (lf 1099000917913403462) (lf 843843) (lf 843843)) (node (lf 3326211) (lf 7305757431078695960632) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280084) (lf 9298086838244058185752) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259987013) (lf 747672311309844488) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 8560090965708674318344) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 1098987168515063878) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 3539321) (lf 1006706695) (lf 1006706695)) (node (lf 129205167055019) (lf 13690830912) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101173961) (lf 134153237331988) (lf 15101173961) (lf 15101173961)) (node (lf 7986896951) (lf 1044912086343974924) (lf 7986896951) (lf 7986896951))) (node (node (lf 702640716170477700) (lf 900819991971561526) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101717107859607) (lf 1080963973643763766) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626206978123) (lf 1044957721445335096) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056863) (lf 7231889380094826070054) (lf 1056863) (lf 1056863))) (node (node (lf 10268893319) (lf 7896134284241535614992) (lf 10268893319) (lf 10268893319)) (node (lf 516151) (lf 9298140907827865796680) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 1098993770618060882) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 8560199078488010473528) (lf 3277077) (lf 3277077))) (node (node (lf 778263) (lf 136349911810076) (lf 778263) (lf 778263)) (node (lf 13490495625) (lf 74773166784520) (lf 13490495625) (lf 13490495625)) (node (lf 13429734148749317144652) (lf 882780299929878536) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3293515))) (node (node (node (lf 1122313) (lf 10939924496) (lf 1122313) (lf 1122313)) (node (lf 11745419407) (lf 113263388508236) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 1044957720237375526) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259515448) (lf 846774590507466772) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892706443) (lf 963882483530252364) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023607) (lf 1135009369000771642) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 909834883244310596) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 7231952432688632627242) (lf 2023663) (lf 2023663))) (node (node (lf 10330428900450345598984) (lf 100065759117336) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1663171) (lf 9150593979034708475980) (lf 1663171) (lf 1663171)) (node (lf 134155989721284) (lf 1099005867393450088) (lf 134155989721284) (lf 134155989721284)) (node (lf 3178789) (lf 891816086486958140) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627507527822) (lf 7527172387765978988572) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416455883) (lf 882810539720867852) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943791) (lf 9003056017858387312648) (lf 16040943791) (lf 16040943791)) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3260771) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 9298140883638609985564) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 105015306240020) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332435) (lf 6936804511016068513804) (lf 8255332435) (lf 8255332435))) (node (node (lf 2885804043) (lf 963877532842246168) (lf 2885804043) (lf 2885804043)) (node (lf 8929061901273685835922) (lf 138553095848026) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248573974) (lf 1004410480989077554) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599027) (lf 945859281344233492) (lf 16980599027) (lf 16980599027))) (node (node (lf 1187981) (lf 109960827043856) (lf 1187981) (lf 1187981)) (node (lf 102816351084699) (lf 1008919572671742016) (lf 102816351084699) (lf 102816351084699)) (node (lf 70925010313249) (lf 945864779774967878) (lf 70925010313249) (lf 70925010313249)) (node (lf 17249018097) (lf 882803389674061874) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550627467) (lf 1008889885857677336) (lf 12550627467) (lf 12550627467)) (node (lf 98531217785703672605851654) (lf 122604942254092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004680) (lf 74772964868104) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391803) (lf 9002920942854914785348) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 15637880999) (lf 113261912113206) (lf 15637880999) (lf 15637880999)) (node (lf 13893165199) (lf 115461539381268) (lf 13893165199) (lf 13893165199)) (node (lf 13724936103172250681444) (lf 882782498953134092) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 42333143965709) (lf 13825761358) (lf 42333143965709) (lf 42333143965709)) (node (lf 7852236821) (lf 7600959373956556062766) (lf 7852236821) (lf 7852236821)) (node (lf 2040033) (lf 882806688410271800) (lf 2040033) (lf 2040033)) (node (lf 114852675792889672658419772) (lf 1044946171204288532) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 945853788618670227) (lf 981863889644290064) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8389140541) (lf 7896125307828606435400) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 1044946177043005514) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 9002857885863061717048) (lf 3260681) (lf 3260681))) (node (node (lf 846764701413228684) (lf 8855446045267516456984) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1477237857281687620) (lf 1004400582565707784) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7449960523) (lf 7305739390291907379208) (lf 7449960523) (lf 7449960523)) (node (lf 3293509) (lf 111057922916426) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 1053937981793255562) (lf 15033172032) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101173905) (lf 860285396503117862) (lf 15101173905) (lf 15101173905)) (node (lf 16712130743) (lf 9003056020057410568204) (lf 16712130743) (lf 16712130743))) (node (node (lf 918820095354028164) (lf 1080971125167358006) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135801968418967) (lf 7896125297933001785398) (lf 135801968418967) (lf 135801968418967)) (node (lf 120410684874907) (lf 1098983324787834936) (lf 120410684874907) (lf 120410684874907)) (node (lf 974943) (lf 801732000385220646) (lf 974943) (lf 974943))) (node (node (lf 14429642899) (lf 8265123208911926280208) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 9150666034429723279432) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 127550328922204) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 1044936275599786040) (lf 3424537) (lf 3424537))) (node (node (lf 1319063) (lf 819740898383806492) (lf 1319063) (lf 1319063)) (node (lf 1908937) (lf 1044957718224109576) (lf 1908937) (lf 1908937)) (node (lf 1957999) (lf 891787499184635912) (lf 1957999) (lf 1957999)) (lf 3440975))) (node (node (node (lf 40133852274697) (lf 927831143100301328) (lf 40133852274697) (lf 40133852274697)) (node (lf 8781505959233624260750) (lf 131955086458956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470404365078690807826) (lf 1098969576328912934) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130805) (lf 97862709297172) (lf 16712130805) (lf 16712130805))) (node (node (lf 1187857) (lf 1080981569252753494) (lf 1187857) (lf 1187857)) (node (lf 8120639513) (lf 9298167921729048674362) (lf 8120639513) (lf 8120639513)) (node (lf 68725718491165) (lf 107764958068804) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958079) (lf 7305793452179133595690) (lf 1958079) (lf 1958079))) (node (node (lf 12416458905) (lf 113259898847256) (lf 12416458905) (lf 12416458905)) (node (lf 11953832472922519257092) (lf 8855401038958056620110) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047274535) (lf 6567671468958578475016) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 8560199080687033729084) (lf 3309861) (lf 3309861))) (node (node (lf 4362346525) (lf 8265042150715703230492) (lf 4362346525) (lf 4362346525)) (node (lf 129206375243915) (lf 1004413776973873164) (lf 129206375243915) (lf 129206375243915)) (node (lf 8855513644349823500462) (lf 846753699786293260) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178845)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 1324114368627269638) (lf 11677466670) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 112713566560397) (lf 122607894986772) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 828739303424589836) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722763) (lf 1116999920173121560) (lf 9597722763) (lf 9597722763)) (node (lf 499763) (lf 136355548954736) (lf 499763) (lf 499763)) (node (lf 16577650839) (lf 945860937054306354) (lf 16577650839) (lf 16577650839)) (node (lf 16846315739) (lf 1098981670956531732) (lf 16846315739) (lf 16846315739))) (node (node (lf 1812111379) (lf 119856431841296) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150620029098) (lf 1008923970718318656) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450695200) (lf 122608834805830) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162371) (lf 9002902918560800620594) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 9298059816646293913624) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023109831) (lf 122608834625599) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145191) (lf 6567788562548890320904) (lf 16175145191) (lf 16175145191)) (node (lf 3350935) (lf 9003056050843736145988) (lf 3350935) (lf 3350935)))) (node (node (node (lf 172037) (lf 3424627) (lf 172037) (lf 172037)) (node (lf 1908873) (lf 138550679928886) (lf 1908873) (lf 1908873)) (node (lf 16174932173) (lf 6376095764) (lf 16174932173) (lf 16174932173)) (node (lf 139104933028069) (lf 891789698207891468) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9887797112474236461066) (lf 15033172035) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 31339772698647) (lf 9150503890549486485550) (lf 31339772698647) (lf 31339772698647)) (node (lf 2039961) (lf 1004411580903374904) (lf 2039961) (lf 2039961)) (node (lf 141304224719037) (lf 115455969345556) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10182728842672787832836) (lf 1134986279256588304) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685099164) (lf 9150503904843137646664) (lf 12685099164) (lf 12685099164)) (node (lf 1925351) (lf 1098989367538212938) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 8560172056890246201400) (lf 3244301) (lf 3244301))) (node (node (lf 103364630364300) (lf 10469507100) (lf 103364630364300) (lf 103364630364300)) (node (lf 110514274869385) (lf 1004410478170505224) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 828737105475076104) (lf 16040943787) (lf 16040943787)) (node (lf 3227975) (lf 1098989367538319434) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 112163608428616) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174882961) (lf 1004410480183771174) (lf 16174882961) (lf 16174882961)) (node (lf 16577781943) (lf 846767993437601812) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154255887) (lf 113260637044800) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925142) (lf 8265123229802647207990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868826) (lf 103360469106748) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105591) (lf 7231970444888118886438) (lf 2105591) (lf 2105591))) (node (node (lf 7896026202252887867526) (lf 85772107743256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11806492703664705601568) (lf 8043744298613848326220) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693637) (lf 134153237332060) (lf 7315693637) (lf 7315693637)) (node (lf 3244315) (lf 9003056044246666379320) (lf 3244315) (lf 3244315))) (node (node (lf 1269911) (lf 900805692213428252) (lf 1269911) (lf 1269911)) (node (lf 50033081294923) (lf 1098983321566609416) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 8560199052099731406856) (lf 7584210991) (lf 7584210991)) (lf 3162451))) (node (node (node (lf 9740205143287027277830) (lf 1116982327450206224) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16107552912) (lf 119860592590926) (lf 16107552912) (lf 16107552912)) (node (lf 14430134419) (lf 882798991828877354) (lf 14430134419) (lf 14430134419)) (node (lf 16712114409) (lf 846777889042399252) (lf 16712114409) (lf 16712114409))) (node (node (lf 1224988445433233416) (lf 1117024659922944112) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16711622809) (lf 1008916274136809536) (lf 16711622809) (lf 16711622809)) (node (lf 12839492372788972978204) (lf 1044942872669577284) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8658067569) (lf 6936804531906789441586) (lf 8658067569) (lf 8658067569))) (node (node (lf 1946378259) (lf 131951596797976) (lf 1946378259) (lf 1946378259)) (node (lf 13758963909) (lf 8855446074954330406990) (lf 13758963909) (lf 13758963909)) (node (lf 15638257863) (lf 7305541231908302716936) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 1044938474623041596) (lf 3162411) (lf 3162411))) (node (node (lf 6509830169) (lf 8043699236229295472668) (lf 6509830169) (lf 6509830169)) (node (lf 8634004080183119200394) (lf 122604942491660) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657395039200723052) (lf 76971988123660) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3342685))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 8043708243428550230044) (lf 10805813393) (lf 10805813393)) (node (lf 59928551710789) (lf 1098983321835044876) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974505) (lf 6789149493632830849036) (lf 1974505) (lf 1974505))) (node (node (lf 13490135177) (lf 107212584779800) (lf 13490135177) (lf 13490135177)) (node (lf 102816619585683) (lf 119861129461846) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443400389) (lf 1044940128319766570) (lf 16443400389) (lf 16443400389)) (node (lf 9445854497302812360888) (lf 101161244229652) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 9731956877) (lf 8264825971336519286800) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550600218) (lf 963882476215304256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 1098986074036666436) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 828760195219259442) (lf 8658034753) (lf 8658034753))) (node (node (lf 85232590957988797898440714) (lf 7527091320773662916632) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15369543813) (lf 8855446079352376918102) (lf 15369543813) (lf 15369543813)) (node (lf 16577781927) (lf 747672307484491784) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 7453376426261984362564) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597579) (lf 3244397) (lf 1597579) (lf 1597579)) (node (lf 12282290311) (lf 123156980039726) (lf 12282290311) (lf 12282290311)) (node (lf 43435743043599) (lf 122608700391444) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 7453331359479384997900) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624270987) (lf 12483584058) (lf 13624270987) (lf 13624270987)) (node (lf 4094107669) (lf 918829986595995694) (lf 4094107669) (lf 4094107669)) (node (lf 2040023) (lf 1044957721042681906) (lf 2040023) (lf 2040023)) (node (lf 9298289549712696230074) (lf 107759387836436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570256915) (lf 819734301314039824) (lf 5570256915) (lf 5570256915)) (node (lf 4362575931) (lf 1117012562409111616) (lf 4362575931) (lf 4362575931)) (node (lf 876645) (lf 108858899685446) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 9003056040948131495986) (lf 3285391) (lf 3285391))) (node (node (lf 51129237020685) (lf 9298077831044803428376) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466154191170060422) (lf 105012487421960) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 6936777487219280986120) (lf 15638241481) (lf 15638241481)) (node (lf 3506497) (lf 1098987168514932806) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 1342130966160039946) (lf 123157785346106) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 16175079631) (lf 12818677780) (lf 16175079631) (lf 16175079631)) (node (lf 2023543) (lf 9002920912068589207564) (lf 2023543) (lf 2023543))) (node (node (lf 86321394720901) (lf 16912769148) (lf 86321394720901) (lf 86321394720901)) (node (lf 93696104730988573316399126) (lf 918834384642506806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398278219) (lf 1004418177973239864) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754468896956) (lf 127550597431316) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 5838659603) (lf 8265060158517142978576) (lf 5838659603) (lf 5838659603)) (node (lf 1564735) (lf 8855401035659521736776) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 1044957723190165586) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 891813888537444408) (lf 3457297) (lf 3457297))) (node (node (lf 778273) (lf 119857237147676) (lf 778273) (lf 778273)) (node (lf 13490512009) (lf 945830694914506760) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930637) (lf 8560136001704948105224) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162443) (lf 1099005860212703324) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 1335363) (lf 13355901063) (lf 13355901063)) (node (lf 11745452199) (lf 131954818023496) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069697327248) (lf 91265841201190) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 70926621122665) (lf 846770192460890132) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9731956871) (lf 927851485340483656) (lf 9731956871) (lf 9731956871)) (node (lf 3825655833) (lf 918836583665762362) (lf 3825655833) (lf 3825655833)) (node (lf 53332555816989) (lf 891820484734795844) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 6936777505910978658346) (lf 2056431) (lf 2056431))) (node (node (lf 31337759285257) (lf 9150287705672744402968) (lf 31337759285257) (lf 31337759285257)) (node (lf 680003) (lf 9150566957436944203852) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 127558314983528) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 8560172059089269456956) (lf 3473695) (lf 3473695))) (node (node (lf 1564823) (lf 1008892084880932892) (lf 1564823) (lf 1564823)) (node (lf 99740291179273090748661770) (lf 122604941901836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 74774039199752) (lf 16175194319) (lf 16175194319)) (lf 3359063)))) (node (node (node (node (lf 9518817189505810874372) (lf 3162467) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1008894837687255184) (lf 9150548916650155622428) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 59928551710733) (lf 91265840758804) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 6936777489418304241676) (lf 7852679219) (lf 7852679219))) (node (node (lf 1812045835) (lf 927831143637172248) (lf 1812045835) (lf 1812045835)) (node (lf 1089973376620322978) (lf 138552827412566) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 65426781003847) (lf 1004403883919212594) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 882808885621522452) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731940489) (lf 95667175669776) (lf 9731940489) (lf 9731940489)) (node (lf 103916399583387) (lf 1117004865827602496) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 909835982755938374) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 846774593728774194) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698127515) (lf 918817891968090136) (lf 14698127515) (lf 14698127515)) (node (lf 47834057990151) (lf 9298167939321234718810) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642341) (lf 882780298318872584) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506487) (lf 909834883042984004) (lf 3506487) (lf 3506487)))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 1368201) (lf 12214337590) (lf 1368201) (lf 1368201)) (node (lf 16040714443) (lf 111063492804628) (lf 16040714443) (lf 16040714443)) (node (lf 2007157) (lf 9002857861673805905932) (lf 2007157) (lf 2007157))) (node (node (lf 7453250302387237781643) (lf 13423108168) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852204053) (lf 1116988373153087534) (lf 7852204053) (lf 7852204053)) (node (lf 16711868617) (lf 1098976173398679602) (lf 16711868617) (lf 16711868617)) (node (lf 68727329366109) (lf 1098987168514752532) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013756563) (lf 8264979093723850162192) (lf 12013756563) (lf 12013756563)) (node (lf 8389107771) (lf 1135030259721961536) (lf 8389107771) (lf 8389107771)) (node (lf 942187) (lf 945866978798223434) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 7453331383668640809016) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280076) (lf 9298122867041077215256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 1004393985495842824) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255283307) (lf 801715507710803976) (lf 8255283307) (lf 8255283307)) (node (lf 3195205) (lf 945866979670638666) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (node (lf 129205167022219) (lf 13825065024) (lf 129205167022219) (lf 129205167022219)) (node (lf 16174915785) (lf 134148203995156) (lf 16174915785) (lf 16174915785)) (node (lf 7986667575) (lf 76973062455308) (lf 7986667575) (lf 7986667575))) (node (node (lf 7526974222789667537028) (lf 900827140072210486) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135802102669463) (lf 1116992771199598646) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398212635) (lf 105015709368376) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007735) (lf 6789203551122010554406) (lf 1007735) (lf 1007735))) (node (node (lf 12282175639) (lf 8265105194513416765456) (lf 12282175639) (lf 12282175639)) (node (lf 516143) (lf 8855446071655795523656) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 1098993765584724050) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293461) (lf 909828287046959160) (lf 3293461) (lf 3293461))) (node (node (lf 778255) (lf 138548935098396) (lf 778255) (lf 778255)) (node (lf 15638012101) (lf 122604674056200) (lf 15638012101) (lf 15638012101)) (node (lf 13429788193594314408012) (lf 882780301003620360) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3342667))) (node (node (node (lf 13745036271623) (lf 819744752043212816) (lf 13745036271623) (lf 13745036271623)) (node (lf 16040452263) (lf 117661435084876) (lf 16040452263) (lf 16040452263)) (node (lf 63228026216531) (lf 91266713640998) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872496543863466164280) (lf 882803388063301652) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11745222791) (lf 963883583041880142) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136281) (lf 7527172404258653405242) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057741) (lf 1004413780731969604) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023647) (lf 9002839863767970807850) (lf 2023647) (lf 2023647))) (node (node (lf 10268893321) (lf 10201071640) (lf 10268893321) (lf 10268893321)) (node (lf 1728707) (lf 9298167931624653324364) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 134153237332076) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 8560181066288524214332) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 7600959364060951412764) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 882782499154460684) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911055) (lf 1098953083654602760) (lf 16040911055) (lf 16040911055)) (lf 3539287)))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1335429) (lf 1335429)) (node (lf 19596607492) (lf 9150593952646429409308) (lf 19596607492) (lf 19596607492)) (node (lf 59929625468941) (lf 122607492284436) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255332403) (lf 7231952416195958210572) (lf 8255332403) (lf 8255332403))) (node (node (lf 2885902347) (lf 981891931351760920) (lf 2885902347) (lf 2885902347)) (node (lf 466995) (lf 131956428636256) (lf 466995) (lf 466995)) (node (lf 14430134471) (lf 891817741525762098) (lf 14430134471) (lf 14430134471)) (node (lf 16980599019) (lf 103360267517972) (lf 16980599019) (lf 16980599019))) (node (node (lf 1187977) (lf 112159850332176) (lf 1187977) (lf 1187977)) (node (lf 138001260109979) (lf 1080977167783411776) (lf 138001260109979) (lf 138001260109979)) (node (lf 1585337444088922204) (lf 1004418178912763974) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17249018081) (lf 8560172053591711318066) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698111115) (lf 1080947480969347096) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821732469624815622) (lf 14965792788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196226605860044872) (lf 1044909887320129544) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3440955) (lf 1044942872669552708) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 15637733513) (lf 117659958689846) (lf 15637733513) (lf 15637733513)) (node (lf 8781650092016033906830) (lf 115455096930324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 8560172032700990390284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 42333143932933) (lf 14362632278) (lf 42333143932933) (lf 42333143932933)) (node (lf 958485) (lf 8265042160611307880494) (lf 958485) (lf 958485)) (node (lf 1843353) (lf 1004410481391730744) (lf 1843353) (lf 1843353)) (node (lf 114852675792889672658288700) (lf 111057922768916) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1677893651) (lf 1008885487811166224) (lf 1677893651) (lf 1677893651)) (node (lf 68723839311901) (lf 8043699260418551283784) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 1044957722653294666) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 7305793459875714990136) (lf 3293449) (lf 3293449))) (node (node (lf 87971467575436) (lf 9150593950447406153752) (lf 87971467575436) (lf 87971467575436)) (node (lf 13490512069) (lf 828737104602660872) (lf 13490512069) (lf 13490512069)) (node (lf 8255266891) (lf 7453313342881852227592) (lf 8255266891) (lf 8255266891)) (node (lf 3342661) (lf 1098989367538188362) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 1053944578863022218) (lf 16107044928) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16174915729) (lf 1004400584578973734) (lf 16174915729) (lf 16174915729)) (node (lf 16577880279) (lf 1098955282677858316) (lf 16577880279) (lf 16577880279))) (node (node (lf 918820095555379332) (lf 1116999922186387510) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135801968320663) (lf 9150503894947532996662) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407790235) (lf 1099000916973879352) (lf 138003407790235) (lf 138003407790235)) (node (lf 909407) (lf 9002812839971183280166) (lf 909407) (lf 909407))) (node (node (lf 12282159239) (lf 9298140877041540218896) (lf 12282159239) (lf 12282159239)) (node (lf 11806208975238779568160) (lf 7896134317226884448332) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258181) (lf 127558314950748) (lf 7047258181) (lf 7047258181)) (node (lf 3473689) (lf 101162318266424) (lf 3473689) (lf 3473689))) (node (node (lf 1319055) (lf 7379517370382741323804) (lf 1319055) (lf 1319055)) (node (lf 1646729) (lf 105012488142856) (lf 1646729) (lf 1646729)) (node (lf 7584211051) (lf 891787500258377736) (lf 7584211051) (lf 7584211051)) (lf 3457359))) (node (node (node (lf 9739988966106397196292) (lf 963859940119330832) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433745) (lf 136353133035596) (lf 1433745) (lf 1433745)) (node (lf 12470512451469747699730) (lf 1099000915765919782) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130793) (lf 1044932977064558612) (lf 16712130793) (lf 16712130793))) (node (node (lf 9346855575561) (lf 1080981571400237142) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023577) (lf 918844280247222336) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492374438441861196) (lf 107758515617860) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 9445859000902036996286) (lf 8560172049193664806954) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12416393353) (lf 117657945423896) (lf 12416393353) (lf 12416393353)) (node (lf 97926681079912863791333380) (lf 9298122896727891165262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 6789032397843495747592) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 909830486070214716) (lf 3326245) (lf 3326245))) (node (node (lf 6509830173) (lf 8855337961075482624028) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 945832893937762316) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 882782497342128140) (lf 1974385) (lf 1974385)) (lf 3244381)))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 1324114369164140550) (lf 109962840309806) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 13758931085) (lf 105015977410580) (lf 13758931085) (lf 13758931085)) (node (lf 16846332147) (lf 8560117989505461846028) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403029131) (lf 10940022812) (lf 10403029131) (lf 10403029131)) (node (lf 417813) (lf 138554572243056) (lf 417813) (lf 417813)) (node (lf 135804116066455) (lf 105015306584114) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 891820483057057812) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 123154966773776) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029082) (lf 1080981565829988416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585337444088922144) (lf 1044943978019749958) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3187075) (lf 9002920932959310135346) (lf 3187075) (lf 3187075))) (node (node (lf 51129237069845) (lf 7896125281440327368728) (lf 51129237069845) (lf 51129237069845)) (node (lf 118211393151111) (lf 127558314950719) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712016103) (lf 6789167505832317108232) (lf 16712016103) (lf 16712016103)) (node (lf 3375425) (lf 1098986069003436100) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3277173) (lf 4630683653) (lf 4630683653)) (node (lf 15637880969) (lf 12482773050) (lf 15637880969) (lf 15637880969)) (node (lf 13893214353) (lf 14966030356) (lf 13893214353) (lf 13893214353)) (node (lf 16980582645) (lf 8560181039900245147660) (lf 16980582645) (lf 16980582645))) (node (node (lf 9887797112474035109892) (lf 15033983072) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 30239992635415) (lf 8855446057362144362542) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950537) (lf 909828286174543928) (lf 16711950537) (lf 16711950537)) (node (lf 140754468946164) (lf 1098993765584617492) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1237015) (lf 7527172381168909221904) (lf 1237015) (lf 1237015)) (node (lf 16912982202) (lf 9298077857433082495048) (lf 16912982202) (lf 16912982202)) (node (lf 1990887) (lf 115455097012306) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 882806689282687032) (lf 3293453) (lf 3293453))) (node (node (lf 103364831715468) (lf 109961632350236) (lf 103364831715468) (lf 103364831715468)) (node (lf 1646791) (lf 891817738707189768) (lf 1646791) (lf 1646791)) (node (lf 16846250187) (lf 9002839845076273135624) (lf 16846250187) (lf 16846250187)) (node (lf 3260743) (lf 1098993765584699474) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 113263120072776) (lf 61026049810471) (lf 61026049810471)) (node (lf 16175079569) (lf 1004411579695415334) (lf 16175079569) (lf 16175079569)) (node (lf 16577650871) (lf 882796790993436692) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 123156241842240) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651826838) (lf 8855446061760190873654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331803290) (lf 1044938474622804028) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105583) (lf 846767996659007526) (lf 2105583) (lf 2105583))) (node (node (lf 1253401) (lf 702645109048705048) (lf 1253401) (lf 1253401)) (node (lf 11806492703664705568800) (lf 8265105227498765598796) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 893029) (lf 134148203995228) (lf 893029) (lf 893029)) (node (lf 3391773) (lf 1098979471933669432) (lf 3391773) (lf 3391773))) (node (node (lf 1269903) (lf 918820090991345692) (lf 1269903) (lf 1269903)) (node (lf 58829174317131) (lf 1098953083654496264) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449960527) (lf 909801898767892488) (lf 7449960527) (lf 7449960527)) (lf 3195219))) (node (node (node (lf 9740205143287027277828) (lf 10939990040) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1466419) (lf 123159127523406) (lf 1466419) (lf 1466419)) (node (lf 16309248211) (lf 1004410480452206634) (lf 16309248211) (lf 16309248211)) (node (lf 16712114361) (lf 882806686598234132) (lf 16712114361) (lf 16712114361))) (node (node (lf 1224996691971784716) (lf 5756068777307456864272) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 136351858475160) (lf 1080973869248479296) (lf 136351858475160) (lf 136351858475160)) (node (lf 12839492374438441746460) (lf 1044957722250641476) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 8658067553) (lf 7231952437086679138354) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959660571) (lf 136349643374616) (lf 3959660571) (lf 3959660571)) (node (lf 13490495621) (lf 9150593980134220103758) (lf 13490495621) (lf 13490495621)) (node (lf 15638257831) (lf 630578720796672008) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 103361341521980) (lf 3309867) (lf 3309867))) (node (node (lf 4362346513) (lf 8265060165114212745244) (lf 4362346513) (lf 4362346513)) (node (lf 8634058123378647646346) (lf 1044940126306500620) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200723048) (lf 1044912086343385100) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 15100813469) (lf 8043744272225569259548) (lf 15100813469) (lf 15100813469)) (node (lf 42336231399437) (lf 1098955282677751820) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105585) (lf 6936723446222775697420) (lf 2105585) (lf 2105585))) (node (node (lf 7379382255801213173892) (lf 900809545872900120) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 133603213631667) (lf 123159664394326) (lf 133603213631667) (lf 133603213631667)) (node (lf 2007237) (lf 1044957720505810986) (lf 2007237) (lf 2007237)) (node (lf 2056315) (lf 1044936275599491092) (lf 2056315) (lf 2056315))) (node (node (lf 9731956873) (lf 85771570872336) (lf 9731956873) (lf 9731956873)) (node (lf 103916399648939) (lf 981896874993221696) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 1098986069003329604) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 9002839868166017318962) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361555) (lf 8264961083723387158552) (lf 10537361555) (lf 10537361555)) (node (lf 8412634141899923931268) (lf 9150593984532266614870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 801715503818244104) (lf 15503777959) (lf 15503777959)) (node (lf 3522863) (lf 891820484533469252) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597587) (lf 3260781) (lf 1597587) (lf 1597587)) (node (lf 15503646887) (lf 131953073193006) (lf 15503646887) (lf 15503646887)) (node (lf 12322920488879339945998) (lf 108864469516308) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315699) (lf 846753701934104588) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476885643) (lf 1335360) (lf 11476885643) (lf 11476885643)) (node (lf 7852236857) (lf 963865983540789294) (lf 7852236857) (lf 7852236857)) (node (lf 1761433) (lf 105015306715186) (lf 1761433) (lf 1761433)) (node (lf 2072701) (lf 1098986069003108372) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 7379517363785671557136) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026781) (lf 1135026961187029056) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 1098987173548294214) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 1098976173398786098) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569877) (lf 7896134288639582126104) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489704943750) (lf 74773166194696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081641) (lf 7231925392399170682888) (lf 16712081641) (lf 16712081641)) (node (lf 3522881) (lf 1044943972449714246) (lf 3522881) (lf 3522881)))) (node (node (node (lf 107761535877253) (lf 3473785) (lf 107761535877253) (lf 107761535877253)) (node (lf 1342130966965346314) (lf 138550948364346) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 15101190289) (lf 7248535572) (lf 15101190289) (lf 15101190289)) (node (lf 8121147479) (lf 945832894810177548) (lf 8121147479) (lf 8121147479))) (node (node (lf 112710479126669) (lf 963877534318641198) (lf 112710479126669) (lf 112710479126669)) (node (lf 101717107957911) (lf 981884780365217846) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626206978131) (lf 1044940129259290680) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056887) (lf 1099005860212703252) (lf 1056887) (lf 1056887))) (node (node (lf 5838921751) (lf 9150503874056812068880) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 8265123239698251857992) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 115455969452114) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 9002902921859335503928) (lf 3490065) (lf 3490065))) (node (node (lf 221207) (lf 123155772080156) (lf 221207) (lf 221207)) (node (lf 1646789) (lf 1004418174752014344) (lf 1646789) (lf 1646789)) (node (lf 110016824881924623630630988) (lf 846751503984590856) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3244363) (lf 134148204101724) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13356032135) (lf 734170311808974864) (lf 13356032135) (lf 13356032135)) (node (lf 11745452175) (lf 136352864600136) (lf 11745452175) (lf 11745452175)) (node (lf 1080987069697294480) (lf 122606687322150) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 66528306077753) (lf 1098971775351734292) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892722831) (lf 963880284506996808) (lf 13892722831) (lf 13892722831)) (node (lf 8120639543) (lf 1008908577555349562) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605901) (lf 1004411581708681284) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056415) (lf 9002812842170206535722) (lf 2056415) (lf 2056415))) (node (node (lf 10330320810210796666888) (lf 9297861658262689251352) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1614019) (lf 9298140910026889052236) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1099005865245966440) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 882808888305942588) (lf 3490079) (lf 3490079))) (node (node (lf 1826967) (lf 1116978477548437532) (lf 1826967) (lf 1826967)) (node (lf 99740291233316286277107722) (lf 1004393985764278284) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194287) (lf 1098953083654471688) (lf 16175194287) (lf 16175194287)) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 9298122869240100470812) (lf 1368227) (lf 1368227)) (node (lf 59929625468997) (lf 122606686879764) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986896979) (lf 801717705660317708) (lf 7986896979) (lf 7986896979))) (node (node (lf 2885787659) (lf 927848735823216664) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 123159932829786) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 47834326425623) (lf 882810542271004722) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 891816085010481172) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940489) (lf 100065222246416) (lf 9731940489) (lf 9731940489)) (node (lf 138001394393259) (lf 1135019264605519936) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 1004413780866187334) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 9002857882564526833714) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627475) (lf 927825091357048856) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821735768226848834) (lf 9150666047623862812768) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642313) (lf 891787497707831304) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522871) (lf 8560199085085080240196) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (node (lf 1908903) (lf 109963377180726) (lf 1908903) (lf 1908903)) (node (lf 13893197967) (lf 111057050353684) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867123) (lf 7305793435686459179020) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1155085) (lf 13423370312) (lf 1155085) (lf 1155085)) (node (lf 499733) (lf 1135002771931004974) (lf 499733) (lf 499733)) (node (lf 16711868569) (lf 1099000916571226162) (lf 16711868569) (lf 16711868569)) (node (lf 68726792364093) (lf 945866977925742612) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161240211) (lf 918813493921579024) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860061) (lf 1117024657037197376) (lf 68723570860061) (lf 68723570860061)) (node (lf 13060808272824844976194) (lf 111057050501194) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3211529) (lf 846777891189915704) (lf 3211529) (lf 3211529))) (node (node (lf 103914386186381) (lf 8265123213309972791320) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259986953) (lf 1004396184519131144) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 9002812823478508863496) (lf 7315742795) (lf 7315742795)) (node (lf 3227973) (lf 9002956974950468698186) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 837765199679471754) (lf 14362001472) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13758963857) (lf 134155384815636) (lf 13758963857) (lf 13758963857)) (node (lf 16712130803) (lf 1098955282677727244) (lf 16712130803) (lf 16712130803))) (node (node (lf 918813498284261508) (lf 927841589735833654) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 100617327796375) (lf 1135007169977516086) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 101162318291000) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007727) (lf 6936777503711955402790) (lf 1007727) (lf 1007727))) (node (node (lf 14429659287) (lf 8855401004873196158992) (lf 14429659287) (lf 14429659287)) (node (lf 1564859) (lf 9150593976835685220424) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 1099000918718709842) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 9002920936257845018680) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 783712101364776988) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490495625) (lf 1044940126038065160) (lf 13490495625) (lf 13490495625)) (node (lf 13429788191944845590604) (lf 9002893888271801679880) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3359055))) (node (node (node (lf 40133852209159) (lf 89619861864464) (lf 40133852209159) (lf 40133852209159)) (node (lf 16040452239) (lf 119860458373196) (lf 16040452239) (lf 16040452239)) (node (lf 50033618214931) (lf 122606687453222) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710259417144) (lf 891810587452260372) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13892968591) (lf 1080977171206242382) (lf 13892968591) (lf 13892968591)) (node (lf 4362543129) (lf 9150503897146556252218) (lf 4362543129) (lf 4362543129)) (node (lf 53332555702301) (lf 945863680263340100) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023615) (lf 8560136020396645777450) (lf 2023615) (lf 2023615))) (node (node (lf 12416393367) (lf 109961363914776) (lf 12416393367) (lf 12416393367)) (node (lf 1613893) (lf 9150666036628746534988) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 134148204101727) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 9002902924058358759484) (lf 3227941) (lf 3227941))) (node (node (lf 2214830105) (lf 7896107269240841109532) (lf 2214830105) (lf 2214830105)) (node (lf 113813212455051) (lf 1004410478438940684) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911023) (lf 801717702841499660) (lf 16040911023) (lf 16040911023)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 9298167905236374257692) (lf 1368103) (lf 1368103)) (node (lf 13758980293) (lf 105015708942356) (lf 13758980293) (lf 13758980293)) (node (lf 7718199347) (lf 7305739392490930634764) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033385995) (lf 1008895936929988632) (lf 5033385995) (lf 5033385995)) (node (lf 3825623061) (lf 136354475212896) (lf 3825623061) (lf 3825623061)) (node (lf 16577650887) (lf 1004411580500721714) (lf 16577650887) (lf 16577650887)) (node (lf 16980599003) (lf 1044938474622779412) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319057) (lf 113259361976336) (lf 1319057) (lf 1319057)) (node (lf 138001260044443) (lf 1117005965339246656) (lf 138001260044443) (lf 138001260044443)) (node (lf 1585320401457348640) (lf 108864469696582) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17248952545) (lf 9002893911361545863218) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698373275) (lf 1116976278525181976) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768159698950) (lf 122606687084582) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860028488) (lf 74774038609928) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3506491) (lf 107759388033092) (lf 3506491) (lf 3506491)))) (node (node (node (lf 106501) (lf 3506545) (lf 106501) (lf 106501)) (node (lf 1515657) (lf 123157516910646) (lf 1515657) (lf 1515657)) (node (lf 13893214409) (lf 122609640030228) (lf 13893214409) (lf 13893214409)) (node (lf 16712114419) (lf 882782500026875916) (lf 16712114419) (lf 16712114419))) (node (node (lf 81000833945388945089052676) (lf 14631067738) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 7896125293534955274286) (lf 1499191) (lf 1499191)) (node (lf 2040009) (lf 891817741928415288) (lf 2040009) (lf 2040009)) (node (lf 114852675792889672121417788) (lf 1098989367538040852) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946361877) (lf 1080943082922835984) (lf 1946361877) (lf 1946361877)) (node (lf 8389107741) (lf 8265060189303468556360) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 122609103372362) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 7453367412465659838520) (lf 3326217) (lf 3326217))) (node (node (lf 103364831715482) (lf 9298167903037351002136) (lf 103364831715482) (lf 103364831715482)) (node (lf 13490512069) (lf 882810539452432392) (lf 13490512069) (lf 13490512069)) (node (lf 7181262891) (lf 828737104401334280) (lf 7181262891) (lf 7181262891)) (node (lf 3162439) (lf 1044946171472969802) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 16643981376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16175079625) (lf 1004403883113906214) (lf 16175079625) (lf 16175079625)) (node (lf 16577880247) (lf 801731996492808212) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171471) (lf 102265520652346) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 8043708257722201391158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331868874) (lf 882808887433527356) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 115457138689183988937637950) (lf 7231952430489609371686) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642887) (lf 9150593946049359642640) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705601592) (lf 8043708269816829296716) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 860261) (lf 7248535644) (lf 860261) (lf 860261)) (node (lf 3490073) (lf 1098979471933538360) (lf 3490073) (lf 3490073))) (node (node (lf 1564833) (lf 7527091322972686172188) (lf 1564833) (lf 1564833)) (node (lf 15638012041) (lf 74774039224328) (lf 15638012041) (lf 15638012041)) (node (lf 7584211047) (lf 9002902895471056437256) (lf 7584211047) (lf 7584211047)) (lf 3490127))) (node (node (node (lf 9740205138888510980100) (lf 963877532305375248) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1974447) (lf 138552156323916) (lf 1974447) (lf 1974447)) (node (lf 12470512453668770955282) (lf 860285396771553322) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130745) (lf 97863783038996) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143082815497) (lf 1117010368419266646) (lf 18143082815497) (lf 18143082815497)) (node (lf 12416639129) (lf 927851479636181056) (lf 12416639129) (lf 12416639129)) (node (lf 12839366271999406604316) (lf 122608700588100) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2105473) (lf 8560181056392919564330) (lf 2105473) (lf 2105473))) (node (node (lf 828750302635278472) (lf 119856968712216) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11953940559313576148996) (lf 8265123242996786741326) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 6936606350433440595976) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 9002920938456868274236) (lf 3162407) (lf 3162407))) (node (node (lf 2214797329) (lf 7600977378459460927516) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478226456770) (lf 1004418175020449804) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129856946281) (lf 909804095509004300) (lf 62129856946281) (lf 62129856946281)) (lf 3277149)))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 112161863598126) (lf 12282355879) (lf 12282355879)) (node (lf 112713499443340) (lf 122608163454996) (lf 112713499443340) (lf 112713499443340)) (node (lf 16443662515) (lf 828739304498331660) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476770955) (lf 11678277678) (lf 11476770955) (lf 11476770955)) (node (lf 958515) (lf 138555109113976) (lf 958515) (lf 958515)) (node (lf 9076798001593970114710) (lf 97862910967858) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 909834881834975252) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 131951059927056) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150619963546) (lf 1117010363385823296) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2105569) (lf 1044943972181205062) (lf 2105569) (lf 2105569)) (node (lf 3219847) (lf 9002956961756329164850) (lf 3219847) (lf 3219847))) (node (node (lf 51129505521685) (lf 8043699234030272217112) (lf 51129505521685) (lf 51129505521685)) (node (lf 8486466157489772093634) (lf 860264503768612872) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257865) (lf 7231889363602151653384) (lf 15638257865) (lf 15638257865)) (node (lf 3408193) (lf 909835982554611782) (lf 3408193) (lf 3408193)))) (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (node (lf 127555698213000) (lf 109963645616186) (lf 127555698213000) (lf 127555698213000)) (node (lf 15101190345) (lf 127556167467028) (lf 15101190345) (lf 15101190345)) (node (lf 16712114405) (lf 909804096717406220) (lf 16712114405) (lf 16712114405))) (node (node (lf 9887797112474236461060) (lf 16107462768) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 65424633258023) (lf 9150593962542034059310) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711753881) (lf 1004413779926663224) (lf 16711753881) (lf 16711753881)) (node (lf 1153060609606975676) (lf 127550328897556) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3691192343) (lf 7896107262643771342864) (lf 3691192343) (lf 3691192343)) (node (lf 138551150198940) (lf 7896134315027861192776) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892547) (lf 122609640112210) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 9002893914660080746552) (lf 3326221) (lf 3326221))) (node (node (lf 270359) (lf 112160655638556) (lf 270359) (lf 270359)) (node (lf 15638012103) (lf 1004411577682149384) (lf 15638012103) (lf 15638012103)) (node (lf 16846250155) (lf 7231970428395444469768) (lf 16846250155) (lf 16846250155)) (node (lf 3293511) (lf 1044950569519480914) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 117661166649416) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1080987069697327304) (lf 1004413778718703654) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 9150697582724241866934) (lf 1098969576328445972) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301723147) (lf 123151745310784) (lf 5301723147) (lf 5301723147)) (node (lf 9076653868811560468630) (lf 9150593966940080570422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 1044957721713770556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 9002857875967457067046) (lf 2105567) (lf 2105567))) (node (node (lf 13745439023113) (lf 7526974227183351070744) (lf 13745439023113) (lf 13745439023113)) (node (lf 565315) (lf 9150548943038434689100) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 134155384815708) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 7305793462074738245692) (lf 3490077) (lf 3490077))) (node (node (lf 1564827) (lf 927827290380304412) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 1099000913752653832) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 9002920909869565952008) (lf 7449731119) (lf 7449731119)) (lf 3227987))) (node (node (node (lf 10268778631) (lf 13087473688) (lf 10268778631) (lf 10268778631)) (node (lf 3959873587) (lf 131955220676686) (lf 3959873587) (lf 3959873587)) (node (lf 8929206034056095482002) (lf 1004411579963850794) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018089) (lf 891813885987192852) (lf 17249018089) (lf 17249018089))) (node (node (lf 1224996691971784712) (lf 83572547584016) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1531963) (lf 1117002666804314176) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 107764958199876) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 7305739413381651562546) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 138548666662936) (lf 6107144219) (lf 6107144219)) (node (lf 15369609413) (lf 9298167932724164952142) (lf 15369609413) (lf 15369609413)) (node (lf 16040911047) (lf 8559919828922833928200) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 1098981670956793916) (lf 3326251) (lf 3326251))) (node (node (lf 6509830161) (lf 8855355975473992138780) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 1044957718492545036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194345) (lf 76973061865484) (lf 16175194345) (lf 16175194345)) (lf 3375457))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 10805780625) (lf 8265105201110486532124) (lf 10805780625) (lf 10805780625)) (node (lf 59929625469003) (lf 1099000914021089292) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990771) (lf 7231871351402665394188) (lf 1990771) (lf 1990771))) (node (node (lf 1138699) (lf 918823944382414872) (lf 1138699) (lf 1138699)) (node (lf 133602945163411) (lf 131955757547606) (lf 133602945163411) (lf 133602945163411)) (node (lf 16376283332) (lf 1098983323848310826) (lf 16376283332) (lf 16376283332)) (node (lf 8389615731) (lf 101162317971476) (lf 8389615731) (lf 8389615731))) (node (node (lf 1187983) (lf 702640711002193936) (lf 1187983) (lf 1187983)) (node (lf 103916399648923) (lf 1008918473160097856) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 1099000917779185732) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 7231970451485188653106) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361547) (lf 8855256894083166552088) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 8855446081551400173658) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 828737101985120264) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359031) (lf 891820485607211076) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 136351119769646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339913230) (lf 108858027065364) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16309182643) (lf 8560136003903971360780) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624369291) (lf 548928) (lf 13624369291) (lf 13624369291)) (node (lf 466965) (lf 1008901980485582894) (lf 466965) (lf 466965)) (node (lf 16711950551) (lf 1098976173398417458) (lf 16711950551) (lf 16711950551)) (node (lf 68727732019293) (lf 108857825738772) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12013723795) (lf 9150404794865009737744) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311931) (lf 1080987063388209216) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 1098987168514957382) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 7231970454783723536440) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569869) (lf 8265069170114444247064) (lf 51131384569869) (lf 51131384569869)) (node (lf 1646665) (lf 122604673466376) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 7305712368694143107080) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3547567) (lf 9003056051943247773766) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 102816082649227) (lf 13422362688) (lf 102816082649227) (lf 102816082649227)) (node (lf 16174932113) (lf 14966161428) (lf 16174932113) (lf 16174932113)) (node (lf 8121147447) (lf 9002956940865608237068) (lf 8121147447) (lf 8121147447))) (node (node (lf 112710479093893) (lf 107214598045750) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802102669491) (lf 1008906378532094006) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278171) (lf 1044936275599810616) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056879) (lf 134148204101652) (lf 1056879) (lf 1056879))) (node (node (lf 10268893331) (lf 9298077826646756917264) (lf 10268893331) (lf 10268893331)) (node (lf 516155) (lf 8855419050058031251528) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 122609640243282) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 909828285973217336) (lf 3522833) (lf 3522833))) (node (node (lf 188431) (lf 131951865233436) (lf 188431) (lf 188431)) (node (lf 15638012101) (lf 105012488011784) (lf 15638012101) (lf 15638012101)) (node (lf 13429788193594314408036) (lf 7453367386077380771848) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260747) (lf 1099005860212736104) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7305658333200028598407) (lf 878285499884830736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040452267) (lf 138551887888456) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069563076752) (lf 1044926379995160614) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 13872528070710259515496) (lf 828760191729549332) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11745222795) (lf 1080973872671359048) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558553) (lf 1116994970222854202) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398229021) (lf 909834889686761540) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056383) (lf 6936804527508742930474) (lf 2056383) (lf 2056383))) (node (node (lf 10330428900450345598996) (lf 95667712540696) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630403) (lf 8855446073854818779212) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1099005860212703327) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 9002893916859104002108) (lf 3522847) (lf 3522847))) (node (node (lf 1564815) (lf 1134992876326354972) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 860285394758287372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 1044909887589253128) (lf 16040943823) (lf 16040943823)) (lf 3473751)))) (node (node (node (node (lf 1138821) (lf 3228003) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 8265123215508996046876) (lf 1400995) (lf 1400995)) (node (lf 51132458639373) (lf 122606955347988) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986896947) (lf 9002812825677532119052) (lf 7986896947) (lf 7986896947))) (node (node (lf 5033271307) (lf 963859940656201752) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376418857106) (lf 136354072559706) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12618104422856248672278) (lf 882803389875388466) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255135803) (lf 909830483788398612) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805715085) (lf 9664200720) (lf 10805715085) (lf 10805715085)) (node (lf 138001394393243) (lf 963883575726948416) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 945864786217418822) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 7305793456577180106802) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698111123) (lf 963853888912883736) (lf 14698111123) (lf 14698111123)) (node (lf 98530627489893313900199942) (lf 9298240000213807661152) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960349040712) (lf 909801896485748744) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359035) (lf 909834884116725828) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73733) (lf 3441009) (lf 73733) (lf 73733)) (node (lf 12416508041) (lf 112162400469046) (lf 12416508041) (lf 12416508041)) (node (lf 16040714439) (lf 122609103093780) (lf 16040714439) (lf 16040714439)) (node (lf 8389599349) (lf 7453367388276404027404) (lf 8389599349) (lf 8389599349))) (node (node (lf 42332338626565) (lf 13691543628) (lf 42332338626565) (lf 42332338626565)) (node (lf 958525) (lf 7527172397661583638574) (lf 958525) (lf 958525)) (node (lf 1843401) (lf 860290895269298232) (lf 1843401) (lf 1843401)) (node (lf 114852675792889672658419804) (lf 111056849027092) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161436819) (lf 963849490866372624) (lf 14161436819) (lf 14161436819)) (node (lf 4362575901) (lf 7600977402648716738632) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 122609103241290) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 846777892263657528) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638221) (lf 9298140881439586730008) (lf 103914654638221) (lf 103914654638221)) (node (lf 57729259970569) (lf 860285394489851912) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 7231952413996934955016) (lf 7315742763) (lf 7315742763)) (node (lf 3260741) (lf 1044946171204436042) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 1053944579064422562) (lf 14630469696) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16175079629) (lf 1004396186532397094) (lf 16175079629) (lf 16175079629)) (node (lf 16712130791) (lf 1044912086612508684) (lf 16712130791) (lf 16712130791))) (node (node (lf 918820095555379338) (lf 1080963977066709046) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135801968418983) (lf 7527172402059630149686) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 122607895412792) (lf 138003407855819) (lf 138003407855819)) (node (lf 974959) (lf 7231925408891845099558) (lf 974959) (lf 974959))) (node (node (lf 12282159251) (lf 9298122862643030704144) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 9298167929425630068808) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 127556167467100) (lf 7315726437) (lf 7315726437)) (node (lf 3375385) (lf 9002956965054864048184) (lf 3375385) (lf 3375385))) (node (node (lf 1319067) (lf 7527055294175667142684) (lf 1319067) (lf 1319067)) (node (lf 128106595131529) (lf 1044909887320743944) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788193594314358860) (lf 7453376393276635529224) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3408207))) (node (node (node (lf 13745036271621) (lf 900809545336029200) (lf 13745036271621) (lf 13745036271621)) (node (lf 131403384971407) (lf 123158993305676) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512453668972421186) (lf 1098983323579875366) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13872528070710125199416) (lf 909824986230177812) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 7600842263877932630150) (lf 981902379597906006) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120705081) (lf 9150593969139103825978) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 1004418178778546244) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 9002857878166480322602) (lf 1958111) (lf 1958111))) (node (node (lf 10805780617) (lf 112160387203096) (lf 10805780617) (lf 10805780617)) (node (lf 11953940561512800755778) (lf 8265105228598277226574) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047274567) (lf 630578715964833800) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 909830484996472892) (lf 3260709) (lf 3260709))) (node (node (lf 2214830097) (lf 8043681221830785957916) (lf 2214830097) (lf 2214830097)) (node (lf 120410282221707) (lf 891817738975625228) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040714415) (lf 828739301008375820) (lf 16040714415) (lf 16040714415)) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1138823) (lf 1138823)) (node (lf 30239724199943) (lf 100067235512366) (lf 30239724199943) (lf 30239724199943)) (node (lf 13758980237) (lf 101161445556244) (lf 13758980237) (lf 13758980237)) (node (lf 111830139851395719213236274) (lf 7453313345080875483148) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5033517067) (lf 1080953530968047640) (lf 5033517067) (lf 5033517067)) (node (lf 7852204083) (lf 138553498501216) (lf 7852204083) (lf 7852204083)) (node (lf 14430036119) (lf 909832140035276850) (lf 14430036119) (lf 14430036119)) (node (lf 16980598971) (lf 103361341259796) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 117657408552976) (lf 1204243) (lf 1204243)) (node (lf 7010609527555859234970) (lf 1135020364117164096) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695200) (lf 108858027245638) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1157563659344281824) (lf 8560181060790966075442) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1286173) (lf 7527172385566955733016) (lf 1286173) (lf 1286173)) (node (lf 127007486189767) (lf 107764958093380) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803303) (lf 1098953083653881864) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522875) (lf 1044942872938086468) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3539313) (lf 4630618117) (lf 4630618117)) (node (lf 1908921) (lf 136351656640566) (lf 1908921) (lf 1908921)) (node (lf 15101190349) (lf 12818546708) (lf 15101190349) (lf 15101190349)) (node (lf 16980549875) (lf 9002893890470824935436) (lf 16980549875) (lf 16980549875))) (node (node (lf 9887797105876965343236) (lf 15033720928) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772796967) (lf 8265060175009817395246) (lf 31339772796967) (lf 31339772796967)) (node (lf 1646745) (lf 891813887665029176) (lf 1646745) (lf 1646745)) (node (lf 139105067245757) (lf 115454895603732) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1677893637) (lf 1116971880478670864) (lf 1677893637) (lf 1677893637)) (node (lf 139100906021021) (lf 8855355999663247949896) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876131) (lf 1098989372571549770) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 882806688208945208) (lf 3178765) (lf 3178765))) (node (node (lf 846764701413228684) (lf 102265050841116) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 128106595147973) (lf 882780300131205128) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 8560117987306438590472) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 9003056054142271029322) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 16912449600) (lf 1433647) (lf 1433647)) (node (lf 15101141137) (lf 882796792805621798) (lf 15101141137) (lf 15101141137)) (node (lf 16577781975) (lf 828753594659684372) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973579) (lf 109962102112320) (lf 1140973579) (lf 1140973579)) (node (lf 9076653869361651925158) (lf 8855401025763917086774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999919527894007962) (lf 1004410481660166204) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105595) (lf 9002839861568947552294) (lf 2105595) (lf 2105595))) (node (node (lf 14429905047) (lf 9298167898639304491024) (lf 14429905047) (lf 14429905047)) (node (lf 96718788228421268288241696) (lf 8265069198701746569292) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 14966161500) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 1044936275868319800) (lf 3522841) (lf 3522841))) (node (node (lf 1826977) (lf 9150404801462079504412) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 122604674187272) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 909801897694150664) (lf 7584211023) (lf 7584211023)) (lf 3539279))) (node (node (node (lf 9740205143286557491204) (lf 1080953530431176720) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1974417) (lf 117661569302606) (lf 1974417) (lf 1974417)) (node (lf 14698602707) (lf 882810541734133802) (lf 14698602707) (lf 14698602707)) (node (lf 17249018101) (lf 1098976173398310932) (lf 17249018101) (lf 17249018101))) (node (node (lf 10035172900632860393480) (lf 1080987066810892384) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711622839) (lf 981894675969933376) (lf 16711622839) (lf 16711622839)) (node (lf 12839492374438441861148) (lf 1044942878508122180) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067577) (lf 8560199070791429079082) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269787) (lf 123155503644696) (lf 1269787) (lf 1269787)) (node (lf 11953940561512599404548) (lf 9298140911126400680014) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 7231754255613330292744) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 9002956967253887303740) (lf 3309863) (lf 3309863))) (node (node (lf 4362346521) (lf 7896125283639350624284) (lf 4362346521) (lf 4362346521)) (node (lf 8043708269824413548682) (lf 76972190040076) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 70926084186217) (lf 945832893064839180) (lf 70926084186217) (lf 70926084186217)) (lf 3293533)))) (node (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (node (lf 11745419399) (lf 113261375242286) (lf 11745419399) (lf 11745419399)) (node (lf 1695823) (lf 107764957872148) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 9002839847275296391180) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624254603) (lf 12215148598) (lf 13624254603) (lf 13624254603)) (node (lf 7852154901) (lf 7379517380278345973806) (lf 7852154901) (lf 7852154901)) (node (lf 1843415) (lf 122607492628530) (lf 1843415) (lf 1843415)) (node (lf 16846250171) (lf 107758314094612) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570224147) (lf 136349106503696) (lf 5570224147) (lf 5570224147)) (node (lf 9224227823600260169882) (lf 1135024762163740736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843361) (lf 1044957722384859206) (lf 1843361) (lf 1843361)) (node (lf 3227907) (lf 97863783383090) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521677) (lf 8265060162915189489688) (lf 51129505521677) (lf 51129505521677)) (node (lf 7896134315035445444742) (lf 630578720997998600) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175145189) (lf 7305676339897124077576) (lf 16175145189) (lf 16175145189)) (node (lf 3440961) (lf 8560199086184591867974) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 112162668904506) (lf 1400875) (lf 1400875)) (node (lf 16174932169) (lf 127550328922132) (lf 16174932169) (lf 16174932169)) (node (lf 16980549861) (lf 8560199054298754662412) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321394720907) (lf 16644333688) (lf 86321394720907) (lf 86321394720907)) (node (lf 93696104730989123407855638) (lf 9298167915131978907694) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867253129368) (lf 945860937456959544) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 140754468946108) (lf 7248510996) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 5838675991) (lf 7896125277042280857616) (lf 5838675991) (lf 5838675991)) (node (lf 138551150198940) (lf 8265069196502723313736) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892515) (lf 1044950575089516626) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 891813887463702584) (lf 3375377) (lf 3375377))) (node (node (lf 270351) (lf 113260167282716) (lf 270351) (lf 270351)) (node (lf 13490512009) (lf 909832137216704520) (lf 13490512009) (lf 13490512009)) (node (lf 15772246187) (lf 7305757404690416893960) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 1098993765584830546) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 119860189937736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1008919579920498832) (lf 945847187588923430) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2039929) (lf 801734195516096532) (lf 2039929) (lf 2039929))) (node (node (lf 5301723143) (lf 131952334995520) (lf 5301723143) (lf 5301723143)) (node (lf 1515577) (lf 9150666024534118629430) (lf 1515577) (lf 1515577)) (node (lf 53332555817037) (lf 1098983325056270396) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105535) (lf 7305793449980110340134) (lf 2105535) (lf 2105535))) (node (node (lf 31337759301653) (lf 8043483061248158040088) (lf 31337759301653) (lf 31337759301653)) (node (lf 581699) (lf 9298122895628379537484) (lf 581699) (lf 581699)) (node (lf 958565) (lf 127556167499880) (lf 958565) (lf 958565)) (node (lf 3359007) (lf 7453367414664683094076) (lf 3359007) (lf 3359007))) (node (node (lf 1826971) (lf 963856087936139292) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385855918146) (lf 105012755857420) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194347) (lf 8560235080896750436360) (lf 16175194347) (lf 16175194347)) (lf 3277139))) (node (node (node (lf 10268778629) (lf 878301993096364056) (lf 10268778629) (lf 10268778629)) (node (lf 7718002739) (lf 136353267253326) (lf 7718002739) (lf 7718002739)) (node (lf 1728709) (lf 93464864456746) (lf 1728709) (lf 1728709)) (node (lf 17249018041) (lf 909828284765110292) (lf 17249018041) (lf 17249018041))) (node (node (lf 1224996691971768328) (lf 684626312492679184) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 67623924949035) (lf 1135017065582231616) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 107759388057668) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 828760194145517618) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644179) (lf 783709902341521432) (lf 3959644179) (lf 3959644179)) (node (lf 13758931077) (lf 8265123247394833252438) (lf 13758931077) (lf 13758931077)) (node (lf 16040911015) (lf 630578721870413832) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 1044938474891575356) (lf 3359023) (lf 3359023))) (node (node (lf 6510092321) (lf 9150503880653881835548) (lf 6510092321) (lf 6510092321)) (node (lf 1679437) (lf 76973062479884) (lf 1679437) (lf 1679437)) (node (lf 1974511) (lf 1098955282677137420) (lf 1974511) (lf 1974511)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p28183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd20c1c83d03051fce41e87f28f8b20f43e24739907a1ce23b3c84b0ecd1c6642587188fb3212c3ec46d590ba1b5241cc8610da9205642c86d49027217c36a481190b61b52407c8550da9185e41c86168a5b2044296480d901e14b2405c80d0a591d9e405852c8ecb20542964763902614b20e6c76503991d863b181cc8ebf1d9c0e647598ec20732394c75f0399060e3ac818280171ca400547258e4a002a390c72100151c7e38f800a8e331c6400550ab88520ff2180c34706010c0e1a38302891f140c24744918a061242213c505084d0f861b083e087cb0d841f243df86c20f7a23ac36308e9145e27f85168a2713fc289451589fe145284dc1ff213542561a690949ff314247fc507f869a41fa83cc0c520f114660fe8518a0671c24819504986d24122825c3692095414e3139052a06f0da481b5031868e40c281ec369207940a61af90289fff0d947ff427186a209c2219c50d08650936107824c84a3083c128424f841e093a1c2c3650709135628484d487fb0da41fe43f786d20fda1fac36907e90b5e1a782d685b70d3c16d42dd869e0b7218fc34d063d0c661a68318862f0d3418b4227841a089a129c20f04a50a261088288851b0844146447d86d611f21d1c36707451276285849c85ab0d3c16a42d9869e0b62148c21105210a2e108828a851f08441474255841e09521d2c36707490e861b383a0873b0d9c1ce439f86ce0e7a1fcc36907f10fee1b483fa89bb142426e44d98a12136226bc50909ad136e28484da9fb70da47ed509d86ce4272839c20f20e506ee10881baa0130d3c8044fe980863fa2854c5630c81429e400875190861d42852c03b06e9428e29d8640a1431e2c3f4c8070fd11e264218788a13f160c2bd8682a13b01942c283a481cf03ac073802686eb0d741ba509b89fe1c2428b509983fe422284bc20702e9425634b83188a3713fc28d45df8bc2177c2a55093869e052c16a5091900221064218840a11f423c84881a5034e35ba848cd91034235ea847cd891aea068c6e0508d88061044721508b8db21b8435d508989fe1c2428b903506b10c6e1a6831aa10f073c0ec81748efb1e643be508583ae07940ba5083a10208040ec81b48aff160c2bf86f2a10308040ba507f8d2e0c6a816c70d205941f640d87338ff61cca7f7c5fb0eff3fbc3bf507b81b2098283cc203066e41d218ec34d063941de1a68697063941d60c481b6a0e716fc0548252a0d71bdc31786b29c9741ac71a4e418aa616422f4c5ed0bd2152a71ac08d048938be7178e351c62100c7254e359c5e39042008e34a0e30ebc2a983749fdb02342058fec9c83101c7174e3d88560ff2717ce411c7a1034717506b8ef21cda7f6c3610b6a3fb48354f95881210147ca506f806e0dda836c34d0c36187418c506b812e09121bbc55906ed1ec63fd87b08e971fec3a550698f661d363cc874ca0cf10342078d7ea0cb17641a580d904bd418e37e83568a3313fc3828518a0c31de43b4505fa07e1c2c379505d86ce143428583a4a0b709c405180ed07f1416604b8242a0af29bc2e18a96a0ab157c2ad8f9aa0a704bc23e42bf86920afa828c72d0f5540ce1a29032a09f00c41b9504d86ce017c07683a4850f009c7f1828705b1412e04f83f6a093062c0c383f6a08f142c7f28027030a07a2822c8570efd410e3ff875b90a21d6a820cfef0f9940fe34986910a95034e2718a6c819f033c00780d2a07b027c1fc503b8d2a1afa81cc5d90bf540de04f83faa06b1e8c402c807100940ce0ff835aa0631a3c0c08300a05f0d3434f902d8bbe1bca815c509069a1a8437941bb8c4e04bc14641b98372073c0dd50298ae6014c1c9502780ea21363b5872d909a1cb2812c1110199408e3d48374a0431a5c379501f8e1a1aea80ec8230ed91d3e3f188570e9d406e35584130b99406638d87a886df0d741b750178b5a1722807c03f201d40561ae8376a02716bc2e4501180ae01540068109061607a2807c10d019940363d68823907a208a084c1af02120322393c7b10e4e402e3b88212a013196c0ab82d88f871f0c42587a8a00f04442305005834602ea801c7c310961da23a4c82b0e9140063e1884b0e6d3ffe02183849ffb1d5440388469ff70d2409e8647058219b43c38857107d3fe634a84d89fef02740644ff38ce619f437945cf86d23fca2e5c5cf0a46172a7fac5ad080e17327f9c5bf01520fe2361c50d0bde10ca360c6c10dae1b0a3dec7fb0f793fc636a85fb10aa3fbe42b882c8f6b212c3e1471b8e361ed23bcc84b0ef11f7e00185af048505360a681e88e471c8c3ef48198ade0e4238ec71d10313fa62b28fe88f6f1c743db4fed87c61f243bd4feb8df217ea7f4c365078e106c1c247c98e4e1f223bac84b0ee93f9e401874390661d0a7f2c15102aa009a7f1c153029e009a7f0c149028e009a7efc695031613624cac0d901f90d661a28358931326244ca82f105ca26024cac98915960b8c4ca498985de0b8417689889fbb07440ec81b69fb7061c0c583fa9fb33f647a584111e693f6620584051e753f5e2088f5e9fab3f54714840f1ef53f56208840d1c493f4e106853b050a089a7e8cfd11f9f3f3c15482931e193f461508fd09f9f3f3c7e8c2af05323c127e7cef9053a3cc27e6c05d00c207a21b8c35d06e13f2e0178039006a35ba7e4c1ff06ad) (ReplayFast.packedGroup 6 0x2ea8e8c10d01090cb61968a3aa39f044c042412f869a0d3c0978627052147361e791cb80820e121e5c56507963ffa8e4c8230b8d314662880b6a38f180c13c51c5869a0d448de51c38c3a0a2a8e0c08d017531be2d78e3498a31ce43b64c0998de314414d8c08a37f19ec17d51bd813a09328ddc65f05f546e61d6856f009e0e4a8dbc4850d05462e01e918aa36b15e41d14c6f869a0d3c145861d18120acc63751b39fce449a8d8c5d90bf146be1988832a35b0d1c346880ea3571e1c3cd51a98e0e43760fd90dca34f00f48d2c72706dd44663129118a347159c7ff51a18c6e18fc2f4501b81c2446a357d01b0d5d467e026803100ee41441b8519d83f2466e0b387511002146a8ccc1950d4213628cbd0bd06b546563468300a327196416e51918df6138428b512f8e121f34897518f8e12449a8c6c1fd2265205609f8645091d1e4e3c487928f231e4440a47658ee61d928c5c56106e946262eb85f8a30f415c549504383e605f42719042a2ff0bac8bf42c185d604f432382c0a30b19148c08847100a1fa428d81bd091d460e0ab849c92cb13844b251818c8a19a2519c13d027e28ca8bfc13d22e93ec671788511f1610447d8517d825a04a40f4517b8b862a72508c4eb09da137c508517992fa170c4bc51779faa3d828bac701214f07e4853517389d20f928b8c1f706621bf417683568d6b1bf434584e50d6945be1a6818903d144ae0c4831c9fa701c489542cd9fa60b328b6c21d04e1136e0a284daa2d7169c11e5129866e44a285ac1ff216945a60c4907e924f0b844935075840a41d21f7c3ef032a435c18e51679fce03ea3c5c1450c9607343c582bea2cb1c8c23a47618ec203ea8b1c1fd21ea03f28b0c03f019145568aa818f0511457e026821aa2bb01c40b4515583764554145515b8b7a094a8acc13503da06a2884c1f32211455e0b487550f15455631284d8a2a7053c16a51518fa6200a8a7c1850365453613e9030a297051428183470c9609f415f878d1071440623e848689b7192c15f43ef87de064c26d47d1a2021f428a4c75f0fad451e82780fca28b1cf43d9477b848a0134392877aa2870b8c87e51418e3a1eaa80dd01b0a2d44fe3a8913d8f3e0d6a89dc5810745435e128824d0b7e435a89cc7e5100144368868424a26f42f481941ab86b206ac89ac75d0f4544ce06d80faa1f343e41ba51318fc644be3fe851aa08f030c823512d830a061c013512b827a05a20dbc18b036d0b36166828ca08307a416682708ec31d0c3b047eda08210923e7c7ed0f9d44a60c49076a24f07f428d51258db21b8435f51238b9a448639e8828a23f1c3c88746538ca61bca88ec3d92237177421251198c421bca88bc5dd04bd445638e876aa2273f6c2195111806e02ea887c6970d7d433e19990cea21b413c07d510b81b203ea884c4ef220f1bec28b5089866642220a6c50b02991ad61ac86b5220b20ec3ce51038d2a4332880c7e5092143fe03880fca0df41bc2fc50fd83fa01c4853c51b214e05a286dc5d921b5208638e8820a1b71c1c86d50fb8ea21d0287cc7730f6543de03880ff21eb3f9c28d5065a0ca43ce822873ea1e307840ba50ef8d1e0f6426650ed9fc60b6a875c0e1084d42260f884ef211143a61c490e78c9643960a28490a1c7052c16c50e181b6109c1d685faa1bf036486ec359217a03ea86dd0c321b341c42fc48538b861be4278817d0d160f6435a88530999435e0ca84daa17f41143c790bf04bd435631b86baa1a7052c16d50d1827e05a2867c6fd06b143360c584daa19716141d148538f82214a864d01d0b99431e10081b2a18b065435084daa18707c4860c70706b142fe3668302a17b1d143d150bb83fe42e63848359216f1e8c402851aa16b1c241ac50b38c7e1aea858c74301f942be41885faa08706ac8218516a15b1a5426d507b8bae0e2421350718f4a20da837d0590a35418e3aa87a2a0b7145c82cc8051069413e3e6873ea05b177413050238e461eba80dc83b0ffd40467f380fc9ff7015402b81e89f931c943b14f95839a204a71ec0db01f921860978627051d217e2ae902290bb0da471e4287869e0a1a42dc017202121661b4905a90af0bac7fd48558aae406a428c40b1f29213e208906e909700c483848438d2640b241ec34b20f520ce1a2906286ef0d741bb481986ba413a403c5b520b11fee1af8818821300fc084435b868a0d6a12fc34b04bd0f9e1b083e68fdf07ec4ca438d86be0e321c9c35f07250b061a482c084c30d2c130425d869609721f1c36107c50b0e1a482c28f4f0d147e44357868a0d5a1aac34506a90d4e1a2835286e70d741b9447386c611ca1c7c35f071d0e461af8390872b0d7c1ca446f86c611ba238c36308e1133628084cc884b1414212475f8f4e1d7a3d2c7a70f491e5e3d387968f1b1e9c3c647858f4e1e123abc7a70ead1d1e3d38746839b201c0e6475d900e1d723eac8070fa91f0640387ee8e8b201c3a24799900e1f023aac8070ea9002e3cc800a8ee71e643b9473d8f321cf239ac7990e691c963fd87248fef1fec3fb473b8ff61cea418c83310611f4e41987d28f0320cc3c046179086185a3f2c8430fc920ee428884e8fdb21443f6479190a21e42407c857101d1ca642b87288fc7215c3f147cd90ae1f323c7c8570f1d1e1e42b8786905720ac41d47f59056)) (q (ReplayFast.packedGroup 6 0x16b404782130ed21dc43b687b50e762efe4118bbe976b34fc6044baf8b5e2152550cc091a7e2a825cbc4c307c92a864cd8baf18112a7e80e85c89337079c5cb841b13362e5c5da87650aaa079c1ff8c0923c210541098a9f0ed21dc43b68bef1a1234543da873b10462a825dfc3e501762e762748ff4953f3024115899b176a1d942aa8213153e2efc5ce4a9f976a1d942aa82130ed61c743b887330ade0eb4027858f0be62a7c03a4bbf8eda208c3b8873b0ed21ed40f38b97082a2ed43b2855507fe2f1c5df8aa19fea16b48b94a9f81e20d4413c499b972e2ed43b28555181247841a783511a4215bc1158bd3075a013c4cd82130e361dc43b583910e661c7403a85910b1e1bfc2eb8d0f078a08a454f8aa105d2332a5cbcc99176a1d942aa8c0923c20d0c641806904261da43b8876b0e361ccc3d8871d1a362e5c6708be923d647941af856f1a0631dc1c980750b2207d409f871901e60484092875f0fd62052641cbb50eca15541098bb50eca15540f383ff181247843b887b1190633446044c99976a302464c8cd10eca30248f08ce10ade2e5c056855503ce0ffc1a183ad009e084c3b487710e361ed439983930722340c03a81f5027e036c20b8cfd19ce33c43b085ad099602541f24c99976a1d942aa82130eca15540f383ff181247843b887b1190732fc1b94bb5981208ac0178035007a079c5da841b17391d96604822b19322f34698876519ee346c3d9877319051d963b2841b03cd34c664c855b1abd1d9664c87651abd346e01781e707fe346a3b2cc9917f62f3401781e707fe156c8fa87651a62023c7f787690ee21db43da873b10460f9405d85cd09d2353a68dcd1b06e53fbe2ad8c83805e084a3b2cc9923ea2fec2ad8bcd005e079c1ff87651906084c04687690ee21db43bc873b1046090c05b85c90b9a176437c8fef107947d62d785ad19061d9469851ed8ade163a8f5cbb5009e33828f2cbb5075a338268dcc99181247841d783ab1a3515362d6854ca3770b9c48641e7981208b40f351b18cf2169a63bc08d011e31dc3b28ce6a34b00c41ba905100e915362f985c883cf15340f385550ac233da0f3c54d03ce3022886c13f23023ff67fe81669a1f46c43bf883c9a07013c03b4ca18a821902644c15b2375079e0f38d3f053a0aa41148c8883cf079c65091e11a1e340c69f8ca5007a084c3098baf84562eba87cc613042534fe1a6834f06a20a2c144853b0032089a681c34d069e340c8e18c8c9a1f0d341a78c932386349265fc3a9075e32fa650c34d069e35948e18ca083cf079c67b8d5f04562f348f08d1b075600f410987710f6220642068d4e9777023405b41e783ce2eec668c22b17692eee01e91e104562eec1d48c10997f08ac5dd41e7a3c2079c65f8ce0998b100c8d24cbf875e31d601e8c11a1f2084a309c031075a1dc43d888190822100c60841e78ade0eb4027835f23c21bc40f38343005e31d45cb8cfd0426184c3b8876b18ee1ccc38e876500ea163c21980f10be632a623184af08c131d6017835f0e4e212a608c56f075a013c3b487710ed61c6c399871d0ff601dc03a858f03ea036c2fa910c933700bc2b783ad009e0d3c395881700ee16440ad82f10cbe0bec6654765869a0d4412ac5bf01520952309c56f009e16bc10987690ee21dac38d87670e661c743fd83930c2a184c30780770b1e16442eb88150dfe1fa4409454d981247844cd854d0aca159c1a8834f0a5e089c02c834d0a62005c2998019052232fc608876519260a746924c119aca0a746504765869a0d4412a8765190e0a7463a47658ade0d7c0178c11195235ac23f85af1a92084c30a876498230a741598c10997f2f6414e8bae996b16bc3b34c99845a302261ec00d0709266e4cd83c5070a01042428ba305662f6260ac5b507c52cbe4d08aeb982a2b4a4cdc3c513352b3e29c83f89337266c61e8c0923c20d3437881e7068607540ee834f06a23ffc1c2800d001e004423f91e5044e06cc29c853b0af60fec148843323d6326465a8af315d62abc5678b3313d22cbc0a2818103e2177407091e90f06098264cc1d503ba06cc68a8d0f1932130c4fc4cb587120eb45aa8d3f0986353a4cdcc3d181247840ea81dd133612dc7ff91e5094a12cc0d98b5916622d6c11689f71932138c8f64c1585ce0bac585499b987a30248f081e3069e1bb423f8485093a2c0c568899b05ce08b41148c1499332fbc64c8c24982b331465f8c15196a33441d6856f023a013c30491f4987b302461e83c5070947d61c9847323e71c8c3dd484d909a084a8f4c50501c2073261ed1e1069a0d3c1a8800d001e0044014804100860dec11385390a7615ac2bd829123d230f4612829b192532660d18d14987b326461e8ba30aaa0eb402782130ed21dc43b5871b0e661c741c880750b1e47c620f80f10be6118264cc34d069e0a4464c829b175d32661a6834f052247941fd91eb0812023c64c91ed875a353a64cc04f06be0d341a7829123da1c6c38c8393023a046c244847d193147be2af8d64a3db1da4109829b0aaa32828f5cc2b0536325a8f4cbdf05362f9a8f3c7250ee1479637381dd23c711fc26c51e1869e0d448efc58500ca089a8b9c08f22e602ea8eec0170195476e04787710e7602ea8ecc4290b9d0e362b7838ca3af016c1d151d5812e16d41f251d3811e) (ReplayFast.packedGroup 6 0x130c5cb87cb0f8e1ed43be8723103e0494609848b181e153c7fa86a50d5a3074182833c891700cc2a78c6f1fea0bf435286ad067a3072019cc41091600cc24681d703be14240d989c2891712342458bfc8067209c67d848d17fa00dc01984811a86354c6208a030986068c6999229190a358c292d1c1228a0dda246c0330a1214342408d431aa6123456a84c3242912360198c41091a141c285815b0a4a0e9c25f867b1992058c5e88b9b807e474256ac03318821234283850b02b614941d384bf0cf633240b18bd11946079437585090a1a016c02c8d1f05b60e241718ad48a4b00cc6a984811a8648ac69984c3245634cc4138cfb0066310401d8d5314060dc43d487d90f6a1234651813f0902350c08e835d1736141c27e850908ea14ac306923701ba0f9404a85251a3e12441dd87eb168a07e43af522b8a1214349154525806612046a1882719f6310401d8d5314060dc43d487d9023a11d41ae87b3194648dc1c5800b0c221494295848d173613f404a8d630e431eb441187af0fea1c8427a84f303da1aa4210472183f21c842105237806612046a1882719f6310401d8d5314060dc43d487d9023a11d429587b50a1214345aa83df082e34ca651c5090a1a328c90ad22b1a65484e3338d6990822042651c82719f600cc6208d530902350c08e84c308e233746b14a03904e33ec1ff84012429209e24280328e431c1437d85c4806700cc1ff85090a1a484c5fe904b1a66358c2038d528067328c67d803300db106c283850d078a044422f4033994633ec6b4806d2466347c5fe850b03ae077c284850d079a11fc6a98d43188206cc0d180331a66130c5018a05071227ba019cc4108fe350c6a98069006648a46428d630b5e209a036cca319f601b46998d5317fa075c0ef8c410366068c285850d082a0f144fa89f7243e27a41c48d1e80db2ff45e8802b194633ec6b4848d03ae077c2848361011e354c1e2847f1a8631040d98609098604740d189ef08ea01b439187209947328c234836d090d4596848866c994735a428585091a860dac8298ca3053e31023acc7e50eb112362468c4099bb100c2d687dd0e461f143d783e500060dda246d16519f6354c91b8d43091a34cc2618d63080616b401d811d06ee1ea43d987b50fb21d341f281250272025c6518197034a321490e8cdca46f142c284836b20a6328c14d8c40a0bb016c82e5165890a35a423f8d430c12123469992371aa631043e384c3023a459291bc47f1a8612146b4848d1a66358c2d686e50dba14246a986bb080e130c5cb86ab17fa106c5b252358b5a101c26183dea467142c286805b07720e7a918c3c9239512362468c40a45f142c284850d07ee0fd400f922d8a8211f2246c50b0a120da42468d4320a60a6c651448d8a1214342468bfd2457105c825448d891a3102914c5090a1a489e05485bf07f9489630e828e891b358c245848d19f612146b480ad0dca1b740eb81df1aa606cc35d84130d561054500448d806604741b19069109d122e0d18d5288431234245842308423e5206fc0170191037606e80df0e31488e182833aa443142c2849206a43f142c284850d073a0e7c29c801707f948761828338a437138c4ce49b5807a1c9a4d7c40f2029257e4af89b5135a13bc4d749b589c613a44da5215a42a34ca90cc08108bd445e0709116a42f0f0c9025069a0d204e290ac5090a1a412c5fe84111ac5484e6b184131aa5484638385d703f6483e857835aa41b41642fd47918d1e1e448a6520b8e0e0d52857d0af0f41482688286b2a40f0dac829520580b60e7a901c645027e1c0c179835b0f3e1d443f2884102d212441d6866c863b1a840ca831c978f16b42ac8bc6a19713ac33490910a2d259603290ca92bf257c4b28960a0431c34810520185ea0b6a8ffd1410b1d47f60298218972f023c2048b96a3f70a741598d84a3f31da410951f78a5611d2805c73b201547ce2bc83a0a3e3150412951eb860a41ca413c609023a068c42a881f104e20943ec874b0fee20ac2398139027e155c304811d03461aac09c84fb0c620aac8ba51e5a3e611ba8f0c69509a945ce2aa8212a2bf16fc1fd50f98b5a102c1f1812323e21722091c08f081602da045c3630246022c38c507582e205b40f4500d85fa0a4269fc305051d0f8e04785ad07c534c62b783ad009e0e42690c57122bd346e2b783ad0b210f8e20583e29a2b10441b94d0f8cb6460a684c5310a5e10a41d08cfd802e0fe260fc33720e92ed601a802f1aed04be60f812f176933c63818357194b21243344bb5976a310c14d8ca4976b158401e8bb50e4d32363b98cf6976b2ed414d8cf0983f04bc646829b183d06ae0f881aa99cf04440674125824a339a67bc561007a084a678c561007a326c20687278e4e4052673c61508e9338620185ad0b9921263d2884899a320ac4124ccb8e0619a44248cbf8f4a0d6a64cc70306b5325e1998a44992710341bb4c838dce1b7c35d4c7788521182604c77504312fbe008801f01992fa601f808517cf005c0664bd38022007c0654bc7a02a40342e44bb59886103461b4aa18af21d924cdc34d069e470a3b2c6030b4d04be097834d069e0a2c30e848683cf079c550802f13361d942aa8c0923c22ed46498ca521f232320f3caa1005e266c3b2855503ce0ffc20d8415176a32945f38c971936))) (q (q (ReplayFast.packedGroup 6 0x48a467585ad0ece181c30a8c910a562fb43328cf48a5714ac1568cd68a570274182828b043a0932293d1810fc620fa239c7012085108602583a90aa61624092803b182106762c4812518ca012c2b68c59075200f42a983750f661cf43d487d90f6a149c6308473172a1424286819d084231741fb904b010e31b45f284132009108628384fd0a121434261840108e22d8423a8b55166614ac30884b7096a0f944ce8b63012a07e43808420833b012c2b68c59075200f42a983750f5a208c3d9874d0f521f643da852718c211cc5ca84fd07fe1d5c62e84c308e211d4295861107ca0f7c04a8c6d0e4204e40ce84210bee1aa42e247578a4e31842b68c59007a012c1d4855306ea1ea43da87d90f661cf491583ff08e62f940d1866518ba48a48e08c4e8ccb130c8fb8b968adb149c630804903ae077c2428c7318ca1544304806d17ca06cc0d1856d082a317463685ad0f9115b66328c730dca1b7463686bb08261aac500452993ea0de44f545278a1614241b5905318a6120414f8c7288e7142c284811d023631849038c5284ff007c00880c882bb0acc153815d18e608bc669415d854e121462c822f196504ce3de877080971624025812481af1dcc8b9404b80961d5c15982a70536280c33280d724422d041b1822902661dc43d8884b090a3162099c04b0eae0246017917280972f443b140498b1215ac2b8856f00921d5c82e81250ae215bc024875718b60a9c117866480931624092856f0ae202445018ba715aa0ebc0188b990ada148429384fd053e0dd43d487b30fb21d3439a80d724422d04024811d08e604e423a817d009501262b8856f0122280c14f80d724422d045d38ad5075e00c429083750f521f64293813308ea05842b78571174e2b540488a03026601245cc815d09fa15b429383af006214841ba87a90fb20a7c06b9221168211cc24887eb0ebe131c41340d78a1614345c94049875e00c429083750f5214a4024871901ae4692048c56f0ae22e9c56a83af00622e642b685210a4e14a428584fd0a1a328c2408375104e2d043d4811d0fb211cc23a84c3098e3104914875902c2057424887eb0ebe012438c809104fd1d662b8856f09022d044138527194604745d38ad5075e00c429083750f521f6423a84c708e61ecc39a874d173215b427e8139009701ec03b81ef009601243ac8490974f1624092856f0ae20acc2428a029733142c2868b99213a2e525c9cc95213a314a5a0c50b0a1a318484e8d1294f3162409247638456316a3abc50b0a1a2ef484e8baa8ccb142c2868cb9213a3152330c09d04a116ce285850d2409108e39a87be824b311c0288be30cca00cc0288be3084604940368c228847108c3308c4d0b6600cc651855506c21d8c3d88757184600f420183728eaf01440368be28cc300cc3ab8660884716b42d78423185d1d5e09287568cc301445f180330cc21d5e2428c228dab14242868419209519863308665a45630ba331c09d204919862aa803d1989183608884628b67142c28486090c1630d49038c128b63153c65a4511851a0c7a236c2ed08d7059c8318356872304447fb438ba282390213fcc7d213a313a090c6ab0c6101466238511011a048401a80330aaa16bc651827f186a01441d38125243e308c61484150716104c61d40518a1a142c1eb8b93194630d42358c0d213a30a4046803509fa0d8c2d7855504261da43b587790e361d9c38e82430c2218342c785f50bee1b543c087d304c2406c028839088d70d8c2d7808d006a155428584fd0a12143410987690ed61de43b3871d04861844306858f04b2096c2fb86d50fa6446c53c846b14ed09fe288812100660da4285850920a648bc60983ff04fe1054611427f994600d42aa835d04fe0dcc092c125075230a213fc5af0f521de43b3827f18dd0e2e1b1850b0a1214345368a6914d611b41c5846b1f9114460908423a452303a0cfc279045209c20a1c3af103105060ff870906b640d484d41258a1614341d383af073e016c5d341218066142c27e850d024a30ec6178b93189a0d8404784090aa232146118037135e1ea43d987ab0eea1ed439a873d0e3a328c67d83e50b6216cc0908c29213a2f446068ba7009a0ebc5fe87191c8201dc10d81410cc21994331875702cd04866268c3b1846154401b89af0f521ed4204808f19f60f942d985b107c2328c38d83610a1614241d48423028604841c98b41009e0f4c5d341218752154401b89af0f520e2c0908718828711a424341218286328c2a88037135e1eac38e87af0fea2e4c28584fd0a1230d41b59053182604840cf86451c81067e24787eb0fca1d7c408819f0a2213d267dc50b0a12130c61a836b20a6332614e8c129947142c28685710ade303484e8c28990b3134019855108fe30d430483c5194630a42b78c849947142c286839d0ad632163e485ad188d3106285850d0ae215bc62e909d1a1930768a4842497fb103c01b819f01ea02d23abc75710712f46285850d242d2efe06d91628f930d845cb87c90ec52b56285850d0ae215bc62c909d19c9280e285850d18e6427469449c387a612fa413c50b0a1a15c42b7877d98ca427468c448d8e0a41ba245d0590bf1049605681d703be30ec61781b3188e023c20480330a9e16b40928c350906308c01b90150f521ecc3d687b50e7a2efa092c5ad0066) (ReplayFast.packedGroup 6 0xcbc1ab526581b2287a931c53b0a8217c20d4c135065e07b40d483568ebb292c52483d9149d06a63cf87a30ea21d740d44ffd827a191c7fe49b7865e0c8c4db52618c823f423adc6fb026a13bc3ad4ca585e645c43178ca4a4bf11a440a47ff841a084416b475b83da145c40087ff0ea21d6c0d4c1a902cd49769278516a4b715d42d349f78bd627da313c1570c4e343a714cf731c523d9292cc2e7147111ae176846aa4af0cd44dc505386421afa7cfd1a10f9111ae0fb846a8c4f189c16e4f83827a07e4171905288d704d4197846a9183291c1738a2c917721ec43e854a8d8b22fc460854a8cdf22dc45d854a8cd719bc362866a9b9f373c7cf83af1f05144e37d8512a4ab03bc0f452518c5e1c04928525383e6241a289c4eb0a254946289924f90021ffc420883b0cd21b2c835524d814209423e7cc730f9e31ea925c0e10fa305143e8505d85e641723e8c3890c961f4223bc477097d492637d90a6a48f0bbc178896aa48b11fc24e52438666271223bc4771a1d490631f87c89ffb3ff4334424f860a093a3c8c5010f2148fe380851aa47b02c44dd523b803e0064077523982ae0b723afc135066a442427788010ffe1d443ad8165038a1d7a91bcbab17a20eb48a1522b853a37b23c8c3490f21108e21180748fa31f44213521f84062e4a3a7c74f02d1485e27783330f4d485609e8c52a4030e245e851ff8c8a12428fec7050a3547ee3828512a3ef071c21351e9807a405270bcfd91c3a384c2018e168ec714dc29a8762a3a328641798966a39b15cc1ca51c988060dda6a1c4171a85409e0178091075a013c81351ad82ae0b6a604cc090ed146ae00c80848f331e6441a4fa59bce3e5c1d58fa4a34b0cdc35f519ba3921db23efc81f10521de43b987df042546460fe851b23073f9c07b51678ae647f28b2c29d1cb94476095911c906707c41998832a29300d48058bbaa28b00d480580029b57365414d8daaa1c31a048704d99853636628a1d1fb1b2e0a6c6d64de99bd2364a898d00307c9426e01c82129bd30a6c6d441a9838a06a26eac99715e60bcc59c492385ca248a3dec09b0f7920fe02080848eab1c047ef4183809a3f2209bc70303ee426a08cc357109219b204acdd51bd20ea46e6406b8c5e1bdc06d850503ea19a4423883f0eaa1f540e691ad101e059c0b48425023202543458135026e01ac0c1871ea25f018c24b83a2a23b0c1c147510b83f2442a88dc13d2285442e323813d0e02146c40087510f1221046298167053e19a287bc72b00e943be37b862f0cd1438633d8568a0b31c040fc851a81bf003406f5029a0b228dc1708a548f7b06b406447778eee1ef481450df88161092867c09b035a0342720c00f1c81429602791a4a13b29941798a46a1370b048d58356a12311fc687506f8616094a82ec1f72041416617282ef1455414e09a919aa0a30e24248504383fe40827c3c3ad075e3e1a3d3d09b206a1e9a810c709216e1e9a802d17d08f93f7e8b2851a817b087416d40b98c8e19b2001c0bd000602e27e9c11d0e313f2601880751033414440c4f6fa122146a522c841105d0cae195833106462912195ca3b0656295a711ce23080638827afc32f14a538a62028e2890bf027406647878f0e217a720c0170109358e7cd8fb9080a394a6a9c1270519350e215903c9a67016c1d04d1fa3fe0dca686c0090175217e41f866886bb0d7442f4ba7805e2e9a3c5c5030f1533ee0fa90f690bb16dc42e42878a8e0a1a090c55702412f1e2018bc68c2715643094ce183ee44ba166c0610599335e0fa8fd287df1a841f74cc583f6437a42cc35110b12e660958b988a3307f428c4cb582164582651c03504251c862a98720992b0d3481049af806e26ba642c55919c131f61a591e898f7038488e4c73830243ba636c1fb22152f962b0836e82a7054c5f248918cb62242634c14b24012ed601e8bb498c307c486741b7840a06da427c35d109d212e1ae884a8f4f1c243d34c5d8a123f7a0cec19d18d1050e2a9814298b715d42bb86f298b315948e64c558aca3ffa629c647057d313e0c584d8988314f429a85a69847018c1cf4c1183b207440d94c0f8b6e0ff2606c57d07412ff602f81e897cb088c16d4be38406038c0f44bd197a20a7414d8eaa97a339b41598f1897572eac79182b31ce52eae14e829b1d892e9e42680729733077c0ee8b95a2320a3a5c9c50d01ca07a25acc1f702cd2d060a2864b05c209f424790a109b52b5610683670b0a40fa448c4812305223e44788910a9523ee0f881fb03ee23ea503c7f30fb92816502840d08063dba502cf61080e3d7a501c5d701b61e8c3d087450faa20c487080fc93ef179c2a5451981b2459c28c49eb81b6175c2134827813a094a3e4c6db0dc61aea3b1cfe102e91d7e0f981a88eb307f48c847578e0246023a6c70103f244c440a47218752429230ac50b0a1213b42718b588c23141c285850913ee281426f8a068adb13844d144218a0e1434088846480971214210804b1a0114ae30e864082bb141c28683d3021a117a025c421090a15542408cef033a012c1af804914f2047401c82130ed214ac63d856d17da48ac675809702b915b621084850092012c1af819d0aaa29e42958c7b0072120467782130ed20474046815d8e32013c0ae8bb88a5700e42408cef04261da43ec87b5023a)) (q (ReplayFast.packedGroup 6 0x46c61d471f806a141c28687250e3e1dc439c8091016e03c40198603078e1192992c5612642469a991c60308c94c861d3850b0a1a0ebc1d580330326346264fc41b2345046e08e811b193d182e3058609193f327c9108d3ca5e3182423a51158832010c0654d1b8aaa024488a8d1a981330241095035a5e240d4959531f831608140da531d81b21d8231ac63d0c6a152a98dc3510bda1bca0c9c5790739063e0c9818ea61f00fc987529b8d66441494d418f831e009a03cc0790a9513760ed84dc8d331a6434e854aa6331dcc8d6417fa61605fc9865317813e403a98ac09f01990d761c6871b06b94c4e282850309fe2cf42578b6ea61314142809308a6231824280850308dd281e28085030c124c34503846ea61b140427f930ca61f027c01350238a02140c304902306ed4c3635584f2a047408c237530b8a0a14042d683de871b1414281838ca613023c1f053078a02140c08e847082ff1ed43f840938ef2024c122817f0e314c162d683e4a60700ac03a5139a3fa44e4248459f81c2167a980c6330c7227da97fc34f0ca21bca8afc0a922bd4be603292f8a5fb004c01080cc9f9b3f3411352fb85660a747354ef19de23bcc1d68d9c9c63392471c83ad075235ec41f8e309c1b0a7470652f98b0a0e828adc30d22b5188e88c828a8c3f3afc75184011d65186e311861f0de5186630d86190de54aa60fd870325520d6a97bc697063d40b6070902ca16f1c2485b52f58e0e42da89fc35b038e1e7c3a8915c99af07ec173913f19ad465e0fd9196a5e719143365001824640041f15197a32e03f28ffc13f23fd45760fa915ca0c7418c95952f18e0a449a977c70b0d754bb637f91271002200c42088310cce4bae36785faa5d30bcc819407b840606ca03cc02107f5000603d800100f114962088524a5cf0e7494492e58b021bca971cc5b0b4d46468c88f44a5c3083413852dfa0e609c2964c2292591231e2c688c711314b7602f839ea3ef07ec1ac477f8bb209843bf88998dfe22622cfc5dd2036167c130482f8bae1bfc2c685fb105e20d43f291f6a5b7465c07d52158b1a485296cc14b02e94b5e11c823702e94b56106853f0a6e45aa8fbc7d523ed4b4e523833114cd4b462eb90d8a42b48542fd520986621bf49049170a59f16ec1fa52cd8c761a0a965c63b0d81427637f909ca59308ac0ba52c78e0642de0ff90b6a58b445c80d859f8faa1e0a2ccc5990b3e40fa961c04b0065436638390d906a94a4e2ba91b0a42b291433342cd824e0b32470c70111c1241e0fa8906a41b1bfc949520385d64852313c65b0c4d43ae2ee90eaa35b156c65151698cb646b26a1c5b71a85432e19b9168983b141460e50418dee432a70dc3512081303670d8e150752384a5a5d20d23f92d1e2178c0c93e72d2c5a384e313e528fe5248a3f137947ee02d8c0c95ef138c57b510d82d2418c1a9505b8fe61eb265fc6ff2219122e382848b23f517e6382905b0bf1282e50592b2906f1c1c0fb8cbf106d17c62be842f0be135e66bc83a91af93e9e1d783ab1f4d41c60fb9202941741c45054c15812e3052960cfe1212d4afe2aa8fc6a57b15542ad85611f2d4aee0268ba6a57300e46c551238b5e023489180b6a50742644b54fb19f624a0a95bc2f3133d4836382920ca15f1c1c85790c2a56b0f4411e5245a48a12fa7fec2eb1ff94a360fb82f325654a0e9469282947f0c9451f48498e0621241ad509da3fa163490648998b1a17ea44ac1ff03ee225243fd09d12d91e5e43f889886070c0c3cb87eaa5671c1c1ad49838ac2469a441c2e905e6260a43fc87f05e6220a85bd0b7206538ee1d58e3aa56341c48604a0b8e0e17e24ebc9d709b6282a7d8d28d03ee07c44b048d388f212fa44cc8d311311d5e3808f6f0ead3e3e0ec81e101563f82629c5b708560fd20e2c3470c8e0b9413e88390f1a1e5c62981c5060138be0c590c690a338bc7d888510826103c7c74849909219aa877c84921dd01ae1788645027e01aa957c05304353cae7938f2f08063caa470c70311c14ab601f80ca92571a3449552aba48243542ef52a990924602483c1f703da241a953c4e113c14a9673c829b1df120860ff851a8b8f20842e35183a306145a7efc7010c8a3f7a8c8cdbb07563cf2493c2f12321248e4938923126d249e1778926a4ef49dc24e52a38c8e0ba408c51cd80a64732950c03f010924d638186ff12694646380807121fa071c8c8484d909a01da8eec00d23b9435637186db21a92cae1d491ec90ff220c174887e91c31bdc59548d391c20b9c469529f881e38fa63ecc7d0f454a7629f85450be14a6e3818356a533138c5825297880a3a8a94ac61d05194a4e3808703164d4a462718b22a51f0a7473a41198e060462071c0e300cd32963228ca4a51b07fc0f981f912b54a2e2b2925aa51315f41ce52878036005c00682231fc6019a942c9e709c62c92143c153050d4a0e4c881ed13c54a0637886e30dde1b6c62d925b0a6217c293fc4f109d22d8293ec58d1bc23e867d083ab1f2549ee04d809903d149e60958307051149de02f83a0a3ef19141c491f7092149d6234848ea4e716e4128527184fa136a937c0a503d149b6006801701a149ae2758516a4bb18bc380925c918f291433548ad8fd21e8a441c88305d6231a455c8ad1156152a934c3890a364544875526783e2) (ReplayFast.packedGroup 6 0x150c29e86c4802b4d64472927d06ce0dac0b38d0f002a228400ec2eb221500560b384a10c824784472927d06ce0dac0b38d0f0a3209dc00e80150f2e200c3a1886703fa224c012802306ca10e444384df10950d96433836506d2117c47a888c8a3314644544797a0b248bc43345198a320d9c1b581671a1e239493e879706ce0dac687870106ca2084400884126ae19a433586471195212e454879702811466250816791ca49f40b386410a8e14d42a1853d111e212c25f81f923c223bc82c88030e8621d447484df11e60d941b48851015a23ac99c84410a322312475c8e906ca0da4306885090eb0d941b4844d086a21d447588f581b64cec07d484b9096007400a83d3239d212e472927d02ce190425f91e111de0e9c1b2836706d210fc22583d111d623a426f83d91f3a3e2c6eb8faf009e15bc1c99019109523960b3864123c2151c00e85350a860d9429e801506d212cc24f88ef095e239444788f508b6110c43a8085089e23ac03888e907b2375c6e3840d1bb523d62a1853d02ce190425985350a8e127c44784af11ca478447788f31882163447a801d06ca00541b4808508a2111408688e911d60f647d7929f1f1923d632084b3095e127c4728c4123c223bc1b2836911ea114422288e911d60f646e78dd907563e3247ac36910ea23d40388dd882cf059c9acd359096649f29acc8a9227b1c0441088090f4a07fc177835a86af04440dc416782ce151c29a85430a7a22ea0b3c13f05e21914454870303ee0d5c89e82f10ea221040b382b10cd10d5e0fb870305e20d941b583570f3e21049ab86689cbf0ac482e48d19cbe0a7473248cb919616344685355844e08f2320c5470a6a19049aa52698bba49a29abc62b090d49f62a385350a8614f43374ddf88023ed207bc73f01ed23d62a385350a860d9429e836706d6223c47a887511e623bc038858d1bbe49f26e7c36506ce0da46e7535586ca0dac24345198a3221d29a9c45d08ce03960728432a6a31bf48cb5171871243aa8acc7070bf544d61999159226a45c29a7c33121311ace34586fd0d654d360ef86f2a697194416b53498eea4aba1f3c189062d002e00587cb07cd4d1e2b089b4a68b0a3415a821a953f00bc2ad8a9f04254d0e2d684030b91206640c8076a683044442852af8ae64aba99fc4df0f9d3c360fe80fa9cd339a4786533d85363c82706ce0d1c994cee056841c9bbf130c6ef51e186d20dac8f053398bde0d9c1b480ed08654cde0ec81d103694cd67c98dc91f0b0eb47c246c381da1b0a999d22510c204ac7fc4f1f9d7e3c7c14f8fc48bf3170c2fc5331840245ba997c6770e2d4cb679e82a71d494cae74b82b31f0140860ff82ed20413b2e72b8ed7053e3b2a994c2ef20854c9e2498486a59b160432d91d6a4ab1c2c9664d09882a34228fdc5e323f5439691282dc994349ec92a4c758ac231d24c9c53119411d3e325813f0e9e43924c3c98705c6264a992c6330c72152a4c9c2e11325261e4c382ed15914c8e128824d0b7a0c6a91fc53907f948e604780b69a3f154c2b88d1ea45f07f491f47938cb648e21c5c3af0716050a26dc27d229a1e4c26d51e5a3ca46e2788c411245e104c788523da47a2442990c017001e473a83ed07d0b214bee22f92eb84ee1172970c42925f14b0e05485bf04a149be051842d07ed492e29d85330b4d1306260915ea45f48bc2098e709a1334242148385001a003c56783a0a46710a41d0522f890a104c1598f20a34f107c6984e69853a0abc1598e689e1b469c14d82ad1e19469e74c82991ced42f685e80f8a1870c9486151a58c761aea329c27d1df106fe285865281ff446414840f981f206fc07f517b8dfe1e7c3d0884110624bac336514781b646a28a0c6970e1e4692890c0db228e27aa6aec6cb060122268a0884a81430934050926e910f222444380269aaf08ac8b44d3d85de0bb44d045a18b3616842a54d2f8a7e14dc2d34d19a5f63c5414d8ea499eb15842aa8f38990315642a9855d1f8d31968bd8a98987714bc1d14bf98a7214c42d34bcb841e4b823bed12d03611c962ad8a9f23591c7e5178a4905d229ca38cc5710b1d182e0fb81fb120516ce2ee924a8a9b16bc2e643d5a24247021e7c08d0e31046e08d83cf00da33d21e7c11b0ac20f3c5e59321234e142428683ff209634bc2018d56879f158401e811b079e00cc02482130ee21dac3d8871d07aa0dcc2c783ff0be6141c286810d08c50f561d383a90b6634621e7c11b0a0e143408683d52645046e3058bcb0a12143438f8cf5023634bc1e783f50a6248c21e7c71f19ea046c20a8d2e8237046c2ad8d5682372fe4047860b17961c7c67a803504261dc43b6873b10460f3c08d82b31ab90f3e04785070a1a01441e78c5907fe02dc07884650a9a355a08dc771246634641af8c3b02361c9402992c30466319238fcbf9006a158410987710f62213c6ab460b97f200d438f8d5d0abe182c3be8d2f04261dc43d88c8119ea4c841ba4c81806a084c3b485090a1a10541fa922f07ee16a42988d3d001e0d8c1c28767078e0124019477d8e3e35742af8bf9011e0d843be803504261da499387188e3f1c7c3bec50b0a1a0134027877c8e3f2fe438f8d570822121467a471f97f24ca46979229190202349928cf5090634f41b1871ea6532fe41b0808f264a33d438fc71f264f)))) (q (q (q (ReplayFast.packedGroup 6 0xecc68440e7802a095c29a80e686471bdc927431783e61d7a180c1f920810a1e32a828683530bb40d442ff866a1d6a15dc55b0fbd0ae61a4878a856f1c048c241aba38a216a09bc2e7026d02ce19182b90166111c22188b710d207f485c88a481670c040598545035600841fc910306460c5c29a88af116222d499f88b708b64bf40dc41ab86460c5c15c83010a6a0d2c108820d056e06ac89285010302114c43480d903fa0bfc05684cd116217748c687610e7e04ec822878f05ba20f481882bb113d133621c832288a7114c191c66f02220bfe0dc80b285730c5c19188a4856f0c04386903b1169085e0fd873f0e8641143d0883d0d8e0d6a0d5c44f116d02ce44d82b710d20adc10b8211041e0c0484a88a5179607c4108820f06024254451817b08a222bc29a8277117a0af438390c1116a1e8c34784e70f8213340d58c730166400486d42b78422083c180909511461a3445282b9042e05f4280853503de03641a586b30e52073417f879b0f061e5444f91f706a640c436382b710791ace108820d0d8a227c3c988b3027e1aca362c13d0d6712cc43d468d842e0c0415e88b485ff14d406c834b04220834394879b23ee0d4c38182df269622fa15ec70f20750ae615c832511490ae6108820f060242545e588d484830a6472a4217842e08441078301212a2f2c4524217916e226c0f98211041e0c0484a88a302f61a3412082171136229429a90b50f36411481688b111ca10ec457421781e213fc108820f0602425445185350696152429b85450a7e096c12c82ff113e085c4528709216a0af43d181cd027a0ae445d8ef9010208dc6d18f090aaa2e9a17fc53504b208441068793116613fc29a834b0a9214dc2a2853f114a42d43d181cd027604fc16a82f51175090645b889b03e608441078301212a228c0bd868d0a6a0904010801310d2032433785f30d660bfc70580b10e4a3c2a17fc53504b621a406c84ff06960bfc362889f057a1c2445246c589fe14d41a58211041a1e4c45988a50e1242d4438879b101e22fa359c5f30026008406488691136083470280b10e4a3b6a346c8b7062e08441078301212a14d43468277114a226c45e8bcb218623943cd88af208a445c21d88b08d1b08441078301212a14d4452889b10d22f2c0bd80d9216a42fc3cd466f8a6a194e12b8278862f08441078301212a228a180c8a511861d3c346889b060231843ce883b042208347e888730c564d2c359889f116a194c33788a2860331843ce883b0f361e3c2a482110a6e151429f820f046a08dc18088a30cde0c6418b88b50d0a05dc274913520d622ec25c86c48d1b230c3a788a50dfa21dc451887905be08d411b83550f361e3c180c68d0dfa218c108820d0602227c3c9887105ea22cc45f8ca510f50c0629a8211041a083c13e8ee31d9a3c241808da30482085c048802f01261da243cc8771146230c3a788a50422083443986532696227a329c2e10ca521de108820f07cd1d3e4528211041e1d3c19983170312226a439c549042214dc93048718422083417b934a90df225446d81f911011d3e3a788a490d708040da480f8c8a203a432c7a30faa406a29ac535116e2274139886b114a21a40ff91fd10061c1444e903505be21944188743041a175c71e85fb00d2162411e486d878a1072435c89d04ea22f2432c8f311610af617f82bb057a3e52425d2f706711f4606d91968e9f0c9c451453591ea114444e88f5089e1124259801b0026473c43288f3041a1d3c11e82df0fa214d447688df112e036c03888cb096223e229ac8f3116222940fd87070a691f4647a84490a9214dc2a2853f11551d3e47982110a6e083429f85890b4e08dc9a584a70e9e238c47388d7110a232417392108e9f23cc3e888ed11be225c46788f103f601c417383890e9d1f4647987d111b2222c42588cc8fa323cc3e8486591e60844106887110ee21bc43285d710da07dc439823d25aa16249a5854305ce21aa439c5d705be150c959858d0f3e21e43f282f7094e21ac87488729797226c19288a2940b036c4654a0383f64aca371c6e30d7d1f4606d85d70fa123d644e88af04ea09cc2a288f300420fe497e8461078a2142479c0ed0bde2f2a3e8c8b30a9214dc2a2853f1162227c3e888aa91df0e1442848eb887209e2474c44f04f11ace27486b291cb13b484c42bf9aba0afa337c1950cdd232e3819196918b08140d947e383120cec0dc442787121f343f184270d9e4142320c641231d22a600a80812581228624989648cc316f433046778ce219dc3794893a59a434a447c337036922363278586910f00ec08e906906e91e5e1988a008d4307cc0f881ef126519be108820f0d420c7a2a3c1f309da02c48c145438e0e483a29ec53d1b7a0eb47b1453d87560ea46e1453594064aca00ac797002a151c29a85430a7a12c4337487d83ee418c5ac4837906e456243ac337221d219e382919c90971c1c66b4819875a3cca3cbc8a90f2e42da405cdb1075236da3f7c3ab075e3d023cbc797002a12e443e479785da22a22d2c7110b4a1a0a344c7ef21e620f2334c3af1de919067f387ee8a33194416d445f806220621b5c6890d0e202a1b4c64705d219a21b3cd63211a3e442058e3686cb28147b98f6508023dea0b3c1f7256500966e48dd107523782011d1510a29005600a85470a6a) (ReplayFast.packedGroup 6 0x58c5ee44c78cf20f440f285070a16075c96b84be88430b8c563419d97ba1aac5eb404984520122028d22d07f9012602482370065012602884850091012e20d81b28093131c53c855500a2012c024819d00da0ffc283850b090219ec25f815b02e614a41b7919f0f562f1438e88870b1e068c2f98421174114a6283819d0a16014433d84bf02e6056c24084c714f200e42aa804b009233bc5dc811d009a01dc39887350e92207409c858f034617cc2108bec898f29e4028819d0a0e142c375850d0cf612fc0b9829b0a52131c5dc861d075a33941cf801918d20a32294c5550096012403683ff0a1614341d491e9075e1ea45de8bb10eea0e7c30e804700324d120cec237033a00cc0368379074e08d403683ff130601245dc8555009a2292263c29b192111ae2ce854a85734c1400492f0856f142c28683c10325014611b806d00a2106c24392210ddd01460198555056e01b41bc803305be141c28581d703be11ac6038051034600d40d9847f1a9a0474156829b0c1a12fc7d886110572185411a8bdc8573197c1b1806d06f2012416f83ff0a16142428685910a5227bc4f6881705ee037426382b913a518561ff80712289184628389612086256a306c03502b604e43a4876f042511ae1598124856f0adc6838bed0566014215bc0330aaa01b41ff89b4838b0f4425f41c18dfe0712069c3c5090d01b6283806d14de142403681c10c22034c15b84c5027e1c2423589bc898b4a644ed42b7a43625720e0c0d300da14240e082b7098a01b428482ed0ad90ade0e080d300da0adc26dcd3d16160bc44c542b78dca1b748d241c180da142446f86e50dba1afc15b81c100da142c375850906420cdc8218b03160a2c2c571863b0b4a0bdc26d8ac2856f01b4069850b14d629244b781ff0e0213f472f875682bb251c270894081a70adc06981c102ba01b430a85dd04ea273a0aec06d03ae077c284815d036a0c8430690430ad91836286860d096e075c0ef81b50642421417a850b066e410c5818b0115e62b0c57190e9214249c2306c5070a1a020c90c42b7856e057425b85070a1a48640eb81df036a0c8484284b905ea410c190806d0a1614245818b050ada2c2c56183370e0219143c88ae28adb2c142708b0c82bb0b7c0f281d703be431c0ae8174856f0adc069c06d0a12034a27ec13f233913162b6899c856f01b428389fb11e21b9436e89db20a642ea0e0c06d03ae077c30681b311e623b44fe86e511e21b7430a85d70e0a1aec284806d13f2184447884fd0c5618ec4ff864511ea257447c82b70eae460426281c11ad123e60f281d70dd60b7c17289d525920b6a47ac1f905e21d5a476c8f30a1201b447685070a1a138c22e8135096e2672479c8ed03be075c30681b300da141c4fd81a30c2a2d9c2eb88f10dca1b7435d863b16d204d437f899f11e600cc2c684b7166923ce285806d0a0e2d6c0ef81d7036623c431d8b690c8a18ac5c8850916c213f42c48481242613145fa48f180da141c28488ef16d62d8427489fa91df23a450084e113f123b609285070a1a0f4422e48e989c613bc5b248e782222fba306c5070a1a183246fca6d09c229d2377c6ef19923132377c2b3053632b230ac06d0a0e14242868b5516ae138c4fa406d80da1424286861507e901b603685070a1a183446f406d8a12143437783f511d2237c69a806d11cd23a6203850d0a121bbc1fa84011a0201b446f48e3801a2f9a377c6ef0dca18542e088df11c6239c69a84011a01239e206840719d5238e02185311ffe116442f48df91be30042048d3491bf104c2038bf08c2b14c4284850d20960fdc30a800f070a0f1430ac6151a02104c5f64615881a103c60046118c2a184246dc63b211503de0fa80f6828313ac0a048d98df643f246bc2b3251d23561598dfc919f06bc7fb48cd8422083417a9092919341848d648bf8566399a452c091005e1da43b8876b0eea1ccc337c71d1a420ad445f40218cde008422188a491871c142fd40218a6a00842f98652917f16446448076916f04f409f859480430084452c8b701660c8485d88a4917b0c8485d48af90a222ba010c8bf0a8a00841fc92fd0a6e004c45e88af08aa23ba45fc53504ae23a245dc06317f91ac637c862f05de1ac4882920a916b18ec385868c916721ec0d9488f8312223a458c3fb0b761afa455c201210e06c2451c18b10d5227e08e8474913b14fc2bd857900ce009a44dcb11154e2b1c2d98b188eef27344e889dd0b66277a07bc0db027e01c421380f68bf313ac2fc45958eee4aba2c9c5950a42164a44bc57d25c92256116827091170bbc87791ae802b005499245a1802a168231ac0150c69221600a930e80f3005403c4699802a1a620c7c015031d1df600a877c91030054823487b802a44b22ccc0150b3121e600a90ec90ef00549804873802a4b02434c0151f1d218e00a92aa90b70054943483b802a27da410c0151f3d203e00a91a08bd300542f445df802a177a3efc01520bd1f0600a903e8f3b00547f14795802a3f823c5c0151fc9009e00a80268a9700542a542bf8f3e1e6c3c4878f057d172e35585ca8ec32ebc66881208ebf3fe419e475b83ee44323a7c1dd26991b160fd835a8d6717648ac468d8d2a1aea305c56325250a1e2a48286899b1c24410445b83fe182a229c09f2229111e04e915a8693)) (q (ReplayFast.packedGroup 6 0x34d644b8c509a53284419d4d13a092214231ac88d0c691d6e519875a81570764055879c963f0d3c3ce802703d204ac16e4acd95fe2c5c5668b1f0b662ab232bc6570b0d316e84c8c5b161934261a681e8802b02cc00a86bc9a0f18ec9774d03883240f20c1c561030534062de850699df33bc7114b5580662d540f44cef88163f5a675cf2f1c2210447934ce587b2167a61ec39d073e14bc61e4b2f856a1972577cb8916f62bbc3e78abc95d7262c58591ff1605251e57990b71669220e59789471106262a4a3c94715d5334e052906e99a30c141458541104d1bae84392d90dd5333e252865d0c37186430d4cc98b82152a0f1c1d503c605d2661c0a504a532f688e81e899731bfc3364cb38ac61adc3934cad813e10ca4efcbd11a32450c8528bd11a320eac8a146eb8af61baa4eec9dd2402277a34fc69b0d3e1682285c7c90a1532961a68507182714246094c958dc232525e0cf3b1b720eac7a1498f978202824c6c16b1c81260627792a692ff26044c7897f0b662632650d09f0d0619441134881817e220264ac5c10ca92f9e0d78be699231bcc0684c8b99023462644c1ad0de6221c00680cc98e705c40d94c5b93162c2c0fc925c98a300cc1d14c4d91762142623c4b5096e0bea620c6550a0d306660c8d79075e38ea61ac033073d30be022802698530acc7aa4bdd97ba3a1a60cce2d1c660eb46bb442188422642609c69b0a9506fe0df86570a9527f64fe8b2888b3147c25f845904152ff60fc88fe8c37186c2434bd78a722f5a4a3c94717f9301e94b8eb2980337cc6fe84031be92ff61758ac297eb225c1d04bf197e23a846c983ab1d512fc65f883af075236325f8cd8b075a3a6a32ac6590caa152a185c2570a6a0d44123830b0f2a07a25f6c54105212f9e5f780cd02b21bca5f1c5bb0a0d2f7614d8f0297af150432e4bcb9a32450c1d78baa863f141c18f86110cb92f16185833897830c2c0f44bbd8f220bec5dcc6750cfe141a5d8c4950a0d2dde7138b771c412eb66b98e13075638524aec06312b92e467d28f871b960ea46e946699de22e443348d9e97230ea41d58da08a7b14f45c88f5c974f161c3e04af7813603222c1c1db03a606d225ec6e10dae1a0a24cc4990b060b4c0ac84bd0cb9276657b89d89743010c20d885e972b05640f44b919ed60ebc6df4b819e620acc73c4b77875e35d25b2c03f254245845abc7951085222644491ec96ab125c1cf4b4988363ffa563c2b31c5505ae0b5816f03d12a2e37980cc94f321ec0f44101821e04040f44a6d8aaa156c7274a399c962eea508c203031206ca500c1db03c204c24fbd2250516053c4fb49ff8f821aea4b9c5d7215d25a64b4896712da25c42d9897293fb0b9456349f98d3213524fbc51905b615dc2d349f5a03a172a4f7c55b0abe3b1a4f6c7b50fb24c14004847093ab00d480589d3806a48e24e8c5ad0e49273e2d69130939b0abc159829d1d1e0c1c73748d591aa394a4dac611051926ae26989a98b760ff24ccc31504a520365458a67150228a42d98a388a5b218486292068573155c2d6836109861824406852d0f8a1c8c15c49618a0e1aec1a6833c90d31054434495f83220634013495d893644ea4a3c2e705e62b4a36ec6dd24d925060e990f091f30d3c0a581e889bb080c30643f387e61a7426e843291eb0c1443048f38a0e00cc5a348f18ac247a20b1c0e704e10176030805d03d101de02783ad02c600b403b48efa326053c23e48ed94c6237e52c85c314cd22ee1fc83f70b761362019c0331175225e01988968cef00cc33b46238066188a443c0331941210e01993308fbf00cc7f94791806641d2050c033014103fe01980fe8ec300cc98d474980662e52393c03325c51bce019927a8c3700cc30d461980661862377c03325cd1bae0198fcc8dcb00cc97f46dd80662f8a36ac03318b518560198c948c2300cc88c460d806645ba2d8c03322f916460198e1a8aff00cc7fd45298066210a286c0330afd142e01987de835700cc0d54509806640ba283c0330de507a601981e8871300cc30d9004856f00cc45d83a0852f16fc054841507f1079650888ee83bf0bcc85b41d78c3a34fa092c03518a1046e2b9876680db1dac38e91ec809718242d840498822260a019c11b024a121402481df009600cc0eb8555007201b41ff8727196504960258049024a077c1598cd283bf012c153812483af012c092419d842a08f2025c2390092012c0ce81df17ad067615b8049052e121411c804b07120674036859103ae142420a8c2e83af0adc304850700da0a5c1bc850b03ae0794024823902ea12fc32f8bc124521b545d6876117411426024806d02c6105465e438999a614a4626419d809608e414b8485009206740ef86ab19a6058c62641df988e058c667404b852e121436e86e50d76075c0f28049047205d4036850703be1424025895e856f075c0f28297009208e40ba847f090a01b41bc82b70dca1b74285850d1a2630d46618bc502c6183435d89a913560e244cc460d852e11fc2428d4d0d56351a2c8c297090a1b7437286bb00da0de415b80490a16142428684c316ee2d245c08389197234a41558c28898f1ed43ec8664853f0ffc9a342978092131c2439221053e306462682971825163e1758d02853f4884024858f19a60a7c645458fa4420aac14a8cac8a53) (ReplayFast.packedGroup 6 0x43628b7ce9305663df28acd33d1d81149e88e81b28923191409f852709213da628e87169ec33da47bc83a91ec1454e00891aaa2a30b1c18485069ecf3a2c1598f66a2770d341444e379d420a6c7894bd381b2232a442c02117a6221261acb93186932e61a68e36897700cc25d4c8b8752369a5c5c49f22012df642d8b1e89cf2dac2738b8a80bf017c07740bb810e02ea033c067004d279e0f9851a91df14ec90388ee91c3279c47042c99916277a02ec05d05922df2183c1d9060e0b72522ca45197144d606c807126a10c4e16282c706261d3c0f44d099a12121a07fc12701fd44c636d8586a25b191c66546578732195a88ccf1b080a383a88ac2ad055e3a9265fc1f5197d443e2b88c08862707a41898f42a21b0a2c734510b83423922882d17b02cd3206640855f0aaa3e6266bc6fd19ad12ee25d84a7073d22b645691fea1fb062c26b50f3872e118a833c34b26393e9e05880f89a1306ec73441bf8dc21ba437681be9483342414643279502292c1938a409f1316ec81e4dcba0ce372c2098d76812b02547d38f89075a3e624ccc0a51331377e6ef8fc0a1e328648758a4a93b342ec4ec50ef923602c44e250ed813210ca7b7c7011ede1c043334add88620ada35ec7c10d7927f64fe82e105de2b72033c79500cd43a632a90d2a1871e5484050bf94e60bbc52450b9818e03043ca4cfda47a296240ccb911832104c208933487eb0d348cc83f490170e741cf853919f91fbe40c87ef101542961798a72a1471c0c6624985a1762612850c4a3073d427e35b867697cf033c066801717cd236e46d8682a12725f492c8a568a2707d403880d92022144a835d06b11f9423613a92c2a10b295c85b8a96a0eb38f493280fca0df42ec4b5506ba376243a460c8c112d91936327864ca0d31bec67d5063882e16dc81b50618946417e30d91009b9310446e44cad813232b2239c97712f6256423989749a0347146808826a0a74b0c20e5051921e42dc48d48199e7220646d740ab83c202aa823c90f123e0bcc47e500183a606ca7a9d0011c3b387420784111ea5387670e840d1c3141064dc80b1121d40fe83b831d1b853d967ea8e211eca104c7b05035960e4adc5b450058b0e32927a5cf0d231a499244ecf4b200a103444e4f4b9e763d4c2008f4aa063180c11e502f8c6e18fc2a5500b875e31d2802cf37080e3cd2800cf3b1e6e104c7094ffb9b760acc6c34ff780e219024fac55b13ea084a7f9d19b042518064c18f26863309dc010834d194a1b84300861106313e3e97c8f8e9fcb049c1464fe398ea3c9a7f0c5ef08c53f5e1d7804892bb25742194fcd8af210ca326c6e10c9a18027d2c5af0e493e7e2bc8c509f3b17bc36180ed25bd3e4606c90109f1f45a41ce8c230b020b6a7c5c5ef01da09c27c3c41701993dee28388970cb93dce32a82d684cf099c9394f6b8662410a7aec5d714f526563a18994891b17642464f43824e0a3a783d2b306b648345c64ed185363c1a468c8d105360acc7724ba7a3323b42591d0b714a52b9e3e48ba69557063c6e147cf962a2aac59187cf15cd276e186833a8f2f0b1418381e8866b1e5c586833513b51e5e19787969e83084443d4f31835e06b40f44f0b869e049c8a94c958dd23252784c52f214538ee14792630e91049e0938e3a9e0717842c34f01831601ea77cc2a718013bd614d82b31da5301e742829b1e0130066008c070816104474e43f58b6e0fd2778c69513521072771d2950c3a342609581271a120a2a76dc5b707f53b46627833c97c7498c30c45b78b6e2f8a767d1e307f53aa64d48c0f0dc928e62d78a389c0338047888ed0959f10a45678d3298830d3c6204da19b4225aa4fcca7312de29240ef8a6e88f711ec4fc449989320ab414c8e7289333c2414d8e9480c3018424c477d81661df26e3c55b0a9923a627688e886d31c0c1b448958bde2252292c0370a4918963128dc687e7179c1f9450d842a1432005c361001511b60fb846c864718bc1914e9b94de42dc5244e2b855a0abc7444b7d81de07a2578ce5b05363b3a300c277004238aa2fec5fd0c021d3a552caa51fbe2aaa470cb0d09de276a0d4c8e103512afe5c58b7d157e1f3c5784e5f8c5e1bde37b929a90f31ffc43c4e4b9e6e3cfc1d58db4884310844c2c2ed05c2261244ec4031e8d11e62bb8579097e1e2c24e8479113938ee09581e89c6f06340804511803e06442884e2d8c7e177a70dce1b1b8138ae2ef8cc8963b2aac565cacb163a16cc58a4e2383f2262a561cac315462c0c57985b31601386e7bc8d1b1ed1279e27584ed13cd1abe37d86ae9c2b291c1778a649c17299452382e914593816923897b05da29526fec977152a0bcc5284c97948e325c6a641bf837e141a4e5c9cb24ae295a6edd17f14a137664dd8a6714c2485c5234dd78e1a1afa6c9cd9314a1374e5f88dd1855a14f26e7ca61216e291a6e3c3090515370e05383f69b7f295c2758a4889bb0d0426e833a910305544404db785be42da64bc32f13750c961928c969b6342dc54a4da3a2d229326d0d0b712ed367e4be84eb12dd364e9218a96953b1c0c37e8a9c93970cc419789ca9af31c0c1aa4d7594de42ec524484b90960d026b4c4bf0cb649126b1ce1f08263d526aeca4721762982286c1e70a193536523904314c1351e51a8a850b6629ea69fc1ad0201))) (q (q (ReplayFast.packedGroup 6 0xb7c10c424b824e4a5210ccc9720ee46ec22d90b71496030e2d98a4c817f3dec0714051814e1344028400381e2121c0dd82c88003000c10c80bf018a030c0008207096e3ffc08587628433081c0008003022605d660881748007044c08884b7000502e68cc875e80070004242865504ee000425280030966117423f84b9090a09dc4a09097040e4b6484381e304e6020405c417d8a7614cc2d3935481730d0419c87c91ff210cc8af884b1fca0b3429d853322d502067cf89650479000e0008485040e425c96c81470006084437b82730caa0c145f6824e80e73d446da83ad1e7d000e0008415210e11fc26b84b9094a114421d837f06fa0ffc2428fd106423f2c84b8c23040e4b64843815b04ee03c413992d510960d0419c88a9061a1a9484586bb049618a437a854b0ad6450c5e8804f000601cc2c486eb0e561cc439687750fea1dac04084e7017227f485d89dd098a138c1728ac481733b2c05c821910d2226c27d85d90f9d020670691ad1e3d000e91b8e0b192d00060408111000205f41038c731422076c0ee82f522f90006000817d090a12cc0dc9143046e0c840ad80f10452000c0268d751c023bd48b240039f962eac8a180730e5a1dac8b9400182fa1214103837906fe10ec8638a111822453c252847f00023d0414782290a760e7407140018372431c25c84a5046e061c0ee81db18222844259843b07fe065c103815b01e2094c13984dd131e1a945d5914311a21554000872f0e72208c001854d11a9094e129839f246d094e11480e305be01941ce92890a72464c1298a0104ee2eac1aa90b708b514568cc907304a61a7426a44e793b214544f943ef8b1a45ea0bec277096e08dc088810708fe05cc0b684b90966129416f848505ea09cc0be83ef0d82272c360888909ce45ba444d18726550fbe24284a5096e12cc25c847f02fa10ec64b86c1139639a48b7845b208626041f7915488b7351c8dd417d840e09dc190834106720d3434b919903d2263c93c845b08761aec37a8c9702fa410c05c835586aa163458e435596262aa456485b3163505f644d835517561e8c3ea886902fa16340e38b8520f62dea434cb7915762b6c2d98b8288b749e419c832108ba107c64b82fd10d2410c22d923711a245647068f1f06923fb44e6486997561dde549858d152902e685b877703e602e45658aa48f9f07c42a146f786fe21a2365c34106721a5c977468b94d629cc52c8a71105e29a2336cc9b053630da317ca5914be1394533417d8cda2ca45c48a13157a2dec905817d0c5d19b6906858d168a27c45598af9167e05f4933862f83e231f228ac9f115662be42ec90ae898b4a444f2436986d22b4222dc50f098a13b44f0433588b62c3205cc51b1fbe20044018841106202e43368ad70d9e230a191c45b127207d4499431b830e3f6c5eb8eda86171b0419c86970d7506a6132830a80d7112c21f8455074e008425084b7096a0f4c1e883bb188e18142ff822904ea15a4035868d090e1aec47787c080d715a41a785f3064606a40358bef20bd06a61a7833b22a22222035c2df004206a40358189200a1b84163831a864715a41a785f3004232cc1638888835307944e59177035101ae0dc832b03ca01ac62d89a316c2250c5b48b0716d607d43458e5e80d70c8c55f8aef0c5e240c035845b11161b2c37b406b96322374553899100d62c42191c7a7161a1e9c28a88e106461f3a0d4c33518b627ec5b48b070352267a035c34b0bba01aa4d1c99f134649444d0493988b62c344c849318df6146a270c9311266138449c498193024a126cfc1f520cd32068218dbe97fb139454b4b25881a100c7574b17867644324a8cd9f12ed137e26f8a908adb15b42758950961b07f45fe4acf8042009c56780c8936b44ec4da488999022eac5e88d191112450a574c0d901c224524abc09901dd1d8632c8760925728fc6ba48fb91f6256a481c9031256255a556c4ff0a0614145b74a158a1a089a507c6d92261254e59084e5160d25462b684df1649240e48189332412255a470cae9155a2c5c592933f1619139e82188e083cb139c0f289fb142a13945074217842e31b20aec15d12a238c44a1415d92a60572718c4e512ad32ce28385870d31254e27584df12a528061388a0102c527864f184df13c122962aa88a4959f21ec09848e987fe32ca375c2330dd51b7636e88e28573101c15c4885a3ba2212273c8e909cd22562e7903e8caf0efc56745eb8bd6195a2dcc0ed112909be2dc826e9357029c4d548f7804209dc47b4ccf8db2333a23cc53f08f1316e26d8c5a863f0d3418f49f78c3a27da689c3a71c6131361ff8c4c96cb00845b24cb3835a344a458c6b919651bae0f186ea8d63027c45845d586621ac200ac70b0029174e2e985d50ecd069e70881a7034a37ba591cb23152546ee50c90b7144546be05e81e122d946ae1e992b4a34b45b413c51a18452467e7c582789e5b099c2834e119cf23cb40d18e10a33b1b0c13c5077945642dc51a449b893607a2095c28d051604ac83b419d80d206728cdc21d04f109be137924ca31f09b413c4e9982c609e25c0c2f525b1195674c8e2b170106fe36c81be8b3b0ef421943978caa152c41d859d044a0e5c2c3518583fa494a74cc2a705420aa474c5183845a45a28bfc22505b545f6093828889cf49fc27350d98d9a) (ReplayFast.packedGroup 6 0x49c2858e3b063a01ea0a4c01b07760522183c341050b304426e4149850a006c1c3811104e60b7c0a4843b08520c1c17b845d0e160c8400082772376368459190770bb204f423681350946139c19b86bb0d0a14b45288a3b149a1c148a5452da16e1c1c521914b1509139e4e290bb137111766948340860f0c8416f8001056227e48dd856b1b42176422e885082930a14190801b070e0454139810704520b7c000827702920bdc6d084a3060e3572236c45b10ce294222dc70708d90c1e8dd845b03f242ec5298a4b149a1c14934414986420b7c0008149056246ec2b58da10bb2188416282c703d20c1c430848708bb0db41d88a6120ba291a1d8c58d11321e641d842e1893e30f2142c44508ae006c08a8273020e08a4000866d050a1e4c1ce8c2305c230d2187ca5514e62a6453f8c6525a106460008277149229640c8896e80f709dc2a4807b149229640c8ca7103ee0fbc1a9407b8a5a07dc1a987a30faa117403d83ef0b860c3a03dca2521d629f200dc115022209cc083807b03220bdc2a68e6922fa189c32f82df04ee19fc00d843b09cd189e7ee860c8a9b09dc222837b8e26006c734419180f604540888273020e08a400082fb10b606441bd450b858a02940f4437b80020bec16f8e69058a07a41bd844d088227e41e280b3008a2aac096437b800235a43608dd3037237620c8c00105f60b7c73482c5058e07a422b8e69014a049c2228451016609dc28e81b90d8238ec4e5831d03224cac2a68549163e23b402290910a8901ee08a8273020e08a403d82f710b6142c0008627089a11044fc869d058a0b1c0f4830706723d041bd88e88d3b03c45d58555078a277a313c621058a07a488e8627097d18863c984be8a170454083850a850b09dc16282850e1e1372285c44504ee03c428e828517a2450c8138baa850b0b140938e3b050a32f203dc111022a041c00082fb0cbe3f2c078869d042249e4520853b0a661884285807a8d3b2f448a18bab246e15bc02780750aaa41f2336c4b105f518a61eb8864829346ec83b82b1029217642b5858d1132191c522456b9b6229520bec58d213a05f22a6ca2714aa29cc54c89c918ca436a2a4c00104ee25bc4ac897512fa25e442989708a8b15146bc907107de2a1a2a2ca53149620bc526407b80f60d02296ca5714a6292c4dc8853149d04de5328a2d148e04dc4b644e78d82272c3608e1b19022222268c487092614b20cac9b70329117654090eb14510dfe000827717720bec7b48c40865b0cb452b437d94921e9c53743798d76422c57343558d1a26a435d43298f92223428542b1800209dc4bc8a9315324174529412d86ce04b41588c00862b330c13843118ab643248d6430f9376298c50d90db148d0c3644b83a285c314ec88e9192859302cc2b486bc83c7029c0f1874e84a73e6c6f583ab1f51093e3a783151a01089e46b8f2505363b1a10cc56120a901961068065004d083e5a790bb15fd081e05383f883c7134c1fd417d938a2944549897314f505d61748a4a8293382c6e740a5814a0c448f88f4281c706fc24e401b824e0862000c1130001000e89290e50d81000608880010006081c60892d68003081c5c08003040e05d40b682df097212cc25b80031f9600040228f01040e129407881071086038c3be84dd0d4a453c86388b3025e0a240c3820f0a7e15241d1865d05921ae435b92bd0a0e217420e88510036251a071c00302da08a425984b7094a000413b801701c6052422e8429000606e425980010642093a0a4cf010876020420e414793760cbc5234105881a4d1a054c2e105de2b7a001c1110005020691f839c8007000c04081e1020a425a040c113097212cc0be820704a623e404080030002425c0f181470292089c21d80a8844f09dc38b8273139608647e78f0917c6089c854823c84333f9493189b482fb09cc103825311f212e425984b70102000c0008277212e078c0a4821902fa3f9483f90291ea624aa10cc273040e094c47c84b9096612dc252843b20520862054d0291ea6272c6ba4081822612cc1a083390d2e0d34139830d000600041038277212e250496c8045094a12dc25c814901024b540be88730a2202a420e845d0866490441d430d8226094e0019086849f21446ba41e58fde0aa404a40038226000a0caca3b065226e20c6c96504e23e2c944412d99de38a205fc0bf1c66393c2068e48817f02fc7cb840f1f8102fe20984111f2501e63348c1914722e4200dcb911832448c3344003817e14fc25284b7097202cc2a482110a6e1514107800110960ce40ca82f5000601e445740038a9214fc32e853504ae02cc108820f10960ce418781dd0682006c1d182771a5e000421d929d00061ae42834051825a014205fc253090212dc10384b3049e08dc0b684b9094a000417a92c9017e081c0c6830d0dbe1b9c4cd84d90d7e0794336418d86720d3418640bf808a0b7c13b845d017e0632125c1dd03b6092a0c6c45d192e374c21488511d3502fe0ee833906821adc0c681910c6e18fc35c8027107602fa129c24f04a50c3613b8b9308b9094e0b684b705ea12cc1298001090e06ec10392eb17260b3637686df0de21b9c4b08e6884a7000424384b7046e0bd425984a51a1204b417a81bb05be0ce40ca819108fa15041fd88511796251a127c2f5087612cc25b84a504e6)) (q (ReplayFast.packedGroup 6 0x3ac139846081d707043e4805d0e1e054c19b851f0366076c35d869301661144010827904e2087c07589ff070221ea10fc22104e10706242805c82a70f140dc8c9f0d810176257805c8253262444e410383f60d4c3cf879b10821e3c08192a906d1040e5768b63229a2b4a059c51f104e2222040c61f164a3a7c2038e9c80bb0174040870f0a3e06d489280b308c206e4336824f030a031c74c40b388c2147c0da80b30372031c43d80eb843e09e2040c35700bb0204114805d08a2000404083370a3e03ac33d82fb022206cc0c288e9244a1e4c34540eb80ba020438786bb0dce1e9a02ec0810a3e1c3c010846100ba19ec34086750d761a343738129083a06b425d822921c20ca202ec46109660084040851f0e1e0bec1a780eb21161aec3468129083a06b406380c100ba1e7408141299356418c0d940eb88c2020428f86b701d604a40d9841d030e062c60741298dd2118425982fb069e008428f870f035a031c06082b700ba23cc8c78b7c81d71184259808105f60d3c35b8021066e1c3c28386270cb20b2c240902f025210742e080c701823cc456780eb237904a628f8869082e15140d941038ed60b7202ec21d00b9020628f8081020606cc474812908a22962094c51f020606cc0c5818703ba076c3878461083a21a41fe8c0f06aa14e42a085b7213e127c8d2865c8207020428f81ad0206044401084610966031c06088c110fe1e740a94103822204a435b8197066e02040978103035a0adc2308417004218dc31f8279047a17a411082630b8240ba0c8c19104f104a60cb8337010204bc081870f11b61c3c35d86910d2a1a1484587c9025e06b40568081066e0c8428f849f26262e2c243876b0b6211a41c4812905b203541348af515fa2b845608afb0bae0702134c269235243743818b5084d3249449e8b4112510646134823c820712c4387850f0d4a22c45fc908b0d760864413869520c6227434d84fb0fea1ebc1b78f3b0f5e20948c5863281030cdc28f870f0a1e1a940cb8881010206cc097819102060adc3f78e4b178222c45fc908b0d764644413869520c6227427d87f5104a0acc6e38e60856f147c086857f04df12cc9504103a5f23e3c15b8b55006614ec2be85810af20784081809904de0e7c443828b047a124c01f8a008c67371c77441918a3e02040d9812f022218ca040c4b111d22204190808108a20642040c1ad0316061c0ee81d911020cdc3878461083a0ff460785390a8216dc5fc8b99093e020432e87ef04560b52440c70f11161184259888103b607740c3818b035a10744348c0f06aa427c8d289889103222c23084b30a3e1c3c0d98417018e030444c812f0c67008438786330c731aec46d86930d221682319c021213e18e4319888082a70d3c32880bd02a6221a44cc02113120d3c3ce81e9004209e48c78265235e1b848598c949117147c00084510962136c47481110365222666981b2910317a413c45b18a3e2e2c243914f020616c2439c6c31f1617bc5d8896490d31c3c432903b066e41ca432d15f086e489a42dd05b20290c0e5718b0515d606041814853816622047ee45d3806a476c65142bb8576371a137d15b04de141a1eed04b1b8606ca06ec11d005a15bc38d87d90ba61d9c698889f07ba0374212484d83c225723f6d16d0cb91f3e19786f68f4f044c00a431583b6062418a479989e213b454b4313862629023b1c2370ec51df60dd919922a9012e1b1804a8ed7121c0da833710c101ae13b806a8e5717bc13c46f78e56256425986f713891d8e11690308def1d8c37b89c88ec744f44dc47558df61d5446c475f9006071c858472b93721cac37689c48eab071c8b14731827e4572396c1f70c8a0bcc665472b895e26ec39584b113911cae39589c120e226e2395c72b094e2722395c73113761cac22a89c68e5726e439889bb087a26fc3aa89bd0bae1cb439547558e6211244dd47318eaa1cc4482475584ee271c2c689b90e730bcc882473193721cbe0fa80710e060bcc89f91968def1bdc25889c4884f036c71e84270e7d1bde28786f709722562396c0db03ea0bcc9468a0b0f461d143ea90df01f51bde37b89c48e57115c48247139e1a1d0c401922e8def26e4376c2ed216d1bae1628a408dc70a24145801f23e11b6e2ec903901c21fb235ed15b1e5909162d782448d674ac4359469d8d3a2c1c0fb899e8d3b07fc711469ba68e3cda061ca4b148e28640618a2a8cdb1b6c37143bd8af20ef491946278a0e0b1c3114621805e213200dc497003517c64658a508a9b285c51586411219152602a80ee8a8b076c0cf452d80e23682273d0730839137624b84be88db35ec72483ad1c71116e1908d7487631764463437f8b7a09421bdcaf3132e116c59b430f958e37c200ac237002906460c88a7282fb1b3c3aa41498aca0e12096cc3b070901ee000827712d215145448a7f144e16cc51b401b80c6056200ac07b0292006c08a811104e6041c09682f7016609dc734917d148214ec2a085330d3617c400a837e825b0eec1c382df000209dc8dd856b164617640be843b085227e4096836d076206e464b417d84ee2c8c00081b90d823ec464b89cb02f901ee0a4811504e6041c13b844500f60bdc1bd407b82921b040a4801b022a04441398107088a114422b838705be000413b851d03720bec4e58e69061e) (q (ReplayFast.packedGroup 6 0xd5c03b8f151e4a156c1aa87710e761ccc07a80f1022604446d68e0f06523c4478c81cd2292476477240f580ee3c5401e8f250ab60d543b688230ee21cec3b487b501ea383c02483a721f23c6c15f8dad06d23c641d482391e450da61aa87690f6a03d470780771e2a00f43b8873b0eda208c792855b00920e9c87c8f1b1e2247642148ee508c217cc80942bf874e0ebc1d58f231e32180c63b40f580ee3c5401e8f2506aa1dc43d880f5001a00fc6d682bf23923c6a15fc0771e2a00f4792855b06aa1dc43d88375075e0eac79183bd1e3103d603b8f151e4a156c1aa876d10461dc43d887690f6a217c77293151e36100c9a18be5182a17cc1d3808b883e118203bcf250ab60d543b6882300ee3c641a48f1b0b5a022c2f980f50b91022e03b8f1906923c6c1aa87690116383c088841b0086217c7728f2507661ed4230841f182a03d62038f2080ef39dc07a8ed306aa1da43ba92af0116383c7f48f230ee21ccc15f8dad1a360b6403680770dfe191c3c39202857f03d476983550ed21dd4957835f0116383c7f48f230ae2106c0888f250ab61db441187b51956329c1e48f21057e3c6c2d684071fea405c3b386a70df217cc2fa86491022118430b841f24690afe20d931681173c942ad83550eda208c3b8873b0ed21ed43ba80f51da600d478882bf011636b41e490f91e360d2478c916704ae39dc79081a323820da215fcf251e22156c1aa876d10461da43da84151e363c840478ff50ba613a4982408b811600d4792855b06aa1db441187710e761da43da877501ea3b4c87c8f1b06923c648b38257057e0da69618ee4857f0d543b487b5011600d43b8873b0eda208c792855b21f23c6c1a48f191cee03d4769804d005e0d7c1e7811d057d022e6558ca707660f1c78c8f23011601b21abc3ff11e10d561aa8e0f235a3c921aac3551e463fa467b8f1486ab155484d8e768653013c1d59302839b383c78d911913a503d61148f05054e39da079c3bb25c1022e04887690e3600bc2aa835f0ade013c8138d1b05b234c48dc80f501e61bfc2eb8645027e022c41a8813231216ac78887670d0e0c42045c7e9039a022c247406d8aaa02441d6806c86071554036909a85b315541d6804f0c410afe23f8f1c856f068c37b427d88323ffa053c0a7131909a60d78add1e6106d620b80ce82a704cc0484137a062119a094d0bd140503de3e08cc8816703ec7868322814344547b3405d809a1882001c4b10966028438780030d76017413b80210b3208a436082350a3e113c8a0869101660c84845826908aa110c17d82dd0f26304461180ad246e299450d89112146291a050c51f00ba09dc227914100061b0438786bb0d2202cc134844321160c8422a80a118220b6407b80690966262424f810392d21d6c06140f78a3e017413b844f2282000c360870f0d761a44059908b0142110c19084550c0603dc60882d9210248dc11e8215026d03de97c90308143147c02e8277089e450400186c10e1e1aec34880b302a6110c373908b0d2a09a422a80ad11c606b415b888703c22d545c583cb0086127c2598be705ae085438786bb0d2a03dc91b8a1b14b6339452f40038a3e017413b844f02a6115431582692282110c24f84b30902317409484db036a06e40d98c110642077405080031586040c48941b580ba09dc22a844f093e18ac259812909b609a40da851f02a612148a0844311c646f409792a1073e000c17d86030fdd04a602e8443089e147c2408c5d07ba12cc13b8153090a09a48a08851237a04bc00182fb0251000e02e8443089e147c2408c5d07ba18fc13b802110c645043878c950a0e1adc3e09337044a000a134c27500b9093e2ad8ff281ef2964534891314d603dc4b741538042004400c8bef116502ce032807b97de0a3a032c5270371017628f870f00ba111421b807b037206cc0ed81dd030e062c0c280b3090a1f2484586bb1db6456c21982791f1601941c18ad4816712c428f807b0366062c0ee81db00ba111421b870f016621444348c53093e469418d40b3893e147c03d81b3031607740ed81b90642307c608805d088a008421b843d0e1e12cc26d80b30a7214c42a085e70d2627fc7a1874f0c56190c32e815305aa468411f85bf08660e1c0da8269049e2b8c582868f060509a64808945127e24d4248424f83f6332c1a989a116ba1e7c3a88730836b2bcc49d8b3125522ce20a9c51f00f606cc0ed805d087a11144b2843310d24692059c51f00f606cc0ed81b9183e01742228437087a02cc7ed8279031a1b0a03dc05d00f604bc28f8153036a076c892870f00ba10f4336931f086e1ac4219849f049e0634222827882a70174222872b00ba10f40a98445035a10dc5f786b711c6147c38785070382127c259848118ba4674434926f1e620564169919e8383125469a415380ba01ec21e84450e1e1b043e4908b0d760cdc0978d010d2a418c8ce84311e6244bc075c21f04f101ee21b843d088a1c3c24280430f92422c35d849f0d1a033447186e7025a418c876405d80ba0f1403d841b200d01ee02e8153066e1c3c0e086bb0dce422c3e4851f036630445cc80eb04d20f142308113002a0b640008177064201ec4608a4712da28f45318a2d241609f409e82be80f70f142308113002a0b6400082e1064211fc24e84b11c0a01ea134c05d078a) (ReplayFast.packedGroup 6 0x2fec0ee864884fb08d420c827d025e1b9c1d682b3184a310c1a4876b17bd1bc65298277121d1b9e0f386df809a15c4452427d84fa0acc61b441985662e8a13ec1dd0dbe0acc62141dd8ec604bc37381dd013e09f420c85311d9d1b7e0f385710de21b7c1598c2a8dbf0ae436f46f188fe04ba36fc2b318610d3e19e855523dd0b362968dce83ab004437886df069e07540cb89b505990756097804303aa07743c5c1b30ded0cf611b833d0f0f1214097476b986e13a4615433d8ed607540ee81b30dce0d3436f86bb067a19523b5cfe9025d1d8e1e2812e834f069c48388fa8ebf01f403f80268eb71dcc048474f87a6454a2b0c561007a084c39ac7710f62213a05bc70724cd02265dd80b70112097a1bdc37b026a27a2399cd0d02711cae214903c8df34bec03584628d631ac40d281a31c4d1ac68858f788d4f07c464c46878372423c37b411b86be046a342c1f91695189617b8625177119be3e086be8cbb37ec24282b31ca119263248403080e3e4c2428ebd05663f0a324c6491f1a10347d746538bfe119a324ceb1056612147db453b800209dc8bc44e98ab613a2170c3b505c111ee29d847a8c8f0dfc86b46338e1e1a3207ac04101e9188611c8762866b1ba4426424b839e092a191c3230a1e0cd230fc1ff0a1e3ec400091848c2f12e46674611a0663c1a2fbc56313ed11ee299847a8beb260c70945a38ebe45d2235cb9117e219a4809901d213507b62d1846a834f07b40f781f111fd06860d38e111c32068474143cd80820f3404245c9840222ca296c52d20a116ce0fe90f50165163e4fe84d3a3663c321c5ca49143a1904537407585663e6202ec05d1d4a3b1c2fa807482870134018855902860ebc2b887a91a3e3f2422f838b0eea17dc0fa8ffd1a4111de1d4898280eb01749a38ea480bb01741e38059082a3ad47608ec700ba3fa46ff89ef09d1016603a800100b20f920f1c477131101d602e823918aa01d42698ec1046e3a2472e8d971bfe078c76389ef08264aec1768a4889a708b402e41e380b203c423340759d8e01742b28385001a01d47558579093e0e8a03ac55b00ba15941c28011001e003462a8dff00b2312424f851d0a3e12c476087270b4e2fe42bd91ad09d239743b48eb50eea0fec26983f9255e10b415a8b9480bb01746cb81e31bfe01d420d810d17d201746cb81e31bfe01d420d8059021a0f96259846680eb017403a8d9683c701746cb8ec50aaa01041e48ec7235a1da43ba87b507ca163c75a8eab082a472c29785310a66044c02c84610856119c624849f09621474259851f010a08ac2bf8e5d03c62cbc95743e59d8e46b43b487b51d8a15541f244e98816023c8d689cf0b5a102c2e984e906210e0606b87ca80bb3b1c762838100ba3a221c0cec50b6637fc2a7806901221da43da858f1d560e041d68d1b02b6197c1e2887e8b673b140218059022213ec5d08eb51cca02443b487790ca6201a02ec22900b9016676380591b2e16cc75287631d8a0ebc2e480491bfd172602c87631d8a365c02e82291d1209d42e48e65237a1954149830500ed17262d980591b2e3a9476385f30b5e17d454f45b38b9237fc2d98e651d8e17cc13a92c31d6a102c4e845c98b66399413b8ba08b67180c7628ec70b5e01646cb85f30b6637fc54f806d0816184475545b384ee010c27d8eb51d8e16bc02c8d970be62a7c2038ec080b301d42e482391d8a185c02c8e5d00b63aac2b780470aaa17cc76385b31bfe00d43928c090b5e16b412b86208b67185c02d8eab0b6609dc20d88e28c2f01d430b8eab0b663b1c0208277010a17242f982750bfe187c6ff87250b5e16b4310ce6525863ad230fc41b019a32b425992fa8c2f09dc30b8dff007e01d42e492a1268e3a9420d84a50259185e03a85f30b924d1c75283491d6a274476345c98c2e172475246179d8e185c6ff84131d81185e1ff827711c60ffc8e585311d8e010413b8b9b1d820ffc0108c49080e3ad404f84531a0640dc21687951e62228a2e4c5c91d8116ce75282391d8a15542f983a90b662caa308c3491d6901d603a83c91d4916ce40d87b1231501d67638113074e260c02483ff080637fc03a8eb487274c643e54075807e4c5202ece5d009a15c4017855522e630243b487750f6a086c1c986111bfe402c752841b06923ad476383610b5a017423f8ec11d76101c91a84c30b6627b202ecdff20163a940218571009a00bc8b987690eea086c3b887330aaa3024625807500ba03c409e8d9f10be024c73246119cba0e4c01791730ed21ed42aa8ec70b1e3f5c752458f86923ad41f2c40b0b5a023c2e9831107ca13a476043938ae2013401791730ed21dd410d87710e661c6c0348eab07020eb468d806d0726409c2c78cbe8beb103476045c9881a3b1a2d8c945120224b4838893e8b5718ec830459983b640022a2c1b90ded06364b28f8b25ba0632293c78b01c513ee04f8f868977496c7e685a689371c4465044918f521ecc3d587750e6a19ba247cc9521c511a61e88460887b47d46af43bd98ba000c59043b98a9608948744383800225b21c0cd9705b23aaa1bac001004200fc85c885e86df098c11e43698936141a189c61106250d5e10a916886ab007c007824702c50ca60558c9505b50afe2b191b0839b0eec97c40f580b60ee4042407786aa1dc43d880771e2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fd41c6930d1a2d23ae1dd8037074e0f441e98d1d1ac22f3c1c79019070123a60898b9e86bb0ea41ae48e1a0320e3239ac3a90719016602c8d6c87bf1c6c3d4918a8727105c32b438f8ab2345202cc0591a0a04146ad43818a0a140c02783ab071d04ce201930a80b30164017855b026630148fc8fe91ace141438d87b51a62349c1a48d392616101c6ad413380ba46b43b487d9260e11fc6a5405997b6044c5ed813300b230141c08d05082a356c2748d3887030164602873500b246b4602413397b604cc11c8d6682672f6c02c8c050266341420891ad0ed21dc43da87b126122f9469c83a70752349c32b80a78146029a099c059180a00d42ad8c591ace0e0469c83491a4e04cc1158c70826715bc282850300a6084c099839487030164602850507260f8a02cc3df1a0a106c7f483c91ace016401c87cb1a72356c20383812615237601f84fa87bf0f7c69c87cb807e043427d43df8a0a14042d6840307be32343e548d985a60b2c818416580e20c7487d8164918f140c58184ff093e2c1a461c27714a522fe0008277130e2d2c21048b182d640c2457c1fb25b51d36000802100fe01f416c458b80020084218805b05b1071e019839e82d301c40fa880110061d443a18169038e0c7227ec03323e503760fc813f0c8a1bfc8fe9139214e20043fe804f10821f3409f864503f244e43a686ff23023f7c27e90a70c12162c01680dd21ed108e698804f08451e9e28f87a69153156c86482128b0f44942c3866e833f008413c85e9033d229613582789147068437b489f8e1e1afa44dc4850bd9226610f82789117222c02e8897853601da445c29d117d17b638786bb0d2e1b040018338843f17b410f46258dee07c40f7890e8127024c31248898126487a1b4c09306d116ae04985aa910f024c4c64269812609a2053c093014d22060498c888383024c0e04873812621ca35ec0930d79214e04988528c4f024c313430d81260c32285c0930a150c4e04983128f2f024c3cb40a581260292434c09322f9215604991508637024c18d484d81262f9a409c093196503fe04980fe9023024c84f480b812641823fbc09315151fa60498f7a8fbf024c7a147b381263b6a093c093024d1eae0498f308b6f024c2db47a781262d523c8c0931a7d1e1e0498c508c37024c30d46178126185a3b5c093192105ae049816a8ec7024c5de474981262fd2393c09317711b7604986dc8de7024c4794101812604021c4c093071100ce04980328ddf024c44b4677812619da311c0930c451b9e04988868dab024c3ef461981261e42309c0930e91179604987268b9b024c37945cb812618622bfc0930ddd0536049814c8a53024c36a4507812615fa273c0930a511306049850683d3024c0f4445f812609dc010901f0a5240ba21ed1bd20a510665f882a70fdd0d8614982a71ce50d46154805c865b209c273432583c249da18ec1f521fd04ae0959094836f0c7415e81b70dee0c94196434f8dc2304a0bed09d0b1a05f21a1c555221d0cf604987a685b3024c1008a7884b710a44054123a5f6194c219408982463a2c12d8e951fd237c474b91ad1d26048c745825b1d2a0f1c3b688230ee21fdc74b8089082613a4747841505b217cc233850f067a01743558baf09e61304731433d8246121474542d98eda208c74b81231d16172c242805c84b7048c74580891d2e096c6c48e93068637c48d684e90ed20cf4747871b082a0d2416c8e8d0be60d360458d3086873a4c12d8d89005e3a5c2ad81231d16106c8b987690eda0cf438d88231ffe468c298805d0d563fd474783491a06469c746433d82460f1474542d984b636240918e8b069201b4746427d808613ea12dc25b02463a2c74b841b082a37c474784e91d25096e0918e8b2462159c02e8e971d261b04355825b1be2104c53a425b9d2e048c74592310ace017412d8e8d0ade0104749847f1d220ae4747808909f5096e0918e8b2462022407a83c90a5e12948eb412398ea048c6c4825b04723a5212dc3a91d1a096c9a3412382463a541d78e970122260c309825b1d19048e0918e970ab2180c11b83d11cf219542b18679045a169c72c8579009a3a341d58be508be1ea417193488113022474b81111be2104c749425b9d2e048c74583491d1e101c74941239d2e10347494089822237c40448e8b0ac23a5a044c1111be2044c6c4802b000203c474b825b024625bc52481f7218246b43cd82730ee2411450e873b0bb20222091c1111be2044c6c4802b01e23a5c20a8e8f1d2616b409187370e7a1ed44148b9710aa3a44241805c84b709dc5388a5308a242ec54940158126005212cc2ed148d075609a81d483cf10ec47541dd80fa01fc4af41d585da39e209ec5e51fc104be3248f96812704bc2428093069a04f419d832b19be306c1558cae827b04bc2428c8281271e1c0ea827d012608d45ec4093869a0d446b580930b5e16b464382551a6d024e19e8d6501221da4017834d06a20774601813d1a6e024c12a8c86827b13a46ac409383ce0d3c19e8d65005e0134887825b04b202443b487751a421c6c09783431a6e0d24692835f05b2409c6988093027a07d460e41dd83ce013409781110836017442f8c8703ba11fc69b8d4906c2025c7e9427d869e0cf413e8235179a00bc6af843d04261db4411834f067a353c35588550b9a) (ReplayFast.packedGroup 6 0x2602c8085001208d40e48ba511e21ea43ec930709022f0a004c085000a001c02c850100122ecc65b81931976305c2408ccd19823374983400980120a9c5d24009810a001400482a7184d05fe2408d108013001c1e9810d006e01640bf8481054e001c0868021007e00246194085800a001c02c8231090a338c086813302e60214610423180b212145db420d806e05fa0e1c037019905fe086802102660efc01f817e8327027c1c9417f8f2a4ab4259858b25f5050e1d98b4882670efc02d92a08013001400385050a02140c1ff841711e21ea43da87d908e2002408b83e1004e016c685400580b212040a18153000a001c28084ff19da0ea41d58d41178608cc0868d4518be23cc3dd87b90fea1f140998d2b082e22140cb8d3b081a13d20a1c00502a6026c67681431a56351420181330f862f920a1c0050136001c04f84170286403c5e14143800a054c04d8ced07be0e0204dc48100b100de04c809b110d00160a980051842001498387db0f6e23cc62b8037046202161538cb0806f23cc62b850519f234c41158bb6800b00143d4871b0fb24c1c04240058a02140c01b930708e200146228c93187100de3ed87b7006e021639a88f3010a0bac1158c66810b0e045d240378fb61edc4798381010a00dc5e78ba904620a9c5d94037807602143ed87b711e600dc633822f054e331a01bc8f3046631ac649836c800f05fc10680370a0213fc1c6840f000e050c0d184f50fe21fd43ec87af260e213c1b883a70476348c1c78d448287070c11d820d00b218ac613842907764b841e68c0b188a2e940a18c3f093e064a003c17f041a103c1608007187e3114427835d0f51001e0bf820d081e1414280850309fe068c27a87f10ff21fd438d873d0f5e26bc2908395000e44421e6c3d3038608ec214849f24090e3661c820d02fe01642408d3b260e1c8c3d7884f1aa90db61c088f3179208cc631435d8e360e044798ba505d708cc60542c1841a154c0bf8037075223841b9423b82fe0bac11d93090f6a1ea4478820c84770bac106817f0a0213fc6968c2d034613d43fa87af11e1070e28084ff151a08ec0bf81c304ee0b0411d850509fe10e453d423b86ba13fc11d8a6e86bb0d7428284ff087629ea1aec20d06da0d741c6846507d210721c6c50509fe10d453d435d838605fc160c4ff039743bc53741c3838608341b6841d0a020d740e184ff07d210e45c38435168a0ffc16080590c561b4c36886c9094648545c441c386ba016431586d10a02070c0e586c90a0613fc0dc8c11064208ec5b08b5b031638bc444899f1286231c1ac87a30e8a0c7459a84ab16d240d4678435d8a0213fc2828b75155a016431586d1038606e47178321134e2c442518b7b05e633c2175c20d02fe10142078d2c8583140428184ff155a2d6c1f48b7e847708340bf8411081e3552106c15319fe33cc0bf850109fe104c10687f509ea068c610420d82fe1dbc8d641bf831623120bfcbe100b205fc3d487d9260e12045f9417f82a62fac01d8bf719262ffa0a9c48500b102161d488e10e4101660a9805909262f8202cc059056606fc042847f1fd201642808503188a30fc6198c390c1205fc8f28c2d0692309a0dfc08508fe016428084ff09262e946228c331872043498886ab02fe1f7461687f308a6065c27b4085837e0214018849300b20e3461c41bf80b20acc610408585d6054c02c808517d633fc6798bb702fe2374674417f880e05fa042c2c1010a2f2461c8d5505d600ec0df88dd1a5902161608059079a00ec1068bd500b200ec10682eb010a358411d82a71999021601f8059007608341ae8d2307a6016c0428173055633321e6c059007a0e361068c44858300f416042eb85d604440a988e885d7054c175838c841b157410642eb80620baa1c6c11117d50bae08882c180b215740a98bff17ee0836206885b261907265e4840d17a906fe09987c32391054e02c88ef0aae054c01b8411204640543d787f5071a34ec0a9805911de00dc2ab8411202a1ebc3fa838d0f521de4157829d19b2327443088f505fa31bc63f4153904a11fc47d88ef00b2054c69593110fba1fcc1c68d2c82a72094477815300b2140c27f841506920bac16081c9037e2d6c20988f8837f4bec1f988ff094a128c68888f318be08341e68d410aca15ec0df86990b4e17f426c43cd8a0a140c2b791b9072a2f0c02381130799072624f863302a6105447780590a0a070c0e481cb0a061efc5a98b73167a170c5b8827709660acc4a4816513491efe20a8349015a140c1f98443088a215c3df893f129e170c4a647bf8a0623ac5af86ab0f7d23ae0588a0d0b86282242bc4151fb62312160c5010a062a0c20a8349093e0b023dfc8ff1a750b06687850109fe2d8456c841309462e2425289ad1a2e0b04175d3190f7d0b0617581c303921b2428188f310ae0b048dc9156904b23bc02c88eb104923fe98893190fc120964128ced140e33ca412ccf3261a1fd441282af175e0a7466a8c7911ea323a47dc05911de102c28283e30f8e1fd498688f9856630e2479c5050a064732477cc4509270acc02c438f892610a41cf8aad00a2147c019438d88264c320a9c3a7071e0f141e883bb07a6338c67c8bb702a60e32475c41319e50e3e47583bb074e016401b838f06ba348a1c7c03708220e3c3d487af0e36)) (q (ReplayFast.packedGroup 6 0x10741ff801f223a084435281bb046a12047fc80f707fa16a4702934711523cea0ddc0ef004e04a42428044826f147c10540ef8376019490e8137003e187488e86b90d6e09ac372838d0cb60b4416780ef1f1609e48d58443097d03be11d903108b20f4c72081e90a0e09d4077426b8bfe09e48cd85ef047746ac23041bb80ca0ce490e801f0c3a447435c82c510aa17fc8d08463231e147c0f4413780ca487419c863f026d067e37485ff114a434a0b1c8550c3217fc8c74137803e187488e86b90d6e084425984b725f6194c233838d188221542e082cf085a22c203dc6210bc9007e30e828d2386354c00f8cb90251007e242863b0c3a0a3400891c3003e0cdc0dd911d0c5640a409b80270c4a01ec6268a49145e44b45394137851a03ae08a8107024d01ee108861d0c7e20ec1c691c3060a0a342428129223a1ae435b832100ca01ec77187630a3e082c30b84b702d6143409b407b8c7610b442885c1205e14a46ba84b3095e110c8a982fb0321009e31f86b90d6e187410880eb004e1b942f483de804f084430e86b70d7204a4242841d01d601ec11d911d0902067c7fc80270bbe182c42e8465003e028c443851f244a1e5c11e402780ca0ce40948485083a1ae407582110d6e31041f8838d0cb60b1c30e911d09023fe403d9227033e08ec1418163004e09e42279031097e05bc28340eb84761214094841d0c3a447435c86b70642084435291c3051a1df4182801f10ba0e3433b826b07d610b421c80eb205d09ae20e801f10ba00643a483fd0b5214e418f8617093e0bec8a9898908ca3f2c6a685f3049e2f0211dc129090a107430e911d0d721adc21a823b23860a343be8305003e21741fe86770a72098e250831e8477121409483d307a2107430e911d0d721adc240819f1ff208ec147801f10ba189c11e423b8252121430e911d09023fe420e819f096e11241e983d10d720194105823d10aa1e5c051885c836b258c177895a825304a430e806504fe0a340f6830504f21ae435b8761042240bc40781b50b8107b609486b9042207b41c685090bc240ba0f6c065025209fc108861d051a033c182841703d9067e35c86b70422143416785b7205d04a630e806504fe0a3a07bc6b90d6e1b9443b8ea880f720ec1f58c4080cb187403d8337051e03dc032841717dd019603d833701ee41cc30e828f0022006400f828b10c24ccc88e86b90d6e084403285c903a621741c68627059e09c413c8129117640c42259152825301ec19b861d00ca074c999828f003e03dc42e907305160e34167827104f2196c00880190422172431d8003087e12fa07bc07b0c3a0cdc147828b0032007c35c86b702520b1c31386bd01ee08ec31f819e847718741088e2c81ef09b407b918e8253187403d833705160a3c0a78019003e04a45f787ab04760e3416d826b231e10e4077423b80f60cdc30e828f003e0a2c0a781290f56060410881ed8c7e32520c0c265049904a603d861d066e0a3c008828b029e006400f86b90d6e18ec10885c9030210742b3812910da0b3c64a9153049a09d42f2823c830301ec19b861d00ca074c1478011003208442e4828b029e007c31d80030c7e04a4374865b192a196412682750302169c2ce8ca88303007c12689c306dd04a630e8211071a0b6c2ef88a480f718fc03d40f78bc603ba03dc1b900f61c3443a91c300f61c3443a8583266e187410891250cde02b431d80030fbe0a3c100917f05be09d45f781e70896373c8dd8da120a215ac29680f715d217c207bd0b714aa249c828407b837201ec13c841701ee098c13291250cda0efc06380c10c3a0844094824916ae152c31d80030c3a060423286c3073212fa0c0c21103da0eec5074129a66e4494336807b082e03dc1df86f504f2099406383ff015a18ec001861d042218ac147828b10c21f7c00c823b017a07ac16f8129086a12840c0851b216e200c3a183470eae2c3c8c6892e868f2c548c68936830318ec001856b0c76000c31581810c22332c3d186cf0c8a1d143ea8b6f12960e045c1418180062c4458c8ae5077a24cc59389910bae036c09f8645068e060434783a8825318ac1b8812914a221243bb8dce825325544d98b29171a2d34038812886e342dc1b840f784f219b430e82110b06087c07b407ba24a000c30e821100f644a443a885f002209e499b82630492152c14680bd046e283c879846680f7187403d440581b216ca201c42f07390fce000827887bf177c13c43cda1064cdc2c1874c877f21d46804005800a367a1d4c0051f290e560028ff087270014394438f800a20e21c6c6b90d6e13021c0c0db084a27ac07d83d7070e02b4448886d16b50dc670283230c5629445298a5502fa1d5c52384a114990db63978a5086bb0204156836485d708040d98c1103b61d3484342c18e1618e2134c04d0ae2124211dc14b05b108ce4b49021018508c621881e8839309d424d41938ada254a0bfc91b02a700044bb409b8fde373a042c2f7136901660d682688063299c490807112f9002624a825a800b002400283c100b2001e2b185790cf21d92002c0051a2e001402c817f000a002469180071fd2338c20688f10f521f649838c2680130024018815319f2308404d8ced260e1d6c3f0403180b202146a88c3f006212046a04031801200c498387230f5e324c6b04085a016) (ReplayFast.packedGroup 6 0x39fc1a48e7d235a1da438d80111d0a093c6c390271a6203c404540119d0e06046f78e83027613a473f83491cfa0d7c8d687690eea156c11681491cae00448b38573255e095c1408e6104aa457c147c47f23310a0615a87790b5e31bc3b382fd0502181c1488e66827704ec1e28e7a830306047f4841b1d0a0f148d1805d08fe012a142c09f0836010c812404b8c563a1c20d804b1b0e0f2412c404b9d0201740258e7d050a0ecc1a48e7f0b5a3a0430483630a9e1ed43b385711cae4be420f92351d05012e1d6856f009e0a1438d804b0ff6398420f82971cfe0ae474142858ed2024212cc10b022904ee1d38e870276260a127ce87049e105473f84e91d05093e74292310ace017401a83c90a9e45cc3b7882b08fe3a0c740841313ea1aac30486310467163452c42318c060afa0c0ce7b1d0e0414741414f860a209c04e8cd10a820604147911d0fbe00440a78101119d08be0b18ffa844b0f0415f420f94fe25c41798a4a839307ec0fa896a835744bc02c417f897a341a081ce050c761c2c16f800311b6422c2c4810304ee05fc29a886f0ffe261c2ec88be82ff381431d82df0581040e01082c0813704fc0fa8071084d020653784ef14e900de51f90ba803709dc2e885890c1608dc00d803708a206ac32a832104ee03c40408b4b02fe2944176854281032a4c85d8a52803708dc13b860b0ba2162400084450bde10ec04d869d0caa0c840408b6700362ada04dc2770bce0444222842b046e182c0838001013621bc7d8810303924a2c2d090d5050907260b18e16835700040818fb104ee182c08881070f920a1204dc3ff0136040e11b82770c16195204dd2fb0bde17442c4832101362d2c52885890d66288a04dc32125f610ac2f382770c16044446190bb11ee1f244288b8f230e4a2c35a85a108f62e1a040cb4b21762c2201bc27304ee4a0425892fa80372d2c3598b06803312e425a82770036006404c809b020609d430187110bfe06ac37080370392020496982770036006404c80cf04ea02b4112820f08863e241b240818036006413b80990c06026c5f882770036006404c809b0c06374401bc2770036006404c809b0c06020401b8bf0810309dc01087110036180c00c80990bfe08bc0568275096a0c84040820f841e08c4523422f9022236c2b4822906f10206056801b0032180c13a8277019e1c4404d8099096a040c2ff81ab0cc20c8411781af17de110c2538f891102056417b8080806f0c8413a87110c06040c13b8019013617fc00d8099035619842f980ad172219a401c85af049e12c41188a1914a200dc4874231a1761bf45118cc5123508be95e82770be611ac112caf312762abc85d8cc5166a1bf40018b3a81030204153889c8393180c388863b0b4a0b24114888c83571b943938a150479040e00c827711c5026602183c509f6033425880990245026e1e98114806f1bec20240198032026c01b40198cf6006204dc103045e026a081c4b9046a106c13a801b0872113c2258603003217fc0d5888d0e2201a431d841704ee00840568e410212458499b85190ce218f4251831910260cac08188c1084226147b0897f159a41a427041ab84ea198433b4037813640c200cc01b0836180c2ff8019006e08a404d40378ad21c4413b8021111a0de481882f70ad21c4413b80210cea329419d86231cd1006620d86030872105c225856904ea17fc3888277046a1a0c328864d006e10f4075854916ca062400c81ab136a4c8a064cfe71261026e30185ff0c0a006c20d8439082e113c2258277004209d411580c90c7618f433884a3097207241128ca506560cec29e809b041b09644b641c983920c8410688c11a9908363f782330841072604d8dd31181032613b84bd0392003400b80190192433440540858e262944031c703115d006e031827711c612d403184b10946259413b8653041a1c448188bef00360214818867b1cd1006e0318277019e09d417b82f9035e06b400d82310dcd018e25182c70cf6106c21c841708964284031801925f21c442bf9289073a1344405861b23261a548628b16858f112c21c92f904ee40c409982b1895a4812145c5ff098109c62db84170e5509b63748cad01824bea02ac055086509ae26086990f6500be01792b8847712147e2420b898e1cdc8e941d7924631a482341c385663aca0ddc9cb22560caa084ce41007e4a843de81090a0d067e24e84310649058e1538350827710347414115807e070a07bcf91245d03ae04e9160815716e483986c280f30444000863b05f601e408a81070a1501e600f863b04e6121413b82df0c5603ac912869722561bdc44f8079089a15ac64b91bb07623d7c158407980020bec00f89f910a222542208429112212fa014ce9f1d46104c6f940279a0e12fa00fc027003e187488e86b90d6e0c84108811301d6044408a8107244a075c0f48797066e0b44240838d1ff200a422683c518a60114055402982ae000413b860b0de600a492a84be805304ec17e800104ee03c4222845107ea121442880ab005201e41bd899681df21cc2304027803e187488e86b901de009c008922503ae03dc0b1819f071a0b3c09484b3096e119403f903082533e2c0f340f78c3a03bc013801103ae04a4242841d00ca007c88e813701ee10b4215859103cd03de30e80ef004e00a40078129090a))) (q (q (ReplayFast.packedGroup 6 0x3dac378416982d2449a146ca7104ee244a140c0c7008909b651a9043145509ae09a8472849f18ec16042338e061bfc529420b83461512090c235024107ce544897b123e299404d8a7e8387022415392a480ab016c02a41b188ca119c1f684328303052c6a9414981621bda096c61f0d42278a093c2a505460172092c415001d048e8248205263e412c0d8411f93120bec083cf532096227205bcdd5132e2cdc59c8af3166202dc09f86450e5a1e7c31587e524ea121a072c5390a621d9200dc01b238e006c0108603078e3fa407281b9067606240c081b30bde081423240e58cf21a0408f401b9fd219e4340811d0d961952009cc112101003e30181070962041c2cd83c708ce006c97d8565070a004c007800d02460e8c072867d0ce609aa091c4a3020d047669481b8821f47445134107890a08dc1e385650eca15e492d8bf9070a003c7f4811d0bda08dc7f48485021e041c1838654823b119c9a983fb1e02047408fc3410ca90476360828f0671043e8e38565078e0e14007846708c21d942bc857724b62fe405586c307f6147481540ef87f6133c28a885881d304948d640cd8566387a04cc67f0e2d02463248fc080870f1408881150085012e26083090c25010e673804308fe0a1487e40438016121423f8ce7021e012c1e5804301320444066808701d201747d18de51f763f0c08e803906be013c8f3809081d30acc6c88ea71d7a0eb446f806c8133339c07493370086002c08880990fee0334102820104da4912074cfff0a6240dc005848508fe339c08783cb008603a40888ba1067603bc18492370c5d03be0f081110246044424f84b30a3a213408f84c10bfe03bc13c411f85a60b2c11e410f9ffe14c402187c90d82317400180e9206e078421992fa81173a1c1598f5a80970f2c2428255011607840e88fff0a661214025805d054e3d6c14d86eb00ed012e23f848503c207447ff85330566235c0b18127051a0b14025408b890a010c045811f01d31e440d787f68117010c08780ce80170ed4242800b0116010c7ff852f225e03a408f410f821e1daa08fc1f300ba0ab47c0410186923dd205ac2ad055e0172045c47f0016121408080b51f7e157c7228eb903460d240458faa816b0ed40058485020202d4140814911aa093c08f825505a2107c1a481c3011e130c16d83e0823f002c24284090692070a05ac00b090a235424283b5001611fc0808489023e3f2c252849f049e0d240e1808f0812130c105805d025a04740d190fd098e2ccc4ce873700e202d2105c4c30812023c304846f0fba1f141f0841f25f5070e0e18fb8823f0ed4080800b090a472c020805b052e14dc148811f025b394c15b805c823f0acc15482351d0d040600584851f8a0acc75f400b8016044c14b40e9a19e1b7408083a1019a033c07487aa80170ed408f8fff0a5e010c00590cf225e016408080ce8243121432a400b876a121423f811f05a2107c090820b03e60d2402e800b055a3dd2005c039023a010c2d684c3246a1f1c3918471091204b4023800b012e0ab43318eee841707cc02e82ad1ef907ce15782b3011104ee1598d908243048402e82ad1eed048615982af1d21047e16782c9076a3f2c0a4848506920b4420f82b903e6047c02e811d0346082c0d18fb71bba155404891450ee204ec0388a58823f0e1c2ab8609023e0acc7588d8f01221dbc4fa882b046604820f9c1f31c86360472882db246907ce5368387023e0acc163411f8d5618242d684c3246a1f1c3da882b0e461fd440f812108ea11bc27984f90b8a191408f81f322710ae615c82bf1bca3ecc7e183e305b7400c04842bfa35a1da43da83e3057d0b3e23f8485059e3adc1598fba859f121423f82cf06923eb41598eac859f121423f84e9059d0b461da82e125f50b3e72382b31bed0b2624282c90572102c1a48eaf05663eca164c40708260b1c15983491c850b1e1a48df4857f0acc1a48eae857337e41598e4c852f0ed407a84a505010a4610188b28503472c29791d682930ed42b2857902921d9400684a3236909567e382b31d85093e6ca82b31bd508b627584de83031a7c36a413b8e761d2c0d184130e6503f606c80fd209e406a09cc3d5202503fe2ad85d2805b00b4068c2b30021027e0088485056600b632a802d1b7600447aa80391eb6156c020811304563b5c84d87690ee21dd439d809f1e9a0d2427d8f451c3e358c8b381a304ae47049618eea813f3d6c2ad83c90226426c3b68823080e04ec80b841b021217cc1f2402d8caa0f14008802d1eaa027c7ac8fe91c3e068c0688f4d0812474c39b87b50fb211fc7a7811d0cc9034623f8f4f023a03447aa8fe91c3e068c0168f5b1fde156c6b18771228a1d2c038813881a310547f48f5b1ac6296204fc3c51eaa00442aa81811e8a0eb404f813b01220c0c8138f4d0ed217cc07884150e360d3204fc0111eaa0f142aa81811e8a0eb4021841b16923d6c298853708fe08b46a1809f206e340c0689199085a06bc62787ab0dae1e7407f888a845b3d3c7aa8f4d080e130c59984d721fa044457b418186923d3409d841b169214bc897805919cd04ee70f81a3011710242e940119d0606046f780111cf6103c9a34011830237bc7418e8709d239fc1a48e7d01161054008408b8be6180c742824f00da361a008ce87030237bc741813b09d2) (ReplayFast.packedGroup 6 0x38c25f40a981f602b411c8603015600840038481090a107423283e9007a10b42b1867924b606c411885770af60ffc3158589046e011443c847921861e54843806725ae04c40f58133015219ac42481a1108e1a6c4f1880506c903ee2408603007a19e405580210ac6039407d80d5047207140d284bf01c605540a884650c0600f433c80ab0042158c92d8485000e0dec1f68c2e838b03ec06a82370c0602ac23286030cf2001c01e84850ac6496c072924b03a20ffc1bd80a9175a17d2054c6790c0602ac3158589015103ee0e280fa8153248c05492ed13f90716301920c81f7069430180ab08ca08c42bb86790af61214055800707da03ec11b8239082e011443c82e0834b1204301803d0cf202ac010856324b60394232843303a6078407192d70389060e30180ab04f103ee00385630cf202ac0108603007a120420b83ed01ca121431585890cd603ec11c88450d9e191411b88310bf601145d68527168503ee31585890cce211c3a2800707da08c4301803d0cf215ec24280ab07fe105c2168239046e03ec0fb8e031c262eb4457818281f700842c4804508f21e5496b81eb1ede03ec499411f9b160a6c6d240ab823e1204003845104ee00f400086790156343c0e2411f800e03141aa81b88157000411b8679131202ac1d3831f0222228a055c481090a08dc33c800113120044003845107fe1bdc34d81a503460e0419c919904d5001e11b835507a202ac13b8679046209cc000857b0aee12147848007088a000c15e911f093e17dc16b811f15861bdc4b78a3f03a9001e33c83d1000e08c42ba853f01ca02ac13b83551e121204000856326a6071444880e3131207640e78ff9206e228a1aac3d1063d03be0888f008157180c23483d10cf208c42b1857501ca15ec00384670a3a01ec1c791c701560d54077438f87a2001c36191c686d7449427343458a4a366a0fbc36b068a10546da81f71b650dae1b5800f268e36ba1b5cdb907fe003c6d7840d1b690d1614f8dae83ef3fa46b984e91b71013e0fb90d1009e1bf41a292f323fe1cb4322855123da15bc31688170e3a1c6c3b3836b0ff6176c1c743b585f60cec42a879287672a0c8388974876301341a14205868208141cc43ab943629844b6891114ce03640fc901112610c3602d830c832b065434b89ca859b15941db8aa0812718ec36080210f920b0411a80932286000c31d802105820be416f82cc8753000c31d86030bfe1b040bf82df046a024c17c82cd22850e860ed911287331f8c0d9410b821603aa1c5c38b191636a21c5c3ab075e3c5a1c0d0290c0109be471826e86f7105c2194371865e4ca20fbc1f7115a32620baca3102ea29fa1b7cd5711050d9628d84cd0e0213121a8c5bd13310d3e2ad92be816f02dc37b434d85e62db2192cab512de2a8c8388ab8855300044c440d3869e25e419280d3069a2a62069c0d3032e0d4453884b105510d361798a52864b0d34069835114e20d3c4bc8325150e0d9448e84af14c601c439887530e863e9a1b2c4b108ae2a641a78979064a2a1c531907114a50d36069819706a229c4154ca9309da0aa2069ca53069e034c176897881a7034c54c834d06ca2a6a1a6c6f700060d321b2c36509622a4a1b2c351028229c2069c325150e0d3c4bc8a5303ee41c439682f31932298c315879f0fca497c0694351869e25e41a88a930dda294a154ca53055242621a8c3510892298a1a8c34f12f20c945438451086e247404d8a7c869f12cc549834f14a642d43d188050002247491784b915310d3e5498a531b6e0c841e682a8864b0c942528978869b42dc5494347846e460a192c4a3064a127c54943259532416440487a525d2294a154c7cf14a501de44582a900ed097e41e877b04bd0c7e33c82311e1215dc2ba838c813b027435e431b8966294218bcdcb062d0c666908d311dbd02ce19190510ad646ec06c80b30e86200c3d0922f1932294218bcd7b1b92378a183cf631db21b7c6de4303880e4c1217fc60d10d10bf629e82a10fdd0b96214841c85c74b0c71f42e18b1e248a105c0ad041503fe20580fe85b7106c021400987760022169c55b20250a5636b834e83a3233414a41c18dc207020e7c1d1039d049e0938e2a844b15f42014133803e14aa01ec579044900be01e802e821b043409940a583b60292168c1af1101062e0c5831a852b0bd41dc41c18db207020e7c1e110a502960e780a480ef017403b829511150b3e0a4891e8593197405f42c78df649aa15dcf2f05763b9a15cc2b70572292453790bf216d0afe1c5828c857312cc301844304ea17cc15b896f14e629a41468a49143a072406d82f3193217743d1879b0e8a41141308215047a01a471e42b7890a12c422d8654855f121400a40a981522b241728b2c8547262c4968b0315e607d406c813f02c90a5e4b182ed13c90a461768a56851f193c2cb8f02843b21f4528416986160d02090c3410241056e38585aa817b1bec352815b051e01c488d912719f605a45df8317100602b416f8e0505da292c37b874314560c7432880d9143217bc05e821d235e3f74911934a851f1bec0fc828f05be0b8c1768a2b121e1bc48fe87fd208a0a5c524827314320a4421d8a4a852340b493482151b450a3e0fc850f051e4bd4828829114920a5e2e1848d04e62862148c2ff0dee1a94062811c851f)) (q (ReplayFast.packedGroup 6 0x18ac05e80dd04ee019c00e8081001e023c00089b1171a1cb45c1811100e63d4a05ec067017a18ac06e801d011e00044bb8a950e5a2a14000808f12ee110403380790102003c088827300e6054a06ec067216e0072033c079003a02040478001020637f469e8067018b1f3c47240bd817a01e4047801d000209dc85b818302ce25bc59a80e916d102f600082df011e007413b90b701a629844bb8a950eee1ce203cc081000202f40818079003a1f3c85d40bd803a42dc03cc27701a6020408980c5017a10ec2268081011e044c000801505f601e425f8793039a2242062c081089a023c00080dd01e2055c0788001011e020406e844d001e044c0cb9079018a1074839812701f625dc0b0815481e30004047808101ba10ec31d817f1eba04c44bb40dd884237f4438824e803b023c5288001003a25aa066c6bf032a022205ec63b00290076040800f04ee034c38280bd1456007452a8f830dee080c31d8111116a1f248a7815a817b09dc06981f9010202f43288273143217645a5858905ee495205ec2b504ee034c0fc800101e2381452a817d148e110413981f9149641643fe87cd208a05f44538a1921e240b406e85948103020400080bd034225f419880cc8343020417680bd8342023c0008a4914a225ac52b844d017a083208ec2ed12ed0206040844d023a272c0478001038a1bdc6ec8a5114ae13bc0de41c5801e0204088841d07ae0004047811d1f62272c1a987a30faa020421d90bb14f6406c1398a22810304744e5808f03421bdc040837c823b044408e41b59396062419541a187fe023c000827701a606840e281b50c56073c0e8896b12ee25449a741d187fe0bb45288dbf03f21abc36685f8839f295c176897c838b09dc069853b0b860a420dec0bd250506d60d083ff011e00040da92fb041a06f415280cd05da294405e8a56837b003c0898253022210a41b341b58342000425a8e048343060c08980150002068417b91be834b091c35e41a185be044c00a862b011e000413b80d3034242140d28a95028229520d2c1b514a206944b541b58baa0cc486c41a589d60c04367848a834309dc069808f0b8642120c1c00f0369059e5b390b71611055e7d880fa82a729445118a7b14de059c3148e1682631624342883714a1049e6dc8daf068a35ca039c001067a0bec03c82290f25003e007841b000201cc24280770caa084422e82c11c0a00b2007c3c5001d03be4b781350ded0336047800120de054a007c00f00e7044c157400f811e003c0008277090a033425f82b7097a009c03980d301de049c098823b05563afa093c485024d03be3cc86f701de08b45fe8a8c819b055c25182a900e7010c0898fcb090a002c04792fb083e003c078808b00220114066832100e6104c6ba40739ea23cfc03984231b69055e005808f0002055c2518d68811f127c25881a1011e060c0d28273088a044c11e8215000209dc069810f041e0384816877f0f062a243ea91708363043c2cf820e834306840d2811108ae111422881b104b60e741cf852f001a0e1470b41b18306044c0d2808f0fde06840398111090a0044066841301150686258800108a225bc13b81b103420d3458441a1800211440d8888312de060c0d28273088a09dc8528aa316022c2c07081a106ae1dfa0d8c451030600044b7827714e6034c52480e987de059a047c451000209dc2c484b1011e25bc53980d30e722922047c4570962039422884450412023c27e8207001e4d02047c277096211440078589034a09cc08884450002023c0de885107ae034c087820f0db61c1c1198a54811f114400781b1030606941398111088a044c07881c5175a2f040749149143a29a404792c4838b09dc22b84b108a211140008883068e1a2a0dec00f1ea5060e2288457030629620dac1111ea5060e0c181110962115c0d2800110fe3d4a0c1c11108a2115c25881a5000221fc008848504ee022c066840b11da104c0c18f468363086400392bc834b115c0d28113002a18ac33d8383093e291c52e872d14c9069624f8113002a115c22884850cf608dc088844504ee069412d88190d1506960888113002a115c228848510a219ec22282770d1506861798b09160620bc580415584ee034c000844d08a205540de80fa83071c3c319844508a24b3c35d415584ee034c6d08867043905461f386f68263415c2e190bb14ad03ee2b58dcf02fa294495983ef0ad502ae15382931ce902a66f384131bc1019e0da82f1052d01160dc88a2807b07ec0ff891a800f0f4411b85630cf200f428e807b0306095c301924b01ca121400383ff21520c7c35280030d2e065419682bb007a08c433c84b30af6039430180ab0042158c16f89890bee3dca01ec6790ac608c42bb84810c0600f4055802101ca08dc11c80e324b6121407d81b1008a11e43ca857b00ce421c0988133218621e40548151142627f40d041518cf2158c11885770902180c01e80ab0042039411b823901c6496c24280fb0362011423c87950af6019c8438131026609ec96b81eb2186149c43c80a9249642a48e1869709821bd428d88010f1205440d089d682a319e411c80ab0c0600f42b18021090203941188577046e038c92d848501f606c4022857b10f240a207dc5630cf202ac0108603007a120407282370472038c92d800706f61192071c1e11282) (ReplayFast.packedGroup 6 0x4c9c469847c81831c3413a80eb04ee10e418580c1035e06b402f814d038d049e3018277021208ac11a80551e0503ae088841b082e013c386843904ea09dc0f686b70b9603ac06081af035a049c0908131846a030a093c57f00be0da2090c603022903ae35b827703da180c027870d01be1d2431f833901d604565f8811385360e2c7898f0f075a3692075c2770042042411a8cb501d6123c288411184ee00844314107864615ac8288da10a5a0db42d190588103052c0619080809f02040838e15009e12cc6e7404f820e29945238e1504ee24440fd8c990f4620143cf88410fca1d443d285f312da013c82c8a5d093e2982040c107148e385413b8111088609d4089844f19fa2444532808100c5044e0018a668223298452381071c2a42da083c4b11aba4b4c13b83a9028d013e0278363102903d616f908302050196865833700ca1b02070c00108cd03260c488c480e7001c11e403b811200ec05680c88077389c01d8f7f05b603d201dc001007609f49a38f62807700ec16d8f62807701cc0448f791dda3dfc3248f7119b600ec1bb87a90f5a1ed44118c1523aa132c2648779012e15642d68bc7190a091440385d70d5203847f58395106a20b43ea90450f1e43ac13091950c1e046a07acf63081a3de2064c6b10a8901ce7bf800117423d8c0828f7880ab01a400680c300aa01cc064827704ea189437b80e901ea1c7c52492c714e503d613b80f5123e2954513870901b2151a07ac4ed04ee17cc380851710061d0c7d386f112464b1a074c91b13fa29445118bd3152901ce0648055070e030c006827700d210e4039862504ee09d407a80e914a203de3818a9481eb09dc2f980f520ea1bc4963891e81eb1cfc3a187cd0f4240cc8784073887234cc2c092f900aa003413b806903ae03d44fe405580e60152064c22b1125030e064807d04ee008403f887b01060034083843901ee09d4061410781ee03240418277022903de064807d04ee008403f85c881eb09d406ec1fd01ba153491782e91006265450c40cb83fa44dc71e40c987a6015a061c20104ee008497d90b90dcd02f6252896480e7015c21c82b080af01a413b800d04ea015c05e827700e60424190805704ea08ac0068069097e45a404f82770646180c2f98f53057e107421c83d7024e15ac6d0905104da1cbc6ed407384ee015c0398069001a09d405ec3231bfa043c82380f701b901ce13b800d00ae09d402280ad0165015e00c82770c06009c38882751c820034034805723f603d403981e71de23e3c05e90851b4241448dd80d926a20eac3aa8a50817b0c8c83590930842032483a405784ee08ac147860322a617fc02b871104ee0084372934b097a18f414a861280af09dc13a8603004e008400684a303ce093c034880d12d2030c51986fd00ae4924074405788420b9c2a640558c06009a028c027001a09dc02191cb001614c497d8653013e01542cc83a1110e10cc0b5805107f50156242860506160482028c00d03c5009e006827725f6194c0289231017a14c425186e1097211fc013883f1c8201541fd8c4f0241014625c800d04ea17cc03482bf00a2003413b822b22a609dc388865300ae19c400c92fb00423be421485b70c69015e3418651136a01da028c0191ea6010613a800d0be601a415f400d8966010422a844f088609dc720800d00a2032c4b785f3093e015a065c2771ea62274083803f01963e242408c4e80a3003413b84550c063904020844f08861c54115826f00a221442e783f907ee195c24085310b6e16ec26c867103b238544c482d5026606dc7ea8f610112082c7104051889e09dc22a826f04ea180c28f84430962014202bca5914d20a3404d8a6a80a325bc6ea888306de0c942d88f8f069603640fa831d0e7e01440af839302ee141c3c5819b0332344a028c96f1baa16c40fa80d905460594179813f16b90036221845500ae003438a827704ea180c7208041089e01a413781131ea601444b785ff04561b948b483250b6203640fa831d0e821d448688a6a80af003422182770e2a115413a8e410c06010422785f300d209bc0898f5312de014435d8a2f149229d466b828c80a312f408885bb07f1003600684b11311003638a827708aa09d47208041089e110c00692a100a2173c42885ff06fe1b9426d405184ee115400692a1008239042218603089e1c5402883f90b6e194470240518e2a09dc010856910a2325434184da801b09dc22a8603008215a413a8e410e9e147c22784430042003411180570a0e0a1c8b487f71716121c32380510651010622a844f088609dc30192310572010423f809f0a6212cc258849f04ea3854720822b07f2262443c86e109aa043c10781f3208e072407c83d907661d72093c91114b603e450d41138226385c52c411384ee0f5c523891114b6286c0fd80f8822317cc70b8a6914920a345028a7281f303f40ce859e81e31bc452b80f903fa3f9c88340e994a2246c3e88a7a81bb295448f8a950c82289a05ec711236d023e0589132804b00947d083af1f09020606c80db156101e61e181cd206101ce1e184c1092a0c32033c1c3054200761568010802b157c1a7400f858a3b8a000c001003a42dc03c8001001e023c537400180e60204000810300ce1c2c185400f80e6003c0898111002a3d4a039c0810c7601e4047800113f2)))) (q (q (q (ReplayFast.packedGroup 6 0x1c944ea8ed50ed207bc2b887750f6a0f8c8908e3d022e41948b3401d813e05b43e5801d1dd2023408d813d0181046e3e58f52822f0d7c01a822b19463b543b4805302361de43ba83cf0436181c71a8117056a4032046cf3b0b5e1f2c709808d04ae2324121401d813e06148f5801d1e4d061604f8184830f2e7418141859df605ee14d801082f315c41158ed482e7020c0c9416d845e05b42428dae82db36e40828db48123192432e809108123ed20aec0d902f605e412f413997e2306437b81a3004904b6965816a81070e9c0414121896a020e385863b01260c2a02ac08300a9023e0f7808e82170dd40854113864206da052c1e1033d02560ea8ce6810b0e9c02f84b304020214352809501c205dc1ff81b903a6223c0d9907319a6029420e85a9090a089c088805d062248aa088c2b3112d025604283a70126017c11b82df096608040708177082e223c17a822907e604a436186e302ba1264069858d0ad502161d3805f0402021404a841b073102561d38112810b0e9c02f84b301c208a417a84b3074e017c25c871702e60a0402f80c102da12cc0bb812901da17bc30c884303ce0c541a88f9d073615043f4405f80be06e4025809480cb1814145405f8c0612cc02f84b900961c3403292fb0bc608040d98e2f0b320bd410084a50712062c219800b090e186c35b87e880cb080430184b300be012c0d98187030a30442cc870d00ca12e42f982df032e0ffc21c805905ea1d3413a8fcb051209342528111010a172c35b84850fd20482042c5f3044e23445d5854f02720212032c065012b180c02fc05f064206d4435405f825a080419d818903660bd42f98059012a06f43d585cd0872106c30285ff026209d40fc805f136a0452096c583266e1d340dc803b266e160c06780890be6080402c82f5075e0bfc16d8ed0825741b40954057846a015a06ac1950c3e035409641ad826e07a20d0c8ab0205064e0ff8a72829709d48ef413d8be63cec7748fa51c25044e25980e081ab07ec0a5409d8cda07b204cc2991cd501ae673809900ca000c04a806b018208a40a183bb1f39026604a806b0182026433d833b132612bc2409199206e0eec3618142813302542578043046e15a404a806b0182339c0d680990776079409e81d301da10cc30d84470b7e07343b1409599ce01ac060814701da1eac0e985ef01c206b4223851d0ec60b2c04e406b846e068411a8ce7035a06bc13a86050bfe0b6c035844308aa07dc02787a717e20c4c089406b85b600640258237046a339c06a806b009e4bec0ae8095004905760d684310f56186426e409585be2e4404a86ab210901ae16d806b01ab006413a80ad05be0354075c4b70165035600c804b13260cec6738481233240dc78482db0bfe08dc11a80ad05be013c97d81ab0866009406a815d210a15ac031819280030004075408580020212083c001020d0196000806481d3000407440e38002226201ec0010079008601080e280bf000402f420380421d7a049c001012502ce00080b283ff0004167412d800204b20fcc00124750426000810883ef00044ab4137800204da018c001006107d6000862483e7000445241ed8042161a0e5c001039507ae01082c083cf008416c41a78002069a09ec0010279077601081dc83cb000437c41e38002466a0ecc0010a59075e00085b0814f000405341d580020b420c8c0010321074e00091a083a3000419141cf80022ba20aec00102b9073601083968393000413f41c7800243ba0e2c0012081070e0009046837b008485c41a18002238a0cec0011245066e000905081bf000406f4199804231020cac0010d41063e010818e8307008441d417f804220820bec0210f8105de000846482d7000449041678002246a0b2c00111f90586000890e82bf000448f415b8002242a0abc00112290556000891082a7000448c414d8002245a0a5c0011211051e00084608287000423141338002244a010c0010041049e4e581950d7d03d61598f3c815702ac5ee40dd800201a449180dd13f903ae1cf84a908c9033e3438dc505b637040828dbc8183000413c4059809e298a025c04b1bae1a54060836b206e1b04386866d04ee008430180cf0006016411480eb0ace050c2c340eb85be0d7474d405984ee03040258603019e0dac6eb82750d2a40dc05680c3047a03d410a8043113a244c50e82171491012e02c80c104ee2fbc38680eb21161f24025807681d701643018019018209dc06780c3047a000c471870d04ea07b435b8a150a1a020480484bf087e0b4446c845e80b303ac35b870d018209dc0678003024e04cc13b88e304ea1bbc02c843f05a2125c1d240598dde06b40d792fb0de601642148334826709dc11a81ed0c0604cc08a804e826709dc06781ad11c609d411a843f05a2255c30c85ff237e23641c641278182010a075c0c10452010c06082770c06407c067869100062fbc34a80210e1a15a44ff837907764bec2f591008183112c3018019087209d4227841b018203ac97c8127047a01540864127815a09dc16f8085a0a246ec2b58ae9010903ae301804f01d608d46e940eb8c0644941b586c1009e09dc01080eb04563c0c81740eb8c060bf2060c6030836013c3868277004203ac845856913fe049c060837904520792060c70d01d6106c80f86910d1a113c00c80c1090e) (ReplayFast.packedGroup 6 0xdc51480d9216e0b7c320803109a602b445540378096024c01a810700be22aa01ac2df0341009e0128197018a110c0b3800b08862a5c221843f009e020c07b81970f9e10e42218197039609d46628a22804b10e42218a6f087229240058a751b6e009c21f8439009e009452485ff2062021c4b2814b0cb6185401b402784ea10fc2218439009e009c012805f010240c48ef8086804f0254524400b887e013c21c844304ea002c5248095001610e4524843f088600d402f8026806b002c0128439149210fc02784432062021c0a58081004f1bdc8448a6e804b10e411a8040801710fc02784390c06110c13a800b006a009411a81310456009c02a8ce7008630340b780dd10a210b40538f0b0405009601c9031006a002c21f804f0872180c221802519ce0142012c035007240c413a808123be0092028c043017a306201cc03500161a9421f804f0872180c221805f19ce010c4e5834116ed00960058035097210fc02784390c06110c40c802519ce13ac02f808113fa1fba01ac00b087e013c3018057006a00e45c886ad004900e621f800b009e110c21480390032214201cce05020d00d613a843f009e110c01c400b8872002c01a403983a200e450c816114a2144c4b540398dfa42ec1ac8167144625dc3d180d900c100d60288039064200d4352843f009e10e4221827500a613ac272816714a2288c54680d90dfa47dc71787a312a201863a2831c80a704c421f804f0012121402983ad02763792029cea705663e8a028c035087e013c21c860308861bdc02184f100a611b411a805080a710e40054039806a10e422180090be600e437b84f10086002c37b86a51c723894036833301e2364a021c6f7039642240e24039837200d621c8042801b08d400640098c06002401a810b1ead002630185f300120ffc01a803913a2156c02982a7202e20a43b98cf71bf60a9c004860308363a82029c5ad0ab6405c54f88290ee633dc00e40398012180c01c8fb5082a180c01c80531f2d00e600483ff0c0617cc01c8079082e018416985af10521c943b98cf71c650186846800907fe180c9a38ef28073180c75880350c060a9c7a440358012019420d86030be600241ff8061011a27447e0803500ca024429180151d86068c8e987370f6a2e5c01c40918c0617cc00483ff00c202344e88fc10ba6068c761408d80c200d400483ff0c0617cc0468faf1f6a46b439287710b5216bc39d8ef704ea3ac412881a3017502360328079882a0022030c00907fe0182032c0530c064af403288290ee6426c75040658c063e5c95e800907fe17cc80990171de642347c64053853e0026004805305be0194056827508aa0064075406580ca002402982df08aa3a6a030c23504ea0182032c0090c060f1405f40618c0617cc7278d7d153e16bc2d682e31c1100e62418fbc8013180c0308ce700ca00240e282c88013180c004806119ce019413a864903ea1bdc02982df007201e416487d701621e943538353106607fc190812c80f3110c1eb82c90162056c80d81568073018467386030012019432486f7007217cc02c92fb08521f3c47281c70cba3062032c06100a60b7c3018a490dee019403c896f05f20cbc97d85e30dee29240f8803b06820ce430a8643217604645b4407980ca292413a85f3011a0162032c6030886018437b8a4903e2339c13a8053007200242f9805902662874534806500e225bc17c82f514e628bc19792a280cb03f44e88d7c80c309d402985f300b20b7c02f8061149225bc0328003026629d489a8a1c80cb017c04a406180a6017c13a800905be180c3248061015a01ac032801901650196221812280c3180c004864900a6017c01c85f300b20b7c16480a903b2147c22181bf07b900e611a80528013014c11a86030012121412a40098012180c9a38f968013180c2f98059007201845c88429001202fc97d871504e1018630184851d86180c1598fc68073180c2f9805900722e4402180908073180c7da800b00723e5a029c6030be60184061903100ca016403c80531c9e010c7cb8b9101e6377a029c0790be6019402c80c320620184301864901fe4b840298c1881ff01e430182850cb901e630180ff00c201e4085c2a71d8503fe030860300f2104c1538ebc80f33d5c2098f5080cb0f14032843f00c201e402940c387a6180c02880c319ce01960308603017d018602082b92062018413a8a49143a019409983a7042a180c2f992f914d22e442cf85dd0b5a2a7c34440658886292413a806100ca02564b7808d943a29bc7fb813280cb018403280878c060ae420c406580c20e9c05e903080c3018415c8603010e01944c18e32810f180c4c18f9680cb292413a804f08aa10fc30185f30e4a28745348133007a16b407c406199ce013c22a801913f23a6c040871e80a717cc029805919ce030c30180430831014e3018ce7018608f413a804300a610fc473804b1f12173c81e80650a82018404a81bb0075014e09786491bbd00e62008fc0803b007411c816c803b027c0b68f3919ea3cec00e8f35011a384c0bc822b1daa004407f80392136095c3b4808718121de402988071e663ba4086826502161d3207fccf50022426c04380c30181021e3b688230ed21ed437b8cb51e6e021c0c3408d803a05b404f8fd91e763cd42d6818519ea3ce41158ca301fe)) (q (ReplayFast.packedGroup 6 0x3ea040c005112100b60b1802c80fb12c403cc00300ea12cc17d4075858a01ac19d8341004a0a0c06380e70f5501be11b80070ca901b600f922280cb07a428f8005800a008a031c4b3004600342f780ed06f606f42c540618192008a02fc2a70111015e0b1808a80ab06bc7714003895e000a00cc019268e367200ccc751de61b7c76440038bda18fc3878003000e0064012817f0a3e127c2408055031a015c44f809d044205f202bc6370c76007c1c6884b03b6017a02ac5ed004a05fc44d863f09661c3c001826500aa1adc19c8bc5049246640f4819910ca107406f81c902b1015644d889f223e1a4c19640198bda18dc31f80190306015c1c686430642120424f84850006339c31d862b09660ce4012919901da0154428886500bf087c3f64055834e1bdc4b784db14920d4c665879f00aa2d7202bc4b30bda000c2428ce70e1e049c0668f6501dd015609f8751026a2d62007c1e1001d014e03a8ea080a3095c012400585ca0032000c0050001013e00280e2809700149974043800a02da020c00501a500f600281f2807300140f14037800a12ea01ac005032100c600281d2805700149254027800a3da2012c0050181008e0028176803300140a34013800a050a006c00501c1002e30c81ac80130ebc01d4005801609d42f9800d00b2112c22a8005149628640b08a51149207f4009896b0012200c163905914ae048452a40138be6003425b8058800b17cc0068059096e17cc006805908aa00f40058275000a29ec0b38a2300121e8408e803d06b632641a986fd152a0c849658a96801317cc00487430fa638f403690ea800b001437b80190be6003402c844b001609d401187810fa6004c0ad8157205a085481882df0266406c1eb8c7b02a6440c0a0816a8027008c3a1800b04ea3d2c38485f3001a016422a803d0032002c13a8013015e42dc16f9031042a009c20485170ffa4114012810f205a083a012c5f3001a0094004402780320b7c81882150be600340058275001206c4012c65f0b26035c40e4013800a00642f9800d00b2112c0058275001229a450e896f0bba077c2c9881b0e76004c065868905be08548184013805633848e9901a800b17cc006805908aa112c00582750026009400280230e863d2c05884b513f100160cb8a7b144622e453781cb12ee1774047806f0e7e41143e6902d222e406c87588b70b6a025c0ae8004804b065c2f9800d00b2115401e800b04ea41d43a187a118c2008c13a800b20ea1cfc82285f3001a01642258ce700321154004860314f6288c53781cb01fa40b45368d7f07b6171c38c40239006133200cc5f3001a0f4c02c401382ce04cc0b288e52112077c190816b2596057a006c00b04ea002430183a7002601a411a800d026208ac02b807f00fa035437b8019149628640b08a5101f241d401183d70e86293c401818f221242b452b4019803241d439f87430f9a200c25c802514f6288c074917122d22a12012c70913cd00660ad815702ce1c24934814d22d212b40af819d258d004e005827500120094009815b02ae00648188215205a1e0c40287d521d645c41d6814d02da13340b384a9094e070a00cc013004a0e9c00c805f05f21bdc0af83710966059a00cc2df002600940b2819b0962057c838849f0299004e01283a7001609d40098a1f01b6006416f90b71446113c50e802712ce1cbc0388a2726a2020c514402785be002c13a8a1f01b6017c17c814900c6289a00cc2750026009400c90b702da288c03884b312cd006600582750026287c06d80250032009c4b3809b063a28843a184a71006133451140278972006613a8013004a0bbc5134013804a07ec0058275039e006400990750e861e8401382df2062085434486c706b200c410784b30c8229ea018c00b01060cc45404027a6a2232c540808314fd004e00c800b039e00941d3807112e2004c16f805f05f2009c53f4013801600640098a8100e225c400483ad004a07ec8188215006228c401a8a77095212b453d8175216d00d654086fd039e439c32581450fce1fac3c0878d0f4a0974161835918c208fc13d832102a20c9a018c08109661bdc8448a7a80270064005807112e2073c01283a70106004c53f82ef004f002c85b806314f605242278a68803300940fd800900320eb403890eb0fae1f343c287a50e8e1ff48168c6d099a085481882df0d8a32641a986fd004e113c018800302e500c637e8a9d05f225f200cc5dd0016073c01281fb04ea41d407e86890e7e1d0c10a90450f4240c488b82df047e40cc9a886c511960d4c1908027089e00c453a8a9d07b200640898a908063020c15e8a7307b22a3a013c321004a0e9c3e78037152d009600582750012292c50c8161004a29242278a5103fa00c483a87431006009a018c16103fa0eb487587cd0ffa009e4988026804705840fe84e3006238f41d6802321d500c60b0874310061d64013ca57245e020c52a4025874e002c1ff92fb0a1e0584525831b12d6026c24f8a4c801709d421f8443009e002c012802714ae28640b08a510106036452a8713006a0712013c00b088600c454b80270dee10fc0278083088600d609880130206041a009c04b00be004a018c031004e002c85b90bb006a012c0b540358642002c37b816b026200d2018c8bd004e1bdc0988709001610fc027844304ea) (ReplayFast.packedGroup 5 0x311c15a8075042631d43b4871b0eea002c4fc80bf062e0eec009841f0631002e019802900da001c114800d074e007c6238075096e31d40078001005e4af410987710e760ffc20e8019001647040cb8136801f00047198d770dbe381a006c0290066003433d82df003e0c841a08079003a02146a6400d805200cc00f867b1e12001c30e911d001e00d400684b30a3e231424f800b10a2010a01ac001001a147c462849f0f0e04e2007c67b083a002c0b8851f237e020425f400b803e120433d89930c3a447400781b3001602e421680a307f900a6014803718e900a60198029000e0004039801f068200d401c805480530114190803d095e35d47a982a7005100f60228033000e007c00080730c3a4474224804b006a00f4911833b0072013c184867704c50116019861d223a007c022800d118a0d02022c033006e007c190833b1aba0d0421b8060806f00cc003861d223a007c1d38037008a161401f81ab068101160008072807f22844b28585225e12540528064806f000420c4033806600dc03583ff015a0c840a78031007e01344c18044809b01640aa8a5b228e291a01fc033006e053c01883a700fa008a01bc03f02c6015c0088105185100ce0198c75009900ce01b804d046e00cc1d780bf268d00ce0008032808b0e9c022822900a21b7c11b8052809b00dc11b804c80a33b841598e5a809b00dc0298001005e011411480510566013477040518452014c0228e5b000200bc026c04d00a20d0a022c0011b160acc6e6403f82c60344996403782c6004402b82b3010e03d2019c317268d00760e8803e80030f4c11a80330002027c64f8162800300cc115823500d208e401b805f00ce1954008801d0c3a0ab401d87cb1e5611dc794810d00b6224c000843103024a543a681c8806f00cc08484b3006e0962019c2350066027c24281628067011402f8011055a33ac0194045808a018c0b7802500fe0bac19c83410352077400f92f6808b01147028069003a38749a340878ac2387a022c08700be0112043c4b90456018c31d9321004a0cec1a0808713b6099c33b40879f160182019c0690065018e034816300c6387400e406380d2018a02fc2a100bd01ee1b08c0680c74d1c0b1801c807f03ec0204037804a08ac01f80230252018c1c84033a68e0072010c021011100ae01582ad1da100ae04c808880430a6c766401b878e08dc015801b01ca0b342b28239024a008c01b847f004100ae001801b000e19542b280e5005601dc16d851d00f60c2435181bf067d006e00381eb0035009e041800306760d040c4851f004e08a4012803303822d1c0d283b50319020e02081d11c0a))) (q (q (ReplayFast.packedGroup 4 0x35bc14d8d70803300240008daa802b00240008d991b05004e00480011bd10046242800a801f002400080cf055a0a646c2400d801200046c6829b1b4d002e11482370016003400a8009022200040178e6922862eac02e8d19179601ac14e83ff1caa09a41b9400d846e002c00481110002089c02e8d1917960a740248dec80170b6c11b8229001204440009143044e2eac02e829d1caa37b436f9237069239bc2748e708013002416d800b090a0022005c00d001608a4004801b000202d4044830f019e00ec99582b31dba1b7c1d6916f1eda13a4080400d80120f14005800d05ea0bdc0418003040900360058c47001600340189279004614744628168801b0c14371400b805a0026005806f001e0034004824b2386004c114802500161864132812b096e1294008400980160022009c00b001a003c8df80088023000400c818d1ba5003e00682f505ee08a40058013074e31d400782ad0021004e16f800b003a000c00c800300160024784849f0025006663a92d3001d004e012800b0002374c112851d0a3e4134189400d80160032004c00918ea0282008c0011cb63a8436f8d8a801f00041834009800202d47b38009019d0036000805f02da00441568f2700760ebc7f1400b8066007c014867b000e4af4000802f045200341d384b7095e) (ReplayFast.packedGroup 3 0x56001802504ae01ac1ff8011045200544c182290022009412b80150012008200ac001005e00241d783b115e1000e0088229046e000c007c00f001200ac24c801d075e1b7a001c2370452002c00880090002005c00a8019000a000c024801a8007004c2b88002800b0024000811e80074af40008bb5074e084c3b48775003e19ec002800309663c248df849f07460ad4023821a802f005c0048c751c6e008636f8af0802f19ec00483a7003e001400184b313263c248df8481093e44bc1d182dd002e1b845d390ab10a210740eb807112dd00161d38004803f00240008114803b002400e82ad0481007600480208037)) (q (ReplayFast.packedGroup 2 0x6ac01f4011a0523bec77f83af081a0dca007c00d001200040b682a71b090036149817a8017002473682a71df900160048003090a01da001c229046e00440078003046e0044005806b07fe0054009800508ee00344c182df074e010433d80270b1a12cc2b54015800601ac1ff8011046e005400493471c6d) (q (ReplayFast.packedGroup 1 0xc0048067000600042c4823d000a00bc8b987710f620094110800900ee02ac01c800f001a000401785550022197c31d8d1b06760d0400581890776) (ReplayFast.packedGroup 0 0x18001001201dc003807a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28183 : (runProg 6 (evenMask 217) (s28183,get4 s28183 0) p28183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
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
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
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
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h44 h74 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s28183 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z785 79),Z5164,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1929,(R Z6096 u118 118),Z1929,Z1929⟩,⟨(R u104 Z2902 104),Z6919,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4078 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1248,(R (R Z5396 u22 22) u86 86),Z1248,Z1248⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6336 u110 110),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u108 Z3117 108),(R Z7112 u74 74),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u88 Z382 88),Z4742,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1470,(R Z5717 u96 96),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6564 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),Z7575,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4980 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1757,Z5856,Z1757,Z1757⟩,⟨(R u113 Z2634 113),Z6730,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3540,(R Z7732 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3811,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z950 84),(R (R Z5321 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1989,(R Z6131 u74 74),Z1989,Z1989⟩,⟨(R u113 Z2953 113),Z6982,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4264 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z5454 u96 96),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6438,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3166 127),(R Z7134 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4798 u22 22) u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1500,(R Z5743 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2509 49),(R Z6594 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3323,(R Z7629 u110 110),Z3323,Z3323⟩⟩,⟨⟨Z688,Z5027,Z688,Z688⟩,⟨Z1814,Z5956,Z1814,Z1814⟩,⟨(R u84 Z2688 84),Z6790,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3617,(R Z7791 u110 110),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1038,(R (R Z5355 u22 22) u86 86),Z1038,Z1038⟩,⟨(R u104 Z2063 104),(R Z6160 u74 74),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z3013 u90 90),(R Z7014 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z282,(R (R Z4308 u22 22) u86 86),Z282,Z282⟩,⟨Z1366,(R Z5598 u96 96),Z1366,Z1366⟩,⟨Z2295,Z6471,Z2295,Z2295⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R Z7169 u74 74) u110 110),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z524 15),Z4871,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z5774,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2534 113),Z6663,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3394,Z7657,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z5082 u22 22) u86 86),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u108 Z1852 108),Z6000,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2750 u118 118),(R Z6835 u110 110),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3658,(R (R Z7849 u110 110) u118 118),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R (R Z5378 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2079 104),Z6272,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3073,(R Z7070 u74 74),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z320 15),(R Z4548 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1395 26),(R Z5653 u96 96),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2351,Z6534,Z2351,Z2351⟩,⟨(R u127 Z3253 127),Z7361,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z576,Z4917,Z576,Z576⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5807,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6703 u118 118),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3463,(R Z7693 u110 110),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z751 79),(R Z5143 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1893,(R Z6031 u74 74),Z1893,Z1893⟩,⟨(R u127 Z2837 127),(R Z6878 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z793 79),Z5180,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1933,(R Z6106 u74 74),Z1933,Z1933⟩,⟨(R u49 Z2920 49),Z6943,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4088,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1282 u90 90),(R (R Z5406 u22 22) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2189,Z6402,Z2189,Z2189⟩,⟨(R u63 Z3126 63),(R Z7117 u74 74),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z390,Z4764,Z390,Z390⟩,⟨Z1480,(R Z5722 u96 96),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6570,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),Z7585,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4989,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,Z5864,Z1770,Z1770⟩,⟨Z2647,(R Z6737 u74 74),Z2647,Z2647⟩,⟨Z3575,Z7740,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3817,Z35,Z35⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5326 u22 22) u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z2004 104),(R Z6136 u74 74),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2961,(R Z6990 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4272 u22 22) u86 86) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R Z5461 u96 96),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R u108 Z2275 108),Z6446,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3191,(R Z7142 u74 74),Z3191,Z3191⟩⟩,⟨⟨(R u65 Z447 65),Z4839,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1506 26),(R Z5748 u96 96),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2516 49),Z6600,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3327,Z7634,Z3327,Z3327⟩⟩,⟨⟨Z694,Z5035,Z694,Z694⟩,⟨Z1821,Z5967,Z1821,Z1821⟩,⟨Z2700,Z6815,Z2700,Z2700⟩,⟨Z3632,(R Z7796 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3864,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1064,(R (R (R Z5364 u22 22) u86 86) u96 96),Z1064,Z1064⟩,⟨(R u104 Z2067 104),(R Z6166 u74 74),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u63 Z3031 63),(R Z7031 u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4430,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1375,(R Z5605 u96 96),Z1375,Z1375⟩,⟨Z2303,Z6484,Z2303,Z2303⟩,⟨(R u63 Z3235 63),Z7297,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4877,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5782,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z6670,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,Z7664,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5086 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z1857 104),(R Z6015 u110 110),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2776 u22 22),(R Z6844 u110 110),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3668⟩⟩,⟨⟨⟨Z141,(R (R Z3986 u22 22) u86 86),Z141,Z141⟩,⟨(R u88 Z1161 88),(R (R Z5382 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2083,Z6284,Z2083,Z2083⟩,⟨(R Z3094 u44 44),(R Z7096 u74 74),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z341 79),Z4600,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1401,(R Z5662 u96 96),Z1401,Z1401⟩,⟨Z2358,Z6539,Z2358,Z2358⟩,⟨(R u127 Z3257 127),Z7424,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4939 u22 22) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5812,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6708,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3488,(R Z7701 u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z757 79),Z5148,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1899,Z6062,Z1899,Z1899⟩,⟨(R u127 Z2847 127),Z6882,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3771,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5186,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1943,(R Z6118 u74 74),Z1943,Z1943⟩,⟨(R u49 Z2929 49),Z6971,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4100,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1287,(R (R Z5411 u22 22) u86 86),Z1287,Z1287⟩,⟨(R Z2214 u44 44),Z6412,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3151 127),(R Z7122 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4789 u22 22) u86 86),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1490,(R Z5728 u96 96),Z1490,Z1490⟩,⟨Z2470,Z6579,Z2470,Z2470⟩,⟨(R u127 Z3295 127),(R Z7593 u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5008 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1788,Z5878,Z1788,Z1788⟩,⟨(R Z2671 u20 20),(R (R Z6744 u74 74) u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3591,Z7747,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1005 84),(R (R Z5344 u22 22) u86 86),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u104 Z2010 104),(R Z6146 u74 74),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2986 u42 42),(R Z6997 u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z262,(R (R Z4282 u22 22) u86 86),Z262,Z262⟩,⟨(R u26 Z1307 26),Z5465,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6455,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3199,(R Z7149 u74 74),Z3199,Z3199⟩⟩,⟨⟨(R Z455 u74 74),(R Z4854 u96 96),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u26 Z1513 26),Z5755,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2526 113),Z6618,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3355,Z7642,Z3355,Z3355⟩⟩,⟨⟨(R Z718 u74 74),Z5051,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5980,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u49 Z2712 49),Z6820,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3639,(R (R Z7813 u110 110) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z5369 u22 22) u86 86) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2071 104),Z6242,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u127 Z3051 127),Z7035,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4460,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1383,Z5619,Z1383,Z1383⟩,⟨Z2339,Z6490,Z2339,Z2339⟩,⟨(R u63 Z3242 63),(R Z7330 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4894,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5786,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6691 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,(R Z7682 u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z743 79),(R Z5116 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z6020,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2806,(R Z6852 u110 110),Z2806,Z2806⟩,Z3683⟩⟩,⟨⟨⟨Z159,Z4018,Z159,Z159⟩,⟨Z1181,(R (R Z5387 u22 22) u86 86),Z1181,Z1181⟩,⟨(R Z2105 u42 42),Z6291,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u108 Z3100 108),(R (R Z7103 u74 74) u110 110),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z353,Z4682,Z353,Z353⟩,⟨(R u26 Z1410 26),Z5704,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2368,(R Z6554 u110 110),Z2368,Z2368⟩,⟨(R u127 Z3261 127),Z7444,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4944 u22 22) u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1734 u42 42),Z5825,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2598 49),Z6718,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,Z7709,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z761 15),Z5153,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1907,Z6072,Z1907,Z1907⟩,⟨Z2855,(R Z6890 u74 74),Z2855,Z2855⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R (R Z5316 u22 22) u86 86) u96 96),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1957,(R Z6124 u74 74),Z1957,Z1957⟩,⟨(R u113 Z2940 113),(R Z6978 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4116,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R Z5415 u22 22) u86 86),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R u108 Z2225 108),Z6426,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3162 127),(R Z7127 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4794 u22 22) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1495,(R Z5739 u96 96),Z1495,Z1495⟩,⟨(R Z2478 u40 40),(R Z6588 u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3317,Z7604,Z3317,Z3317⟩⟩,⟨⟨Z676,Z5020,Z676,Z676⟩,⟨Z1808,Z5918,Z1808,Z1808⟩,⟨(R u84 Z2680 84),Z6766,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3613,Z7767,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3837,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5351 u22 22) u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2059 104),(R (R Z6155 u74 74) u110 110),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3002,(R Z7005 u110 110),Z3002,Z3002⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4299 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1349,Z5479,Z1349,Z1349⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6460,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3216,(R (R Z7161 u74 74) u118 118),Z3216,Z3216⟩⟩,⟨⟨(R Z481 u42 42),(R Z4858 u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z5759,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2530 113),Z6627,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,Z7649,Z3375,Z3375⟩⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R (R (R Z5077 u22 22) u86 86) u96 96),(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨Z1848,Z5992,Z1848,Z1848⟩,⟨(R u113 Z2739 113),(R Z6827 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3645,(R Z7817 u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,(R (R Z5373 u22 22) u86 86),Z1141,Z1141⟩,⟨(R u104 Z2075 104),Z6256,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z3062 127),(R Z7057 u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4522 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1390,Z5643,Z1390,Z1390⟩,⟨(R Z2344 u110 110),(R Z6519 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3249 127),Z7343,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z562,(R (R Z4905 u22 22) u86 86),Z562,Z562⟩,⟨(R Z1630 u24 24),Z5802,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2547 49),(R Z6698 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3445,Z7686,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z747 79),(R Z5138 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1873,Z6026,Z1873,Z1873⟩,⟨(R u63 Z2815 63),Z6860,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3697⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4042,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5392 u22 22) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2113 106),Z6311,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u108 Z3111 108),(R Z7107 u74 74),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4722,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u84 Z1440 84),(R Z5713 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2373 u42 42),Z6559,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3266 63),Z7567,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4949 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u106 Z1749 106),Z5832,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2623 113),Z6722,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,(R Z7727 u110 110),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z765 15),Z5160,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1920,(R Z6088 u110 110),Z1920,Z1920⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6897 u74 74) u110 110),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z5167,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1930,Z6098,Z1930,Z1930⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6920,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4080 u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1273,(R (R Z5403 u22 22) u86 86),Z1273,Z1273⟩,⟨(R u106 Z2170 106),Z6338,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3119,(R (R Z7114 u74 74) u110 110),Z3119,Z3119⟩⟩,⟨⟨(R u104 Z383 104),Z4747,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1471,(R Z5719 u96 96),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6566,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7576 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z643,Z4982,Z643,Z643⟩,⟨(R u106 Z1758 106),Z5857,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2635 113),(R Z6732 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3542,Z7733,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z951 84),(R (R Z5323 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1990,(R Z6132 u74 74),Z1990,Z1990⟩,⟨(R u113 Z2955 113),Z6984,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4266 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1300 26),(R Z5455 u96 96),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6440,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3175,(R (R Z7135 u74 74) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z424 1),(R Z4827 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1501 26),(R Z5745 u96 96),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2510 49),(R Z6595 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,Z7631,Z3324,Z3324⟩⟩,⟨⟨Z689,Z5028,Z689,Z689⟩,⟨Z1815,(R Z5958 u74 74),Z1815,Z1815⟩,⟨(R u84 Z2689 84),Z6807,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3618,(R Z7793 u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5359 u22 22) u86 86),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u104 Z2064 104),(R (R Z6162 u74 74) u118 118),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3018,Z7015,Z3018,Z3018⟩⟩,⟨⟨Z284,(R (R Z4310 u22 22) u86 86),Z284,Z284⟩,⟨Z1367,(R Z5599 u96 96),Z1367,Z1367⟩,⟨Z2300,Z6472,Z2300,Z2300⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R Z7170 u74 74) u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z525 15),Z4872,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1553,Z5776,Z1553,Z1553⟩,⟨(R u113 Z2535 113),Z6664,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,(R Z7658 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5083 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 Z1853 108),Z6007,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2767,Z6836,Z2767,Z2767⟩,⟨Z3661,(R Z7850 u110 110),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3911 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1156 88),(R (R Z5379 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2080 104),(R Z6279 u110 110),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3082,(R Z7071 u74 74),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z331 79),Z4558,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1397 26),(R Z5654 u96 96),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2352,Z6535,Z2352,Z2352⟩,⟨(R u127 Z3254 127),Z7412,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z579,Z4919,Z579,Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5809,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6704 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3464,Z7694,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z752 79),(R Z5144 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1894,(R Z6032 u74 74),Z1894,Z1894⟩,⟨(R u127 Z2840 127),(R (R Z6879 u110 110) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3765,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z810 u96 96),Z5181,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1934,(R Z6107 u74 74),Z1934,Z1934⟩,⟨(R u49 Z2921 49),Z6960,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z199 1),Z4090,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1283 u90 90),(R (R Z5407 u22 22) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2203,Z6404,Z2203,Z2203⟩,⟨(R u63 Z3127 63),(R Z7118 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4784 u22 22) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1481,(R Z5723 u96 96),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6571,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7586 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5003 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1783,Z5865,Z1783,Z1783⟩,⟨Z2658,(R Z6738 u74 74),Z2658,Z2658⟩,⟨Z3578,(R Z7744 u110 110),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z5341 u22 22) u86 86) u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2006 104),(R Z6138 u74 74),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2965,Z6991,Z2965,Z2965⟩⟩,⟨⟨Z244,(R (R Z4274 u22 22) u86 86),Z244,Z244⟩,⟨(R u26 Z1304 26),(R Z5462 u96 96),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u108 Z2276 108),Z6447,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3194,(R Z7144 u74 74),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z449 65),Z4845,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1507 26),(R Z5749 u96 96),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2518 49),Z6607,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,Z7635,Z3351,Z3351⟩⟩,⟨⟨Z695,Z5046,Z695,Z695⟩,⟨Z1822,Z5968,Z1822,Z1822⟩,⟨(R u49 Z2705 49),(R Z6816 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3633,(R Z7806 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1069,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1069,Z1069⟩,⟨(R u104 Z2068 104),(R Z6167 u74 74),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u63 Z3037 63),(R (R Z7032 u110 110) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z295,Z4432,Z295,Z295⟩,⟨Z1377,(R Z5606 u96 96),Z1377,Z1377⟩,⟨Z2304,(R Z6486 u118 118),Z2304,Z2304⟩,⟨(R u63 Z3237 63),Z7320,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4890,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5783,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),Z6671,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3418,(R Z7665 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5087 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u108 Z1858 108),(R Z6016 u110 110),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2777 u22 22),(R Z6846 u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3670⟩⟩,⟨⟨⟨Z146,Z3998,Z146,Z146⟩,⟨(R u88 Z1162 88),(R (R Z5384 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2095,(R Z6287 u118 118),Z2095,Z2095⟩,⟨(R Z3095 u44 44),(R Z7097 u74 74),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z343 79),Z4628,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1404,Z5663,Z1404,Z1404⟩,⟨Z2362,Z6540,Z2362,Z2362⟩,⟨(R u127 Z3258 127),Z7433,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u108 Z600 108),(R (R (R Z4941 u22 22) u86 86) u96 96),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5813,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,(R Z6710 u118 118),Z2594,Z2594⟩,⟨Z3489,Z7702,Z3489,Z3489⟩⟩,⟨⟨Z758,Z5149,Z758,Z758⟩,⟨Z1900,Z6063,Z1900,Z1900⟩,⟨(R u127 Z2849 127),(R Z6883 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),Z5188,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z1944,(R Z6120 u74 74),Z1944,Z1944⟩,⟨(R u49 Z2930 49),Z6972,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z211 1),Z4104,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R Z5412 u22 22) u86 86),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R u108 Z2217 108),Z6414,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3152 127),(R (R Z7124 u74 74) u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4790 u22 22) u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1492,(R Z5729 u96 96),Z1492,Z1492⟩,⟨(R (R Z2475 u40 40) u44 44),Z6580,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3296 127),Z7594,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5009 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1789,(R Z5882 u74 74),Z1789,Z1789⟩,⟨(R Z2672 u20 20),(R Z6745 u74 74),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3593,(R Z7763 u110 110),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1006 84),(R (R Z5346 u22 22) u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2029,(R Z6147 u74 74),Z2029,Z2029⟩,⟨Z2992,Z6998,Z2992,Z2992⟩⟩,⟨⟨Z265,(R (R Z4290 u22 22) u86 86),Z265,Z265⟩,⟨(R u26 (R u18 Z1308 18) 26),Z5469,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6456,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3200,(R (R Z7150 u74 74) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u26 Z462 26),(R Z4855 u96 96),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1516,Z5756,Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z6620,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,Z7643,Z3357,Z3357⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z5052,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u104 Z1845 104),Z5983,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2717 49),Z6821,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3641,(R Z7814 u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1074 u86 86),(R (R (R Z5370 u22 22) u86 86) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2072 104),Z6244,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u127 Z3056 127),(R Z7036 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z299 u86 86),Z4464,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1387,Z5623,Z1387,Z1387⟩,⟨Z2341,Z6492,Z2341,Z2341⟩,⟨(R u63 Z3244 63),Z7331,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4897,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1627 u24 24),Z5790,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2544 49),(R Z6692 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3436,(R (R Z7683 u110 110) u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z744 79),Z5117,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z6022 u118 118),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u63 Z2808 63),(R Z6854 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3684⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4026,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5388 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2107 u42 42),Z6292,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u108 Z3105 108),(R Z7104 u74 74),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z354,Z4684,Z354,Z354⟩,⟨Z1413,(R Z5708 u96 96),Z1413,Z1413⟩,⟨(R Z2369 u42 42),(R Z6555 u110 110),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3263 127),Z7450,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4946 u22 22) u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1735,Z5827,Z1735,Z1735⟩,⟨(R u49 Z2610 49),Z6719,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,(R Z7710 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z762 15),Z5154,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,Z6079,Z1911,Z1911⟩,⟨Z2859,(R Z6891 u74 74),Z2859,Z2859⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z5317 u22 22) u86 86),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u104 Z1963 104),(R Z6126 u74 74),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2943 113),Z6979,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4126 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R Z5416 u22 22) u86 86),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2235,(R Z6434 u110 110),Z2235,Z2235⟩,⟨(R u127 Z3163 127),(R Z7128 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4795 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1496,(R Z5740 u96 96),Z1496,Z1496⟩,⟨(R (R Z2479 u40 40) u44 44),Z6590,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3318,Z7611,Z3318,Z3318⟩⟩,⟨⟨Z678,Z5023,Z678,Z678⟩,⟨Z1809,Z5942,Z1809,Z1809⟩,⟨(R u84 Z2682 84),Z6781,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3614,(R Z7768 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1016 84),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u104 Z2060 104),(R (R Z6156 u74 74) u110 110),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u106 Z3003 106),Z7006,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4300 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1355,Z5503,Z1355,Z1355⟩,⟨(R u108 Z2285 108),Z6463,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7162 u74 74),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z512,Z4859,Z512,Z512⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5760,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2531 113),(R Z6659 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R Z7650 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R (R Z5078 u22 22) u86 86),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5994,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u113 Z2743 113),Z6828,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3647,(R Z7839 u110 110),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1142,(R (R Z5374 u22 22) u86 86),Z1142,Z1142⟩,⟨(R u104 Z2076 104),Z6260,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3063 127),(R Z7058 u74 74),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4538 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1392,Z5647,Z1392,Z1392⟩,⟨(R Z2345 u110 110),Z6521,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3250 127),(R Z7351 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z565,(R Z4910 u96 96),Z565,Z565⟩,⟨(R Z1631 u24 24),Z5803,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6699 u110 110),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3452,(R Z7687 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z748 79),(R Z5139 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1874,Z6027,Z1874,Z1874⟩,⟨(R u63 Z2820 63),(R Z6861 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3699⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4058 u22 22) u86 86),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1235,(R (R Z5393 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u106 Z2115 106),Z6312,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u108 Z3113 108),(R Z7108 u74 74),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4733,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5714 u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R Z2374 u42 42),Z6560,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3267 63),Z7568,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4950 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 Z1753 106),Z5833,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2624 113),(R Z6727 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3524,(R (R Z7728 u110 110) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z766 15),Z5161,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1922,Z6090,Z1922,Z1922⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6898 u74 74),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),Z5178,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1931,Z6099,Z1931,Z1931⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6921,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z189,Z4082,Z189,Z189⟩,⟨Z1274,(R (R Z5404 u22 22) u86 86),Z1274,Z1274⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6340,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3124,(R Z7115 u74 74),Z3124,Z3124⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4752 u22 22) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1478,(R Z5720 u96 96),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6567,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),Z7577,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4987,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1761,Z5858,Z1761,Z1761⟩,⟨(R u113 Z2636 113),(R Z6735 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3543,(R Z7737 u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3814,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z952 84),(R (R Z5324 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2001 u40 40),(R Z6134 u74 74),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2956 113),(R Z6988 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1301 26),(R Z5458 u96 96),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6442 u118 118),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3177,(R Z7136 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),Z4828,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1503,(R Z5746 u96 96),Z1503,Z1503⟩,⟨(R u49 Z2511 49),Z6598,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R Z7632 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z690,Z5030,Z690,Z690⟩,⟨Z1817,(R Z5959 u74 74),Z1817,Z1817⟩,⟨(R u84 Z2691 84),Z6808,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3619,(R Z7794 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3862,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5362 u22 22) u86 86),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u104 Z2065 104),(R (R Z6163 u74 74) u118 118),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3024 63),(R Z7025 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z288,Z4348,Z288,Z288⟩,⟨Z1370,(R Z5603 u96 96),Z1370,Z1370⟩,⟨Z2301,Z6482,Z2301,Z2301⟩,⟨(R u63 Z3233 63),(R Z7171 u74 74),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4874,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5779,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6667 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,Z7659,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5084 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6008,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2774,(R Z6837 u118 118),Z2774,Z2774⟩,⟨Z3665,(R (R Z7851 u110 110) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3974,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1158 88),(R (R Z5380 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2081 104),(R Z6280 u110 110),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3086,(R Z7081 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z335 79),Z4568,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1398 26),(R Z5659 u96 96),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2356,Z6536,Z2356,Z2356⟩,⟨(R u127 Z3255 127),Z7422,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4920,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5810,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z6706,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,(R Z7695 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z753 79),(R Z5146 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1896,Z6040,Z1896,Z1896⟩,⟨(R u127 Z2841 127),(R Z6880 u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5182,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1941,(R Z6108 u74 74),Z1941,Z1941⟩,⟨(R u49 Z2926 49),(R Z6967 u110 110),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4092,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1285 u90 90),(R (R Z5408 u22 22) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2204,Z6410,Z2204,Z2204⟩,⟨(R u63 Z3128 63),(R Z7119 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4786 u22 22) u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1482,(R Z5724 u96 96),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6572,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),Z7587,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5004 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1786,Z5869,Z1786,Z1786⟩,⟨Z2664,(R Z6739 u74 74),Z2664,Z2664⟩,⟨Z3579,Z7745,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5342 u22 22) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2007 104),(R Z6139 u74 74),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2966,Z6992,Z2966,Z2966⟩⟩,⟨⟨Z247,(R (R Z4276 u22 22) u86 86),Z247,Z247⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z5463 u96 96),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R u108 Z2278 108),Z6448,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3197,(R Z7146 u74 74),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z450 65),(R Z4850 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1510,(R Z5750 u96 96),Z1510,Z1510⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6615 u110 110),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3352,(R Z7639 u110 110),Z3352,Z3352⟩⟩,⟨⟨Z705,Z5047,Z705,Z705⟩,⟨Z1828,Z5972,Z1828,Z1828⟩,⟨(R u49 Z2706 49),Z6817,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3635,Z7807,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z5367 u22 22) u86 86) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2069 104),(R Z6168 u74 74),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u127 Z3045 127),(R Z7033 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z296 u86 86),Z4438,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1381,(R Z5607 u96 96),Z1381,Z1381⟩,⟨Z2319,(R Z6487 u118 118),Z2319,Z2319⟩,⟨(R u63 Z3238 63),Z7321,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4891,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5784,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z6672,Z2541,Z2541⟩,⟨Z3420,Z7666,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),(R Z5091 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 Z1859 108),Z6018,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2778 u22 22),Z6847,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3680⟩⟩,⟨⟨⟨Z150,(R Z4006 u96 96),Z150,Z150⟩,⟨(R u88 Z1165 88),(R (R Z5385 u22 22) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2096,(R Z6288 u118 118),Z2096,Z2096⟩,⟨(R Z3096 u44 44),(R Z7098 u74 74),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z346 79),Z4638,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1406 26),Z5678,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2363,Z6547,Z2363,Z2363⟩,⟨(R u127 Z3259 127),Z7441,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4942 u22 22) u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1712,Z5814,Z1712,Z1712⟩,⟨(R u49 Z2596 49),(R Z6711 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3491,Z7704,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z759 15),Z5151,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1901,Z6064,Z1901,Z1901⟩,⟨(R u127 Z2850 127),(R Z6888 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z5189,Z917,Z917⟩,⟨(R u104 Z1951 104),(R Z6122 u74 74),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u49 Z2932 49),Z6973,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z212 1),Z4106,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 Z1291 26),(R (R Z5413 u22 22) u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2223 108),Z6416,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3153 127),(R Z7125 u74 74),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4791 u22 22) u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1493,(R Z5730 u96 96),Z1493,Z1493⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6586 u110 110),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3298 127),Z7596,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5010 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1791,Z5890,Z1791,Z1791⟩,⟨(R Z2673 u20 20),(R (R Z6746 u74 74) u118 118),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3595,(R (R Z7764 u110 110) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3831,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5348 u22 22) u86 86),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2057 104),(R Z6148 u74 74),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u106 Z2994 106),(R Z6999 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z269,(R (R Z4294 u22 22) u86 86),Z269,Z269⟩,⟨Z1341,Z5475,Z1341,Z1341⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6458,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3201,(R Z7151 u74 74),Z3201,Z3201⟩⟩,⟨⟨(R u26 Z471 26),(R Z4856 u96 96),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1519 26),Z5757,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2528 113),(R Z6624 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,Z7644,Z3359,Z3359⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z5053,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u108 Z1846 108),Z5990,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2719 49),(R Z6825 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3642,(R Z7815 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1075,(R (R (R Z5371 u22 22) u86 86) u96 96),Z1075,Z1075⟩,⟨(R u104 Z2073 104),Z6248,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z3057 127),(R Z7055 u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z300,(R Z4470 u96 96),Z300,Z300⟩,⟨Z1388,Z5627,Z1388,Z1388⟩,⟨(R Z2342 u110 110),Z6495,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3247 63),Z7333,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4899,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1628 u24 24),Z5791,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z6695 u110 110) u118 118),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3437,(R Z7684 u110 110),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z745 79),Z5118,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1863 104),(R Z6023 u118 118),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2811 63),Z6855,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3686⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4028,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5389 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2108 u42 42),Z6298,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u108 Z3107 108),(R (R Z7105 u74 74) u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z364,Z4688,Z364,Z364⟩,⟨(R u84 Z1428 84),(R Z5709 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2370 u42 42),(R Z6556 u110 110),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3264,Z7458,Z3264,Z3264⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4947 u22 22) u86 86),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1736 u42 42),Z5828,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2621 113),Z6720,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,Z7711,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z763 15),Z5157,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1918,Z6080,Z1918,Z1918⟩,⟨Z2860,(R Z6893 u74 74),Z2860,Z2860⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z948 84),(R (R Z5318 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6128 u74 74),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u113 Z2947 113),(R Z6980 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4254 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z5417 u22 22) u86 86),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2241,(R Z6435 u110 110),Z2241,Z2241⟩,⟨(R u127 Z3164 127),(R Z7129 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4796 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1497,(R Z5741 u96 96),Z1497,Z1497⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6591,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3320,Z7622,Z3320,Z3320⟩⟩,⟨⟨Z684,Z5024,Z684,Z684⟩,⟨Z1812,Z5954,Z1812,Z1812⟩,⟨(R u84 Z2683 84),Z6783,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3615,(R Z7772 u110 110),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3854,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z5353 u22 22) u86 86),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u104 Z2061 104),(R Z6158 u74 74),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u106 Z3005 106),(R Z7012 u110 110),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4302 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1356,Z5504,Z1356,Z1356⟩,⟨(R u108 Z2288 108),Z6464,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R Z3225 u118 118),(R (R Z7167 u74 74) u110 110),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z518 15),Z4862,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5762,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2532 113),(R Z6660 u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,Z7651,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5079 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z1850 104),Z5996,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2744 113),Z6829,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3649,(R Z7840 u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1150 u24 24),(R (R Z5376 u22 22) u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2077 104),Z6264,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3068,(R Z7067 u74 74),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z315 15),(R Z4539 u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1393,Z5648,Z1393,Z1393⟩,⟨Z2347,Z6524,Z2347,Z2347⟩,⟨(R u127 Z3251 127),Z7352,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z567,Z4912,Z567,Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5805,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6700 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z7688,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z749 79),(R Z5140 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,Z6028,Z1885,Z1885⟩,⟨(R u63 Z2826 63),Z6862,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3701⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4060 u22 22) u86 86),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u26 Z1236 26),(R (R Z5394 u22 22) u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2135,Z6316,Z2135,Z2135⟩,⟨(R u108 Z3114 108),(R Z7109 u74 74),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4735 u22 22) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1447,(R Z5715 u96 96),Z1447,Z1447⟩,⟨Z2401,(R Z6562 u118 118),Z2401,Z2401⟩,⟨(R u63 Z3268 63),Z7569,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4951 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 Z1755 106),Z5834,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2632 113),Z6728,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,(R Z7729 u110 110),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z767 15),Z5162,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,Z6092,Z1923,Z1923⟩,⟨(R u104 Z2891 104),(R (R Z6899 u74 74) u118 118),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z789 79),Z5179,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1932,Z6100,Z1932,Z1932⟩,⟨Z2912,Z6922,Z2912,Z2912⟩⟩,⟨⟨Z194,Z4086,Z194,Z194⟩,⟨Z1277,(R (R Z5405 u22 22) u86 86),Z1277,Z1277⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z6346,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u63 Z3125 63),(R (R Z7116 u74 74) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4757 u96 96),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1479,(R Z5721 u96 96),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6568,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),Z7578,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4988,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,Z5863,Z1765,Z1765⟩,⟨Z2645,(R Z6736 u74 74),Z2645,Z2645⟩,⟨Z3572,(R Z7739 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R (R Z5325 u22 22) u86 86),Z969,Z969⟩,⟨(R Z2002 u40 40),(R Z6135 u74 74),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2958 113),Z6989,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4271 u22 22) u86 86) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z5460 u96 96),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R u108 Z2274 108),Z6445,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3185,(R (R Z7141 u74 74) u110 110),Z3185,Z3185⟩⟩,⟨⟨(R u65 Z446 65),Z4836,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,(R Z5747 u96 96),Z1504,Z1504⟩,⟨(R u49 Z2515 49),Z6599,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,Z7633,Z3326,Z3326⟩⟩,⟨⟨Z691,Z5032,Z691,Z691⟩,⟨Z1818,(R Z5960 u74 74),Z1818,Z1818⟩,⟨Z2694,Z6809,Z2694,Z2694⟩,⟨Z3620,Z7795,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨Z1063,(R (R (R Z5363 u22 22) u86 86) u96 96),Z1063,Z1063⟩,⟨(R u104 Z2066 104),(R (R Z6164 u74 74) u118 118),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3025 63),Z7026,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z291,(R Z4428 u96 96),Z291,Z291⟩,⟨Z1371,(R Z5604 u96 96),Z1371,Z1371⟩,⟨Z2302,Z6483,Z2302,Z2302⟩,⟨(R u63 Z3234 63),(R (R Z7172 u74 74) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4875,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5780,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6668 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,(R Z7663 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5085 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1856 104),(R Z6014 u110 110),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2775 u22 22),Z6840,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3666,(R Z7852 u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z139,Z3976,Z139,Z139⟩,⟨(R u88 Z1159 88),(R (R Z5381 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2082 104),Z6283,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R Z3092 u44 44),(R Z7095 u74 74),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z340 79),Z4578,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1400,(R Z5661 u96 96),Z1400,Z1400⟩,⟨Z2357,Z6538,Z2357,Z2357⟩,⟨(R u127 Z3256 127),Z7423,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4937 u22 22) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5811,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),Z6707,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3467,Z7696,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z754 79),(R Z5147 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,Z6050,Z1897,Z1897⟩,⟨(R u127 Z2846 127),(R Z6881 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3769,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5183,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1942,(R Z6112 u74 74),Z1942,Z1942⟩,⟨(R u49 Z2927 49),Z6970,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4098,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1286 u90 90),(R (R Z5410 u22 22) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2212 u44 44),Z6411,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3140 63),(R Z7120 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1483,(R Z5726 u96 96),Z1483,Z1483⟩,⟨Z2454,Z6578,Z2454,Z2454⟩,⟨(R u127 Z3293 127),Z7588,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5006 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1787,Z5870,Z1787,Z1787⟩,⟨(R Z2670 u20 20),(R Z6740 u74 74),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3589,(R Z7746 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3828,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u84 Z1004 84),(R (R Z5343 u22 22) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2009 104),(R Z6140 u74 74),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u26 Z2978 26),Z6993,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z260,(R (R Z4278 u22 22) u86 86),Z260,Z260⟩,⟨(R u26 (R u18 Z1306 18) 26),Z5464,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6450,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3198,(R (R Z7148 u74 74) u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z452 65),(R Z4853 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1512 26),Z5753,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2525 113),(R Z6616 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3353,(R Z7641 u118 118),Z3353,Z3353⟩⟩,⟨⟨Z711,Z5050,Z711,Z711⟩,⟨Z1834,Z5978,Z1834,Z1834⟩,⟨(R u49 Z2707 49),Z6819,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3637,(R Z7812 u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1071 u86 86),(R (R (R Z5368 u22 22) u86 86) u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2070 104),Z6236,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u127 Z3049 127),(R Z7034 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4458,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1382,Z5608,Z1382,Z1382⟩,⟨Z2338,(R Z6488 u118 118),Z2338,Z2338⟩,⟨(R u63 Z3241 63),Z7322,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4893,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5785,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6690 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3432,Z7677,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z742 79),Z5093,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1860,Z6019,Z1860,Z1860⟩,⟨(R Z2779 u22 22),Z6848,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3682⟩⟩,⟨⟨⟨Z152,Z4010,Z152,Z152⟩,⟨Z1171,(R (R Z5386 u22 22) u86 86),Z1171,Z1171⟩,⟨(R Z2104 u42 42),Z6290,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3097 u44 44),(R Z7099 u74 74),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z349,Z4676,Z349,Z349⟩,⟨(R u26 Z1407 26),Z5703,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2364,Z6548,Z2364,Z2364⟩,⟨(R u127 Z3260 127),Z7443,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4943 u22 22) u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1733 u42 42),Z5824,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2597 49),(R Z6713 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,(R Z7708 u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z760 15),Z5152,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1906,Z6066,Z1906,Z1906⟩,⟨(R u127 Z2852 127),(R Z6889 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,(R (R Z5314 u22 22) u86 86),Z934,Z934⟩,⟨(R u104 Z1954 104),(R Z6123 u74 74),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2935,Z6974,Z2935,Z2935⟩⟩,⟨⟨(R u1 Z213 1),Z4110,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1292 26),(R (R Z5414 u22 22) u86 86),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 Z2224 108),Z6418,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3154 127),(R (R Z7126 u74 74) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,(R (R Z4793 u22 22) u86 86),Z406,Z406⟩,⟨Z1494,(R Z5731 u96 96),Z1494,Z1494⟩,⟨(R Z2477 u44 44),(R Z6587 u110 110),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3316 u96 96),Z7602,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z671,Z5012,Z671,Z671⟩,⟨Z1797,Z5915,Z1797,Z1797⟩,⟨Z2678,(R Z6747 u74 74),Z2678,Z2678⟩,⟨Z3596,(R Z7766 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3832,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5350 u22 22) u86 86),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2058 104),(R (R Z6154 u74 74) u110 110),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u106 Z2997 106),Z7000,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4298 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1343,Z5477,Z1343,Z1343⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6459,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3210,(R (R Z7159 u74 74) u110 110),Z3210,Z3210⟩⟩,⟨⟨(R u26 Z473 26),(R Z4857 u96 96),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1536,Z5758,Z1536,Z1536⟩,⟨(R u113 Z2529 113),Z6626,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,(R Z7648 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z5076 u22 22) u86 86),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1847,Z5991,Z1847,Z1847⟩,⟨(R u113 Z2738 113),Z6826,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3644,Z7816,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1129,Z1129⟩,⟨(R u104 Z2074 104),Z6255,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3061 127),(R Z7056 u74 74),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4514 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1389,Z5640,Z1389,Z1389⟩,⟨(R Z2343 u110 110),Z6496,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3248 127),Z7342,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4900,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1629,Z5792,Z1629,Z1629⟩,⟨(R u49 Z2546 49),(R (R Z6696 u110 110) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3439,(R Z7685 u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z746 79),Z5125,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,(R Z6024 u118 118),Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z6859 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3688⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4038,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5391 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2110 106),Z6310,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u108 Z3109 108),(R Z7106 u74 74),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z375 u40 40),Z4710,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u84 Z1429 84),(R Z5712 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2371 u42 42),Z6558,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3265 63),Z7465,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z618,(R (R Z4948 u22 22) u86 86),Z618,Z618⟩,⟨(R Z1737 u42 42),Z5831,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2622 113),Z6721,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3505,Z7722,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z764 15),Z5159,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1919,(R Z6087 u110 110),Z1919,Z1919⟩,⟨Z2870,(R Z6895 u74 74),Z2870,Z2870⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z949 84),(R (R Z5319 u22 22) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1977,(R Z6130 u74 74),Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z6981,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4262 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1298 26),Z5433,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6436 u110 110),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3165 127),(R (R Z7133 u74 74) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4797 u22 22) u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1499,(R Z5742 u96 96),Z1499,Z1499⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6592,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3321,(R (R Z7628 u110 110) u118 118),Z3321,Z3321⟩⟩,⟨⟨Z686,Z5025,Z686,Z686⟩,⟨Z1813,Z5955,Z1813,Z1813⟩,⟨(R u84 Z2686 84),Z6784,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3616,Z7773,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5354 u22 22) u86 86),Z1023,Z1023⟩,⟨(R u104 Z2062 104),(R Z6159 u74 74),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u106 Z3008 106),Z7013,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z275,(R (R Z4306 u22 22) u86 86),Z275,Z275⟩,⟨Z1364,Z5505,Z1364,Z1364⟩,⟨(R u108 Z2293 108),Z6470,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R (R Z7168 u74 74) u110 110) u118 118),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z519 15),Z4870,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5764,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2533 113),Z6662,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3392,(R Z7656 u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5080 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1851 104),Z5998,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2745 113),Z6830,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3651,(R Z7842 u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R (R Z5377 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2078 104),Z6271,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3071,(R Z7069 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z318 15),(R Z4542 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1394,Z5650,Z1394,Z1394⟩,⟨Z2350,Z6530,Z2350,Z2350⟩,⟨(R u127 Z3252 127),Z7353,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z568,Z4916,Z568,Z568⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5806,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6702 u118 118),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3460,Z7689,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z750 79),(R Z5142 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1892,(R Z6030 u74 74),Z1892,Z1892⟩,⟨(R u127 Z2834 127),Z6871,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3703⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4072,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u26 Z1242 26),(R (R Z5395 u22 22) u86 86),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6335 u110 110),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u108 Z3116 108),(R Z7110 u74 74),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4740 u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1465,(R Z5716 u96 96),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6563 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7574 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4955 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u106 Z1756 106),Z5853,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2633 113),(R Z6729 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,(R Z7730 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z768 15),Z5163,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1924,(R Z6095 u118 118),Z1924,Z1924⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6900 u74 74),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28183 ok28183)
