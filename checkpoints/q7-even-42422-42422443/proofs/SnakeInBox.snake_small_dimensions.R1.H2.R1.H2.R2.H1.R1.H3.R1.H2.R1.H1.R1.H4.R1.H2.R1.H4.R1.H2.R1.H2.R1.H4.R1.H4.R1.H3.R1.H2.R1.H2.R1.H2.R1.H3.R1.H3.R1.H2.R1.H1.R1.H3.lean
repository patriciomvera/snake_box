import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s36843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 882780298319003656) (lf 57349)) (node (lf 8117414157133615890572) (lf 123158389325870) (lf 990902974870536228) (lf 8117414157133615890572)) (node (lf 11953940565910645915652) (lf 954855485616799784) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876131) (lf 945832893937762316) (lf 1876131) (lf 1876131))) (node (node (lf 2751668233) (lf 3522881) (lf 8707854069482969071624) (lf 2751668233)) (node (lf 127005875314855) (lf 8264843985735028801552) (lf 945863679390810168) (lf 127005875314855)) (node (lf 15906414733) (lf 954868685662224448) (lf 15906414733) (lf 15906414733)) (node (lf 16846250155) (lf 118753631862820) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187857) (lf 3441009) (lf 8117513225325939146764) (lf 1187857)) (node (lf 4362461225) (lf 819747494782369816) (lf 8707908145663846449220) (lf 4362461225)) (node (lf 64327135043605) (lf 8855364996966898057270) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329300565) (lf 122609640030264) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 48929945346069) (lf 94568940011548) (lf 8707809040083765051412) (lf 48929945346069)) (node (lf 138001394393267) (lf 7822176177757792567324) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057755) (lf 9298167939321234718810) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653501) (lf 111058459811914) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1204359) (lf 3490077) (lf 7231889363602151653384) (lf 1204359)) (node (lf 1826977) (lf 1080971125435793466) (lf 127551134302244) (lf 1826977)) (node (lf 1035945575395639430) (lf 8043618178033072422952) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852630117) (lf 860278798225293332) (lf 7852630117) (lf 7852630117))) (node (node (lf 5033517067) (lf 3195211) (lf 76969572335628) (lf 5033517067)) (node (lf 57728185999399) (lf 963864887921655824) (lf 1062960569982206008) (lf 57728185999399)) (node (lf 1695889) (lf 1008926174841929818) (lf 1695889) (lf 1695889)) (node (lf 15906726061) (lf 860290894061338662) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812111379) (lf 3506557) (lf 945837291111481364) (lf 1812111379)) (node (lf 12550856883) (lf 100059182383128) (lf 8707908146763358076998) (lf 12550856883)) (node (lf 990910679573102740) (lf 9298113878533520130106) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023607) (lf 891820484734795844) (lf 2023607) (lf 2023607))) (node (node (lf 1946378259) (lf 94569274826792) (lf 945847186716147748) (lf 1946378259)) (node (lf 1423205656064114716) (lf 1135001674567352348) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 139103053766869) (lf 122604673761288) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105583) (lf 1062972122102333528) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 7231970428395444469768) (lf 2483200005)) (node (lf 2214797329) (lf 1135020368882270286) (lf 990883185271996454) (lf 2214797329)) (node (lf 1663051) (lf 9298113868637915480104) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1004418175557320724) (lf 16577798375) (lf 16577798375))) (node (node (lf 1206980094170578948) (lf 3424599) (lf 7969759128750899150860) (lf 1206980094170578948)) (node (lf 15570641032) (lf 8855256889685120040976) (lf 7969876248729490063420) (lf 15570641032)) (node (lf 120410953392339) (lf 1080966172666970158) (lf 120410953392339) (lf 120410953392339)) (node (lf 7449731119) (lf 91267250511910) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 89619861717008) (lf 891794094777892884) (lf 1220629)) (node (lf 31339772796951) (lf 1080966172666970136) (lf 972892976018292818) (lf 31339772796951)) (node (lf 9076798001593970114710) (lf 8265123235300205346880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615723) (lf 1062972120760156228) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286173) (lf 11544059950) (lf 111055640920100) (lf 1286173)) (node (lf 16980091053) (lf 7822284264148849655836) (lf 16980091053) (lf 16980091053)) (node (lf 778331) (lf 1004423672310235144) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 129755190820972) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9597689991) (lf 3326259) (lf 7969885227341442498568) (lf 9597689991)) (node (lf 319523) (lf 1135030264486920288) (lf 882803391284674610) (lf 319523)) (node (lf 1810635) (lf 119858310889518) (lf 1810635) (lf 1810635)) (node (lf 132506789388457) (lf 122607492284452) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11610988677) (lf 3490145) (lf 7748515293456293724172) (lf 11610988677)) (node (lf 103915460059277) (lf 9298140877041540218896) (lf 7969903274725300846660) (lf 103915460059277)) (node (lf 48933972369429) (lf 1080981565829988398) (lf 48933972369429) (lf 48933972369429)) (node (lf 17248952553) (lf 1004410480989077554) (lf 17248952553) (lf 17248952553))) (node (node (lf 14295474325) (lf 13087637528) (lf 8560172037099036901396) (lf 14295474325)) (node (lf 31339772715033) (lf 981902372551442456) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398278219) (lf 8265105231896812109908) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084829) (lf 108864469893190) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 103914386186389) (lf 131954482970736) (lf 909834881834975268) (lf 103914386186389)) (node (lf 96718788228421268288241696) (lf 8855419025868775440412) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 17248821465) (lf 765688908842614796) (lf 17248821465) (lf 17248821465)) (node (lf 3219847) (lf 6272559592575707807752) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548869) (lf 3178773) (lf 990866690986508296) (lf 548869)) (node (lf 778273) (lf 131954482479150) (lf 972892974139195428) (lf 778273)) (node (lf 1630279) (lf 1134999473395974184) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 1004423672578670604) (lf 1892515) (lf 1892515))) (node (node (lf 756683911430455428) (lf 3227973) (lf 1062924286635638792) (lf 756683911430455428)) (node (lf 1035920284480454790) (lf 756683905322778640) (lf 1062957271447273528) (lf 1035920284480454790)) (node (lf 61028197556295) (lf 1080969475228827712) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930667) (lf 122610311200804) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2214731789) (lf 3178869) (lf 8560262104693537964044) (lf 2214731789)) (node (lf 7583834159) (lf 963862685005709336) (lf 909835984165224518) (lf 7583834159)) (node (lf 119311307530437) (lf 8265123229802647207990) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675403390463279188) (lf 129755190755384) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 48929945329673) (lf 878307490923020316) (lf 972858891157831700) (lf 48929945329673)) (node (lf 138001260109995) (lf 8855193845887406506012) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605853) (lf 860264503768612872) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606779068) (lf 990907373118521426) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1597579) (lf 3440927) (lf 7969795155348894924808) (lf 1597579)) (node (lf 1826971) (lf 981891934036115520) (lf 909818389160460326) (lf 1826971)) (node (lf 4765294601) (lf 7822284270745919422504) (lf 4765294601) (lf 4765294601)) (node (lf 7852564517) (lf 1004400583371014164) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3342667) (lf 909804095509135372) (lf 13624254603)) (node (lf 31338833158153) (lf 819734300642885648) (lf 1062964968028782648) (lf 31338833158153)) (node (lf 1974497) (lf 1135030262943416416) (lf 1974497) (lf 1974497)) (node (lf 16980517101) (lf 909832139229970470) (lf 16980517101) (lf 16980517101))) (node (node (lf 5570453523) (lf 3408255) (lf 1062930883167944724) (lf 5570453523)) (node (lf 16308986035) (lf 116553870065688) (lf 8117513259410799607882) (lf 16308986035)) (node (lf 47834326425623) (lf 8043708263219759530048) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 1004413780731969604) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959644171) (lf 878301994170105896) (lf 1062940778772611108) (lf 3959644171)) (node (lf 12685107357) (lf 954848888547033116) (lf 12685107357) (lf 12685107357)) (node (lf 139103053766813) (lf 1004410478170505224) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 1044956072647655516) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 8560136001704948105224) (lf 10000343173)) (node (lf 6509830161) (lf 1080980471888609364) (lf 972870983906426922) (lf 6509830161)) (node (lf 12175328513094792527882) (lf 8265123222106065813544) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911015) (lf 1062930883168165908) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940491) (lf 3391835) (lf 882782497342423052) (lf 9731940491)) (node (lf 10994520702000933650442) (lf 7896071233846752313360) (lf 7969885255928744820796) (lf 10994520702000933650442)) (node (lf 133604958691475) (lf 1008911876090232878) (lf 133604958691475) (lf 133604958691475)) (node (lf 16040943823) (lf 882810541734133802) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944596496389) (lf 864780748316999696) (lf 990873288056438804) (lf 15944596496389)) (node (lf 65424633258023) (lf 981890277923356696) (lf 1062964968565866578) (lf 65424633258023)) (node (lf 6510288983) (lf 9298167925027583557696) (lf 6510288983) (lf 6510288983)) (node (lf 16980599027) (lf 909835989198389318) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129505521677) (lf 105564659515427) (lf 127550328602660) (lf 51129505521677)) (node (lf 1564735) (lf 8855301932278463594524) (lf 1564735) (lf 1564735)) (node (lf 1827035) (lf 1062972116733624328) (lf 1827035) (lf 1827035)) (node (lf 2105597) (lf 630578717038575624) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11208351879) (lf 3211577) (lf 891787500795248648) (lf 11208351879)) (node (lf 1400995) (lf 94567663861776) (lf 945853786067976242) (lf 1400995)) (node (lf 15906463941) (lf 837769597792239670) (lf 15906463941) (lf 15906463941)) (node (lf 1925227) (lf 107764957872164) (lf 1925227) (lf 1925227))) (node (node (lf 1140973575) (lf 3195235) (lf 8707745985290935238668) (lf 1140973575)) (node (lf 103365704237196) (lf 756690501989793816) (lf 7969939303522319876164) (lf 103365704237196)) (node (lf 64327135158341) (lf 1135030259721961518) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255348851) (lf 1044940128856637490) (lf 8255348851) (lf 8255348851))) (node (node (lf 1677910035) (lf 105564055535640) (lf 7969885233938512265236) (lf 1677910035)) (node (lf 11511056563710617518104) (lf 1008926169741606936) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 104576584825608357357895706) (lf 8855419056655101018196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558109) (lf 972888576562495562) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 103914654638229) (lf 107214866432046) (lf 1044942872669356068) (lf 103914654638229)) (node (lf 140750441922720) (lf 9298239962830412316700) (lf 140750441922720) (lf 140750441922720)) (node (lf 843877) (lf 122604942196748) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 7231790284410349322248) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3375385) (lf 747672308692598792) (lf 286739)) (node (lf 188431) (lf 927848737836482614) (lf 990910671452045348) (lf 188431)) (node (lf 6912925767) (lf 7822239234749645635624) (lf 6912925767) (lf 6912925767)) (node (lf 1990851) (lf 1062926485121916940) (lf 1990851) (lf 1990851))) (node (node (lf 92368641532038) (lf 3162439) (lf 7305577262904345001996) (lf 92368641532038)) (node (lf 2751782949) (lf 8264898028930557345808) (lf 972886377069330488) (lf 2751782949)) (node (lf 12322920488879339913230) (lf 963886880033259604) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1639378441600868458) (lf 129749620613156) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9731956873) (lf 3342709) (lf 8707854071681992327180) (lf 9731956873)) (node (lf 7583637521) (lf 11543101464) (lf 945864781184254022) (lf 7583637521)) (node (lf 121510599237829) (lf 9298239977124063477814) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986896983) (lf 14966227000) (lf 7986896983) (lf 7986896983))) (node (node (lf 48932092846089) (lf 981874339434151964) (lf 8707908119275567382548) (lf 48932092846089)) (node (lf 9224227824150620029082) (lf 837764099160358940) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 105012487553032) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056887) (lf 1062964968028889170) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1089541) (lf 3277089) (lf 891787497708126216) (lf 1089541)) (node (lf 1564815) (lf 1080971125838446656) (lf 1062940778772758566) (lf 1564815)) (node (lf 7047159877) (lf 9298023796645367906344) (lf 7047159877) (lf 7047159877)) (node (lf 15906676933) (lf 882786897200971796) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 3490127) (lf 1044912086343516172) (lf 13624500363)) (node (lf 7046897705) (lf 954842291477266448) (lf 1062968266563715128) (lf 7046897705)) (node (lf 131956429406352) (lf 927841584031383598) (lf 131956429406352) (lf 131956429406352)) (node (lf 139104127590573) (lf 972882534013272102) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 107215269134371) (lf 8707610881700160389140) (lf 12013707411)) (node (lf 12685041813) (lf 138546786975768) (lf 8560262138778398425162) (lf 12685041813)) (node (lf 119311441748167) (lf 7896161332227578953792) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753999036632) (lf 972885278027612228) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 12550643867) (lf 954870334661230632) (lf 909820588183601188) (lf 12550643867)) (node (lf 139100906021021) (lf 7084369465202851627036) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101304989) (lf 909801897895477256) (lf 15101304989) (lf 15101304989)) (node (lf 2023647) (lf 1062972122370768988) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221666949) (lf 3326251) (lf 7748515291257270468616) (lf 13221666949)) (node (lf 12953329821) (lf 1080981571400237142) (lf 7969876238833885413418) (lf 12953329821)) (node (lf 15772278987) (lf 9298167911833444024360) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266164902) (lf 105013293514772) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720901) (lf 3277149) (lf 972854491232010252) (lf 86321394720901)) (node (lf 129205167038635) (lf 9298023783451228373008) (lf 972880881390387260) (lf 129205167038635)) (node (lf 8043744303020015894674) (lf 981897974504865838) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584211053) (lf 1004421475568648234) (lf 7584211053) (lf 7584211053))) (node (node (lf 10182981044251920580612) (lf 963877532305375248) (lf 7231970434992514236436) (lf 10182981044251920580612)) (node (lf 135801968418983) (lf 1008919572671741976) (lf 1062968267100749912) (lf 135801968418983)) (node (lf 53332287332377) (lf 8265105228598277226574) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846315739) (lf 1004421477447696454) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569869) (lf 116561320181844) (lf 909830483788398628) (lf 51131384569869)) (node (lf 516143) (lf 8043735265026314502172) (lf 516143) (lf 516143)) (node (lf 53332555800609) (lf 666609717040283660) (lf 53332555800609) (lf 53332555800609)) (node (lf 2105585) (lf 7305541231908302716936) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 7969939270536971042824) (lf 13356032135)) (node (lf 10773348921001831055364) (lf 954842291477086224) (lf 1062947376379822130) (lf 10773348921001831055364)) (node (lf 15906463885) (lf 1008906383632629814) (lf 15906463885) (lf 15906463885)) (node (lf 7181262891) (lf 108858027065380) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301723143) (lf 3342691) (lf 8560181039900245147660) (lf 5301723143)) (node (lf 1062952877763674252) (lf 954848888546885656) (lf 945863681672626244) (lf 1062952877763674252)) (node (lf 64327672078421) (lf 8264979114614571089974) (lf 64327672078421) (lf 64327672078421)) (node (lf 7718199347) (lf 107764957872184) (lf 7718199347) (lf 7718199347))) (node (node (lf 5838921751) (lf 116561319460888) (lf 891794097865015316) (lf 5838921751)) (node (lf 33539064422427) (lf 1135030259721961496) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003407855771) (lf 9298239993616737894484) (lf 138003407855771) (lf 138003407855771)) (node (lf 68726792364093) (lf 1004423676739420234) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572181645) (lf 107215269134382) (lf 945864778902454308) (lf 121506572181645)) (node (lf 614467) (lf 864785697729937448) (lf 614467) (lf 614467)) (node (lf 876647) (lf 882810539720867852) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 7969660047360073564168) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 8560036922513145774088) (lf 1204357)) (node (lf 1319067) (lf 1080971125167358006) (lf 1044956066809085988) (lf 1319067)) (node (lf 127008023044231) (lf 9297978760649094119464) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315726437) (lf 122604942688268) (lf 7315726437) (lf 7315726437))) (node (node (lf 1812045835) (lf 3375433) (lf 8117234002149041668108) (lf 1812045835)) (node (lf 3825541159) (lf 819749699845537808) (lf 108859436351544) (lf 3825541159)) (node (lf 13893165199) (lf 1135023665873649748) (lf 13893165199) (lf 13893165199)) (node (lf 16175177963) (lf 14966226980) (lf 16175177963) (lf 16175177963))) (node (node (lf 10805715081) (lf 3219847) (lf 747678904554389524) (lf 10805715081)) (node (lf 32439284424723) (lf 116559775957016) (lf 972886378948526150) (lf 32439284424723)) (node (lf 990910679573217476) (lf 8265006138411358617658) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986667575) (lf 990895278490615868) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252196339615170568) (lf 1080971123422527516) (lf 801731996492808228) (lf 84628054252196339615170568)) (node (lf 35738222026781) (lf 963864888726962204) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101305051) (lf 1004396184519131144) (lf 15101305051) (lf 15101305051)) (node (lf 909407) (lf 122609640308818) (lf 909407) (lf 909407)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 990866690986672136) (lf 4630585349)) (node (lf 2214830105) (lf 981897981551394894) (lf 7969885243834116915238) (lf 2214830105)) (node (lf 1477237858288320580) (lf 9298086847040151207976) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 7047274535) (lf 909832138022010900) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887580933094851559428) (lf 3277139) (lf 7969741114352389636108) (lf 9887580933094851559428)) (node (lf 11342758024) (lf 1080943082922688528) (lf 1062977062656868408) (lf 11342758024)) (node (lf 102158438020456222141603906) (lf 1135007169977434158) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1957999) (lf 1062954526560845862) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 756694357259911184) (lf 765693308298412052) (lf 12013756563)) (node (lf 12617924756) (lf 1008906378532012056) (lf 8707854105766852788298) (lf 12617924756)) (node (lf 118211661586583) (lf 8043744292016778559552) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999036632) (lf 1004423676336767044) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 12550627467) (lf 1080956280485314600) (lf 97864319909924) (lf 12550627467)) (node (lf 106115557073053) (lf 7822257242551085383708) (lf 106115557073053) (lf 106115557073053)) (node (lf 16980353181) (lf 972882532000006152) (lf 16980353181) (lf 16980353181)) (node (lf 9445859000902036996286) (lf 1062977068226936936) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4764803079) (lf 3162419) (lf 8707745983091911983112) (lf 4764803079)) (node (lf 15101075617) (lf 1080983770423492698) (lf 846774594265645106) (lf 15101075617)) (node (lf 15772246155) (lf 105564659515438) (lf 15772246155) (lf 15772246155)) (node (lf 16175145191) (lf 122606686879780) (lf 16175145191) (lf 16175145191))) (node (node (lf 10537279629) (lf 3375457) (lf 7748479264659274694668) (lf 10537279629)) (node (lf 1053944578930204834) (lf 8855391997673941401616) (lf 8560181070686570725444) (lf 1053944578930204834)) (node (lf 1744981) (lf 1080980466318344238) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 93466273767466) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108525670547) (lf 1135014318145765392) (lf 7453367392674450538516) (lf 117108525670547)) (node (lf 1107989974220062870) (lf 981901273039798296) (lf 1062977063193772136) (lf 1107989974220062870)) (node (lf 15101272279) (lf 8855446074954330406990) (lf 15101272279) (lf 15101272279)) (node (lf 16846119099) (lf 1044943978019749958) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280076) (lf 123158389948512) (lf 1044938474622779428) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 8265105201110486532124) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450695200) (lf 122604942032908) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248821441) (lf 8559919828922833928200) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1677795333) (lf 3375425) (lf 8560262102494514708488) (lf 1677795333)) (node (lf 30239724216359) (lf 774704907478597648) (lf 990895278289027128) (lf 30239724216359)) (node (lf 1941725) (lf 981886984891613242) (lf 1941725) (lf 1941725)) (node (lf 15906726059) (lf 122609103093796) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892722831) (lf 3260781) (lf 8117477196528920117260) (lf 13892722831)) (node (lf 7449468971) (lf 1080949679992307736) (lf 972885279436898372) (lf 7449468971)) (node (lf 64327403610133) (lf 8265006136212335362102) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315699) (lf 111063492804664) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642887) (lf 123158389325848) (lf 909808496374530068) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 6715371533333206204444) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 8855446079352376918102) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180253) (lf 1062960569982378058) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8117288054694580748428) (lf 117660831105070) (lf 1062958370958917668) (lf 8117288054694580748428)) (node (lf 1663171) (lf 819747494782418984) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 891789698409218060) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 666607519426314248) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90117) (lf 3457297) (lf 891787497707962376) (lf 90117)) (node (lf 270363) (lf 131948911902755) (lf 1044946171204288548) (lf 270363)) (node (lf 15369674949) (lf 963862685005758504) (lf 15369674949) (lf 15369674949)) (node (lf 1925351) (lf 972854491702034444) (lf 1925351) (lf 1925351))) (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 990866692597579784) (lf 79790579942186610048679940)) (node (lf 127005875298439) (lf 8855139796094808195088) (lf 972885277557686328) (lf 127005875298439)) (node (lf 15906611341) (lf 963875884916981824) (lf 15906611341) (lf 15906611341)) (node (lf 15772246187) (lf 122610042732580) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973581) (lf 3457393) (lf 8707809035685718540300) (lf 1140973581)) (node (lf 3154452497) (lf 864783491727163416) (lf 1044942873474957380) (lf 3154452497)) (node (lf 102762089264516544363790356) (lf 8855392018564662329398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936101522781798484) (lf 118760074313784) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 31337759301641) (lf 107213927710748) (lf 945837293393559572) (lf 31337759301641)) (node (lf 103916399583387) (lf 7895963154052764991516) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555816989) (lf 9298239996915272777818) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224522429) (lf 122609103437898) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335431) (lf 3522845) (lf 7453250292487068925960) (lf 1335431)) (node (lf 1269911) (lf 927848738507571264) (lf 129750157590564) (lf 1269911)) (node (lf 8486466157489704943750) (lf 8855274917277769089064) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693637) (lf 1004393986301149204) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3244363) (lf 846753699786424332) (lf 9597722763)) (node (lf 3825541157) (lf 1008900884195442704) (lf 111058459639864) (lf 3825541157)) (node (lf 16175079631) (lf 1080983768879988826) (lf 16175079631) (lf 16175079631)) (node (lf 139104396091621) (lf 882810541465698342) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3422724115) (lf 3539325) (lf 972858889278357524) (lf 3422724115)) (node (lf 12282388627) (lf 102258474074136) (lf 1044943972986585158) (lf 12282388627)) (node (lf 1761367) (lf 8855446063959214129210) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 1004411581708681284) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946378251) (lf 107213927809064) (lf 972868784883023908) (lf 1946378251)) (node (lf 12953559227) (lf 819740897712652316) (lf 12953559227) (lf 12953559227)) (node (lf 121510733455517) (lf 860290892048072712) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105567) (lf 118760074543192) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 7305757404690416893960) (lf 4630683653)) (node (lf 4362346521) (lf 963886881576763476) (lf 1062940779310055462) (lf 4362346521)) (node (lf 58829979607051) (lf 8265105207707556298792) (lf 58829979607051) (lf 58829979607051)) (node (lf 15638257863) (lf 1004421474092253204) (lf 15638257863) (lf 15638257863))) (node (node (lf 1206980094371930116) (lf 3490135) (lf 7969795157547918180364) (lf 1206980094371930116)) (node (lf 1400875) (lf 7084387473004291375120) (lf 8117450201319434911804) (lf 1400875)) (node (lf 133605092925651) (lf 927847081589604398) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194347) (lf 122606687518758) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944596496403) (lf 107212047761424) (lf 909808493555810324) (lf 15944596496403)) (node (lf 65424767508531) (lf 927847081589604376) (lf 8707854110164899299410) (lf 65424767508531)) (node (lf 1777753) (lf 8855419045659984740416) (lf 1777753) (lf 1777753)) (node (lf 8389615707) (lf 107764958265412) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944730714125) (lf 11543273518) (lf 115454224302116) (lf 15944730714125)) (node (lf 16980091037) (lf 7896071240443822080028) (lf 16980091037) (lf 16980091037)) (node (lf 778327) (lf 1044940126038065160) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 129750157590623) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 8117459179931387346952) (lf 10134560903)) (node (lf 352291) (lf 1135039060579942512) (lf 7969885250431186681906) (lf 352291)) (node (lf 1941707) (lf 123156845821998) (lf 1941707) (lf 1941707)) (node (lf 15638241449) (lf 12818251812) (lf 15638241449) (lf 15638241449))) (node (node (lf 11611119757) (lf 3514795) (lf 7969876222341210996748) (lf 11611119757)) (node (lf 130304812884139) (lf 8855446040869469945872) (lf 8560199085085080240196) (lf 130304812884139)) (node (lf 51132995625029) (lf 1135024762163740718) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731837160) (lf 945860937054306354) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14295408773) (lf 10939121688) (lf 8707745989688981749780) (lf 14295408773)) (node (lf 35737953443865) (lf 1008923970718318616) (lf 35737953443865) (lf 35737953443865)) (node (lf 50033349713947) (lf 8855401042256591503444) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019293) (lf 108859436556358) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121506572230805) (lf 100066497314862) (lf 945863679390810148) (lf 121506572230805)) (node (lf 106115624304800) (lf 9298140883638609985564) (lf 106115624304800) (lf 106115624304800)) (node (lf 15101272225) (lf 860285394758287372) (lf 15101272225) (lf 15101272225)) (node (lf 3227907) (lf 6567707497755597504520) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 90119) (lf 3277077) (lf 1044909887320260616) (lf 90119)) (node (lf 221207) (lf 138549404860462) (lf 990907372917112868) (lf 221207)) (node (lf 5839118407) (lf 6863008542915004121128) (lf 5839118407) (lf 5839118407)) (node (lf 1990891) (lf 1044940126306500620) (lf 1990891) (lf 1990891))) (node (node (lf 79174032212100) (lf 3260741) (lf 666609713080860684) (lf 79174032212100)) (node (lf 8486322021408760414342) (lf 6715371526736136437776) (lf 107759924707384) (lf 8486322021408760414342)) (node (lf 43435743043599) (lf 1135012670757371968) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930661) (lf 127556167467044) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2214731785) (lf 3228021) (lf 8707836057283482812428) (lf 2214731785)) (node (lf 7583686673) (lf 1008898681950502936) (lf 7969939304621831503942) (lf 7583686673)) (node (lf 119311307530389) (lf 8855419040162426601526) (lf 119311307530389) (lf 119311307530389)) (node (lf 13724936101522781798484) (lf 129749620613176) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 48932092846101) (lf 927848736091652124) (lf 8560280123490093989908) (lf 48932092846101)) (node (lf 138001260109979) (lf 9297915703657241051164) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057749) (lf 630578720997998600) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513899808129212) (lf 1004423677276291154) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335443) (lf 3473695) (lf 801715508247674888) (lf 1335443)) (node (lf 1237135) (lf 1008911880586788928) (lf 972868784883171366) (lf 1237135)) (node (lf 7047159879) (lf 7896071247040891846696) (lf 7047159879) (lf 7047159879)) (node (lf 6778560549) (lf 105013293023252) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3359055) (lf 945832893064970252) (lf 11476787339)) (node (lf 57728185999397) (lf 837748699420803088) (lf 115456506216504) (lf 57728185999397)) (node (lf 1843345) (lf 1135039059036438640) (lf 1843345) (lf 1843345)) (node (lf 139104396091565) (lf 909818390569893926) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 82814444134824463330082835) (lf 3441023) (lf 81371645378580) (lf 82814444134824463330082835)) (node (lf 16308920467) (lf 117653515911192) (lf 8707809069770579001418) (lf 16308920467)) (node (lf 103366625961301253300994070) (lf 8265069192104676802624) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577650871) (lf 945863686705791044) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 864783498371137576) (lf 91267250044964) (lf 6107389979)) (node (lf 16980091067) (lf 1008892084880785436) (lf 16980091067) (lf 16980091067)) (node (lf 15101305045) (lf 891817738707189768) (lf 15101305045) (lf 15101305045)) (node (lf 2056415) (lf 1044956066809110620) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221568645) (lf 3195179) (lf 846751504521461768) (lf 13221568645)) (node (lf 6510092321) (lf 1135023667417153620) (lf 990885382684344362) (lf 6510092321)) (node (lf 12175328519691862294538) (lf 8855419032465845207080) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577781959) (lf 1062954525352886292) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049483) (lf 3490139) (lf 891789696731381772) (lf 95118293049483)) (node (lf 10994736874783047434250) (lf 8043645186436697161744) (lf 8117459208518689669180) (lf 10994736874783047434250)) (node (lf 133605361377491) (lf 1080969471201902638) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911055) (lf 1004410480452206634) (lf 16040911055) (lf 16040911055))) (node (node (lf 46731190542357) (lf 878307490117713936) (lf 1044916484390191124) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 1008911876090232856) (lf 8560280160873489334360) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 9298239982621621616704) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599019) (lf 909835982755938374) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537050976269) (lf 105564660326464) (lf 129749620293668) (lf 33537050976269)) (node (lf 532543) (lf 9298023790048298139676) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 105012488208392) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 630578718380752904) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355835527) (lf 3277113) (lf 7969903241739952013320) (lf 13355835527)) (node (lf 1466531) (lf 79167924404240) (lf 972875383832248370) (lf 1466531)) (node (lf 13624713357) (lf 864791195556511798) (lf 13624713357) (lf 13624713357)) (node (lf 7315742795) (lf 107758515421220) (lf 7315742795) (lf 7315742795))) (node (node (lf 3154255887) (lf 3228003) (lf 882782500563746828) (lf 3154255887)) (node (lf 129754989961386) (lf 94568469200920) (lf 8117513256112264724548) (lf 129754989961386)) (node (lf 46734814781461) (lf 1135039055815114798) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679251) (lf 105015306780722) (lf 7852679251) (lf 7852679251))) (node (node (lf 1677910023) (lf 107215269134360) (lf 8117459186528457113620) (lf 1677910023)) (node (lf 1405158271937216536) (lf 1080983764853276696) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 121510733439179) (lf 9298140914424935563348) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 1004421477716131914) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682645) (lf 105557411610659) (lf 1062957271447273508) (lf 121506840682645)) (node (lf 1597507) (lf 94569274654760) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 860290892316508172) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 7305577260705321746440) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 6936723444023752441864) (lf 77978150488493595035746308)) (node (lf 778263) (lf 954870335600754742) (lf 1044953867785797668) (lf 778263)) (node (lf 5839052807) (lf 7896026211044618059816) (lf 5839052807) (lf 5839052807)) (node (lf 1597603) (lf 1062972117002059788) (lf 1597603) (lf 1597603))) (node (node (lf 92368641532036) (lf 3211591) (lf 7453151215494289850380) (lf 92368641532036)) (node (lf 31338833174565) (lf 8855193839290336739344) (lf 990900775847247928) (lf 31338833174565)) (node (lf 13893198023) (lf 981901278542774356) (lf 13893198023) (lf 13893198023)) (node (lf 1639378441399517284) (lf 129757338239012) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 88520417976457) (lf 3252619) (lf 990868891620835340) (lf 88520417976457)) (node (lf 7583834129) (lf 100067101294616) (lf 8117540278809540624454) (lf 7583834129)) (node (lf 121510599237781) (lf 7600923351756606799930) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986896951) (lf 882810542942093372) (lf 7986896951) (lf 7986896951))) (node (node (lf 84626873552489231146975240) (lf 981891931620196380) (lf 1044916485195890708) (lf 84626873552489231146975240)) (node (lf 9224227824150619963546) (lf 864785696924631068) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492374438441861204) (lf 74773166325768) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056863) (lf 1062972121699680338) (lf 1056863) (lf 1056863)))) (node (node (node (lf 872488965) (lf 3178789) (lf 909801896486043656) (lf 872488965)) (node (lf 1826959) (lf 1135012667535654947) (lf 8117414160427787976742) (lf 1826959)) (node (lf 5973254153) (lf 7822347321140702724136) (lf 5973254153) (lf 5973254153)) (node (lf 129757943210180) (lf 1004410478975811604) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 7453250302387237781643) (lf 3539279) (lf 1062926485121433612) (lf 7453250302387237781643)) (node (lf 7046766601) (lf 963849490866225168) (lf 118755041148984) (lf 7046766601)) (node (lf 1728595) (lf 954863182198259758) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 1004421475300212774) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 123158389325859) (lf 747678909788897300) (lf 14161191059)) (node (lf 1540274) (lf 837769590141796376) (lf 8707836091368343273546) (lf 1540274)) (node (lf 135804250415315) (lf 8265096213702441074752) (lf 135804250415315) (lf 135804250415315)) (node (lf 17181884648) (lf 1004421477313478724) (lf 17181884648) (lf 17181884648))) (node (node (lf 14698127515) (lf 963877533915988008) (lf 1044928579017981988) (lf 14698127515)) (node (lf 12953559213) (lf 8264961085922410414108) (lf 12953559213) (lf 12953559213)) (node (lf 139103322218653) (lf 1004413776705437704) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023615) (lf 120959097798748) (lf 2023615) (lf 2023615)))) (node (node (node (lf 882786900221427845) (lf 3359023) (lf 7969876220142187741192) (lf 882786900221427845)) (node (lf 15100813469) (lf 1135024766928781398) (lf 1062942978333311018) (lf 15100813469)) (node (lf 13893197963) (lf 9298239969427482083368) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 122605479559188) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743109) (lf 3293533) (lf 990868890009927692) (lf 95117487743109)) (node (lf 129204227498123) (lf 8265069165716397735952) (lf 7453376426261984362564) (lf 129204227498123)) (node (lf 8929188018558074372242) (lf 1008919572671741998) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194665) (lf 990896932791222314) (lf 7584194665) (lf 7584194665))) (node (node (lf 10182981046450943836164) (lf 981891930814890000) (lf 7969840197942238478356) (lf 10182981046450943836164)) (node (lf 855784546461073558) (lf 1080977167783411736) (lf 8707908158857985982556) (lf 855784546461073558)) (node (lf 5973385241) (lf 8265123242996786741326) (lf 5973385241) (lf 5973385241)) (node (lf 16846315707) (lf 990900782491205702) (lf 16846315707) (lf 16846315707))) (node (node (lf 85835946946058649289785356) (lf 119858310889507) (lf 945859281344233508) (lf 85835946946058649289785356)) (node (lf 1581247) (lf 8265096193911231774748) (lf 1581247) (lf 1581247)) (node (lf 12987084341976450695256) (lf 1004384090159480844) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105569) (lf 7453115184498247565320) (lf 2105569) (lf 2105569)))) (node (node (node (lf 7305658333200028598407) (lf 3522875) (lf 8117513223126915891208) (lf 7305658333200028598407)) (node (lf 10773348921001831055364) (lf 1008885487810838544) (lf 882808885621522488) (lf 10773348921001831055364)) (node (lf 1810629) (lf 1080963977670688822) (lf 1810629) (lf 1810629)) (node (lf 16040960235) (lf 122608834625572) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301985295) (lf 3211625) (lf 8707754992490189996044) (lf 5301985295)) (node (lf 129754989961356) (lf 963856087935844376) (lf 8117540277710028996676) (lf 129754989961356)) (node (lf 51133264076821) (lf 8855274924974350483510) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880275) (lf 107758515421240) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159251) (lf 117658683621400) (lf 7748542319452104507412) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 1135039055815114776) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029675210) (lf 8265123247394833252438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 1044946177043005514) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719730837) (lf 113260637044782) (lf 972886377069330468) (lf 121508719730837)) (node (lf 680003) (lf 1008900885806055464) (lf 680003) (lf 680003)) (node (lf 942183) (lf 882782499154460684) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 8117233999950018412552) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 8707610875103090622472) (lf 1335429)) (node (lf 1319063) (lf 878307492936286266) (lf 1062970465587003428) (lf 1319063)) (node (lf 1035945575865442498) (lf 7084387486198430908456) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852597349) (lf 105013292859412) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885787659) (lf 3424585) (lf 8707529812508821061644) (lf 2885787659)) (node (lf 2751782921) (lf 837764098355052560) (lf 945866977925742648) (lf 2751782921)) (node (lf 8781650092016033906830) (lf 1008923975818674262) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873069) (lf 860280998456541222) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 720655664502898824) (lf 3375485) (lf 81367618846740) (lf 720655664502898824)) (node (lf 11289920815357227327522) (lf 117659287601176) (lf 8560280150977884684358) (lf 11289920815357227327522)) (node (lf 990910679573217428) (lf 8855301948771138011194) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023667) (lf 1044940129527726140) (lf 2023667) (lf 2023667))) (node (node (lf 84628054252200188107210760) (lf 1135014318951071772) (lf 91263223513124) (lf 84628054252200188107210760)) (node (lf 68723839311931) (lf 981879287236476956) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218715) (lf 860285394489851912) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 990910671653404760) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 1044909887320424456) (lf 1409392645)) (node (lf 2214830097) (lf 1008919577168183374) (lf 8560199068592405823526) (lf 2214830097)) (node (lf 1477229060987322376) (lf 7896161319033439420456) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 7986798663) (lf 909808494965243924) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887580933094851559428) (lf 3293523) (lf 8117315066942334484492) (lf 9887580933094851559428)) (node (lf 15570641062) (lf 1134986279256440848) (lf 127551134302264) (lf 15570641062)) (node (lf 102157552558725185994768402) (lf 864793387331960878) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584211023) (lf 1062940778773078054) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 878294295977984016) (lf 7748434233061047418900) (lf 14161240211)) (node (lf 1540244) (lf 1080963973643681816) (lf 990902976481296458) (lf 1540244)) (node (lf 9076798002144061571270) (lf 8265105220901695832128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17181769944) (lf 1044942878508122180) (lf 17181769944) (lf 17181769944))) (node (node (lf 14698111115) (lf 1080971124227833896) (lf 103358120001572) (lf 14698111115)) (node (lf 139101174472877) (lf 8264979100320919928860) (lf 139101174472877) (lf 139101174472877)) (node (lf 9298167940976811344028) (lf 1004421473286946824) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105473) (lf 1062977062656868447) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617368583) (lf 3195187) (lf 882780301540491272) (lf 2617368583)) (node (lf 1008911880453062800) (lf 1135026965952036954) (lf 7305793456577180106802) (lf 1008911880453062800)) (node (lf 129207314800843) (lf 113261241024558) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789404841) (lf 105014769303588) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11611021453) (lf 3408225) (lf 7969840193544191967244) (lf 11611021453)) (node (lf 1053936882281627786) (lf 8265105194513416765456) (lf 8707755023276515573828) (lf 1053936882281627786)) (node (lf 51133264076883) (lf 1135023662652096558) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194345) (lf 122606955954218) (lf 16175194345) (lf 16175194345))) (node (node (lf 14295408787) (lf 107212852920344) (lf 7748515297854340235284) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 1008922871206674456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 9298167932724164952142) (lf 15101272277) (lf 15101272277)) (node (lf 9298289549712696230074) (lf 1062958376529264710) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663780156267462668) (lf 131952938975267) (lf 1062952873400696868) (lf 85837127663780156267462668)) (node (lf 4362575929) (lf 8855401011470265925660) (lf 4362575929) (lf 4362575929)) (node (lf 12987084341976450662432) (lf 860278797688422412) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3162371) (lf 8707493781512778776584) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541666230281) (lf 3408193) (lf 8707836055084459556872) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 702640709794234384) (lf 103361878130744) (lf 88859811084653856798556166)) (node (lf 1810573) (lf 1080966176693944378) (lf 1810573) (lf 1810573)) (node (lf 16040943819) (lf 115461539381284) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706443) (lf 3309933) (lf 8707773006888699510796) (lf 13892706443)) (node (lf 3154436111) (lf 1134992876326060056) (lf 8560280149878373056580) (lf 3154436111)) (node (lf 64327672045637) (lf 8855301946572114755638) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 111057050353720) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429905047) (lf 131952334995480) (lf 7969939277134040809492) (lf 14429905047)) (node (lf 94905178124557991190806554) (lf 6862945485923151052828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956382669815962) (lf 9298167937122211463254) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180221) (lf 1062972121162809418) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117414157133615939732) (lf 119857706909742) (lf 108859436351524) (lf 8117414157133615939732)) (node (lf 1728707) (lf 837761893560336424) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 909832137485139980) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 747672307484622856) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3490065) (lf 909801896485879816) (lf 155653)) (node (lf 270359) (lf 131952334995502) (lf 1062960569982205988) (lf 270359)) (node (lf 14295801989) (lf 1008898681950552104) (lf 14295801989) (lf 14295801989)) (node (lf 1990887) (lf 990896930777956364) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454791) (lf 3178821) (lf 8707908112678497615880) (lf 92918464454791)) (node (lf 819747502366670982) (lf 9297861653864642740240) (lf 990899676335603768) (lf 819747502366670982)) (node (lf 1062970471896088716) (lf 981890283426496576) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 9224444023324234301610) (lf 120959097602084) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973577) (lf 3482023) (lf 945832895347048460) (lf 1140973577)) (node (lf 7583686697) (lf 927833887449874456) (lf 1062957271984472132) (lf 7583686697)) (node (lf 102762974726248130400632852) (lf 8265105215404137693238) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1675407238955417700) (lf 122610042732600) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 31338296188949) (lf 89620667023388) (lf 8117540251321749930004) (lf 31338296188949)) (node (lf 138001394393259) (lf 8043537106642709839900) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605909) (lf 9298240000213807661152) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606910172) (lf 1004421478253002834) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1597575) (lf 3359007) (lf 7231925392399170682888) (lf 1597575)) (node (lf 1269903) (lf 954870336271843392) (lf 801732000922091558) (lf 1269903)) (node (lf 5973270597) (lf 9297996775047603634216) (lf 5973270597) (lf 5973270597)) (node (lf 7315693605) (lf 860280997248581652) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403029131) (lf 3260747) (lf 882782497342259212) (lf 10403029131)) (node (lf 2751766537) (lf 1080958478233501712) (lf 972892974139195448) (lf 2751766537)) (node (lf 15101190289) (lf 1135026964408533082) (lf 15101190289) (lf 15101190289)) (node (lf 16175177957) (lf 1004410480183771174) (lf 16175177957) (lf 16175177957))) (node (node (lf 5570207763) (lf 3359103) (lf 990873288056274964) (lf 5570207763)) (node (lf 16308953267) (lf 105557411610648) (lf 1062958371496099910) (lf 16308953267)) (node (lf 48934106587207) (lf 9298167921729048674362) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880247) (lf 909834889686761540) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 92369915854888) (lf 990883183660941348) (lf 3959660571)) (node (lf 106115557187757) (lf 837755296490569756) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980353243) (lf 882810539452432392) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 118755041206360) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 7969840191345168711688) (lf 4630814725)) (node (lf 6509830169) (lf 981901280086278228) (lf 801734199945347114) (lf 6509830169)) (node (lf 12175328519692063694914) (lf 8855401018067335692328) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15638257831) (lf 990873288258060308) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720907) (lf 3539287) (lf 801717707270930444) (lf 86321394720907)) (node (lf 32438747488267) (lf 8855274904083629555728) (lf 8560172059089269456956) (lf 32438747488267)) (node (lf 118211795902611) (lf 954868679756480558) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175194343) (lf 105014769418282) (lf 16175194343) (lf 16175194343))) (node (node (lf 46730922074131) (lf 878301992559493136) (lf 945837291111645204) (lf 46730922074131)) (node (lf 31339772698647) (lf 954868679756480536) (lf 990907374527807570) (lf 31339772698647)) (node (lf 53332287348821) (lf 9298140903429819285568) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389615675) (lf 107759924928580) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069845) (lf 13087637550) (lf 118753161838628) (lf 51129237069845)) (node (lf 139100905906333) (lf 8043645193033766928412) (lf 139100905906333) (lf 139100905906333)) (node (lf 778319) (lf 1062954524547579912) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 129757338304620) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208302727) (lf 3506487) (lf 8560181037701221892104) (lf 11208302727)) (node (lf 417827) (lf 702640708586242064) (lf 891810590539431986) (lf 417827)) (node (lf 1663117) (lf 131952938975278) (lf 1663117) (lf 1663117)) (node (lf 16175145129) (lf 14965735460) (lf 16175145129) (lf 16175145129))) (node (node (lf 6346382602072256233604) (lf 3539297) (lf 8117450174931155845132) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 9298167898639304491024) (lf 8707773037675025088580) (lf 130303739125901)) (node (lf 64327672045651) (lf 1008926169741606958) (lf 64327672045651) (lf 64327672045651)) (node (lf 1990771) (lf 972882534818578482) (lf 1990771) (lf 1990771))) (node (node (lf 954848892909928580) (lf 13086605336) (lf 882786898610257940) (lf 954848892909928580)) (node (lf 1405158271937331240) (lf 1080981565829988376) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 104576584825608357357961290) (lf 9298122900026426048596) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727731888189) (lf 122608835002438) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 103914386186381) (lf 107214597963822) (lf 972885277557686308) (lf 103914386186381)) (node (lf 140750441922748) (lf 8855446047466539712540) (lf 140750441922748) (lf 140750441922748)) (node (lf 17248821409) (lf 105012756152332) (lf 17248821409) (lf 17248821409)) (node (lf 3252619) (lf 666607515399782408) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 1062924286098178056) (lf 155655)) (node (lf 221199) (lf 138551552344110) (lf 1062964968028782628) (lf 221199)) (node (lf 6912860231) (lf 7084369471799921393704) (lf 6912860231) (lf 6912860231)) (node (lf 1925315) (lf 1044912086343999500) (lf 1925315) (lf 1925315))) (node (node (lf 756683911430455428) (lf 3293509) (lf 666609714423037964) (lf 756683911430455428)) (node (lf 1035927981061849222) (lf 7084306408210998558736) (lf 909835981346619448) (lf 1035927981061849222)) (node (lf 12322920488879339946054) (lf 1008919577772163150) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13429788193594314408036) (lf 127550328922148) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10035172900632860393480) (lf 3277173) (lf 972854493111320588) (lf 10035172900632860393480)) (node (lf 4362412049) (lf 1080956277062172696) (lf 8117513257211776352326) (lf 4362412049)) (node (lf 121510330785941) (lf 8855446061760190873654) (lf 121510330785941) (lf 121510330785941)) (node (lf 1675407238955302996) (lf 129757338239032) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 31338296188937) (lf 954870333855924252) (lf 8707854076080038838292) (lf 31338296188937)) (node (lf 7010609527555859234970) (lf 94568469348380) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555767837) (lf 860268901815189512) (lf 53332555767837) (lf 53332555767837)) (node (lf 1139548160517701820) (lf 1044950575089516626) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597587) (lf 3490079) (lf 846751500763332616) (lf 1597587)) (node (lf 1564823) (lf 1008913531800387648) (lf 990883183661088806) (lf 1564823)) (node (lf 5973270537) (lf 8265006128515753967656) (lf 5973270537) (lf 5973270537)) (node (lf 15906709733) (lf 122605479067668) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476885643) (lf 3440975) (lf 972854491231846412) (lf 11476885643)) (node (lf 57727112224777) (lf 864770297587679248) (lf 990910671452045368) (lf 57727112224777)) (node (lf 1974417) (lf 837769590141796398) (lf 1974417) (lf 1974417)) (node (lf 16175177901) (lf 945860936248999974) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 3506559) (lf 747678905762365460) (lf 10134659219)) (node (lf 133603213598867) (lf 123151745138712) (lf 945866980207509578) (lf 133603213598867)) (node (lf 103367511432038939215151126) (lf 8855365002464456196160) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577798361) (lf 945863680263340100) (lf 16577798361) (lf 16577798361))) (node (node (lf 10537361555) (lf 878307491728326696) (lf 93462246801444) (lf 10537361555)) (node (lf 103916399599773) (lf 1080949679992455196) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709890928797) (lf 1004411577682149384) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056383) (lf 1062970471157170268) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10000375941) (lf 3244331) (lf 7305793433487435923464) (lf 10000375941)) (node (lf 87046201075363972785569808) (lf 981902379597906006) (lf 93466273447978) (lf 87046201075363972785569808)) (node (lf 99740291233317385788735498) (lf 9298140890235679752232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781927) (lf 1062930883168428052) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246859) (lf 3178845) (lf 909804095509299212) (lf 10537246859)) (node (lf 10994736881380117200906) (lf 8265006115321614434320) (lf 8560181066288524214332) (lf 10994736881380117200906)) (node (lf 133605361344659) (lf 1135012667535654958) (lf 133605361344659) (lf 133605361344659)) (node (lf 1080995317913796814) (lf 891817740988891178) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 46730922074117) (lf 927848735286345744) (lf 1062930883168108564) (lf 46730922074117)) (node (lf 93696104730989123407757334) (lf 1080969471201902616) (lf 8707854113463434182744) (lf 93696104730989123407757334)) (node (lf 5973401625) (lf 7896161339924160348238) (lf 5973401625) (lf 5973401625)) (node (lf 16980599003) (lf 945864786217418822) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237020685) (lf 105564659540032) (lf 7785087012) (lf 51129237020685)) (node (lf 516155) (lf 8265069172313467502620) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 74774576095240) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 6936606350433440595976) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 8560199052099731406856) (lf 11208417415)) (node (lf 1315073083908046852) (lf 819734300642705424) (lf 990889782341763122) (lf 1315073083908046852)) (node (lf 15906611403) (lf 954863188104085558) (lf 15906611403) (lf 15906611403)) (node (lf 7315742763) (lf 122608700391460) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301739535) (lf 3260771) (lf 7969885229540465754124) (lf 5301739535)) (node (lf 129753983303820) (lf 85764994203672) (lf 8560235113882099269700) (lf 129753983303820)) (node (lf 64327135158293) (lf 7084387493895012302902) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679219) (lf 122607492825138) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691192343) (lf 113262784528408) (lf 8560181044298291658772) (lf 3691192343)) (node (lf 1531963) (lf 1135026961187029016) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 8855446078252865290324) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 990902981514461258) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914654638221) (lf 105564055535662) (lf 107759924707364) (lf 103914654638221)) (node (lf 565315) (lf 819749701456150568) (lf 565315) (lf 565315)) (node (lf 942181) (lf 846753702135431180) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 7453151213295266594824) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 7748380183268449107976) (lf 1106053)) (node (lf 778255) (lf 1080963977066709046) (lf 1062968266563715108) (lf 778255)) (node (lf 56630687948871) (lf 8264961092519480180776) (lf 56630687948871) (lf 56630687948871)) (node (lf 8929278100447367282850) (lf 105012756643852) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 3293511) (lf 7748299120674179547148) (lf 1138699)) (node (lf 22542605918217) (lf 9297915697060171284496) (lf 1044943972181000248) (lf 22542605918217)) (node (lf 16040714443) (lf 1008922876307046484) (lf 16040714443) (lf 16040714443)) (node (lf 1639378441600868452) (lf 12818743332) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9731940489) (lf 3449251) (lf 8707908114877520871436) (lf 9731940489)) (node (lf 1369129474180055056) (lf 105564659515416) (lf 8560262136579375169606) (lf 1369129474180055056)) (node (lf 119311307415701) (lf 7822284280641524072506) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 1004410481660166204) (lf 7986798679) (lf 7986798679))) (node (node (lf 84628054144109948558278664) (lf 1008895937198424092) (lf 1062930883705405460) (lf 84628054144109948558278664)) (node (lf 9224227823600260169882) (lf 927836091707932700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839366271999406669852) (lf 122604673597448) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007735) (lf 115461539659858) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 945830694041878536) (lf 1409359877)) (node (lf 8191210140627507527822) (lf 1135012667535679552) (lf 8117450189224807006246) (lf 8191210140627507527822)) (node (lf 7046995977) (lf 8265069178910537269288) (lf 7046995977) (lf 7046995977)) (node (lf 1892455) (lf 891817739512496148) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3162451) (lf 76973598867468) (lf 1155085)) (node (lf 57728185999369) (lf 981863889644142608) (lf 1062970465587003448) (lf 57728185999369)) (node (lf 50033618231379) (lf 1008906378532012078) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980484269) (lf 990896932522786854) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013723795) (lf 107212047581200) (lf 765693304271880212) (lf 12013723795)) (node (lf 12617924756) (lf 864791188308672536) (lf 972888577971781706) (lf 12617924756)) (node (lf 119311441748119) (lf 8855392024062220468288) (lf 119311441748119) (lf 119311441748119)) (node (lf 17181884632) (lf 990899682979577924) (lf 17181884632) (lf 17181884632))) (node (node (lf 12550627475) (lf 981891932425502760) (lf 882803388063301668) (lf 12550627475)) (node (lf 12953559197) (lf 8855256896282189807644) (lf 12953559197) (lf 12953559197)) (node (lf 16980353237) (lf 945860934235734024) (lf 16980353237) (lf 16980353237)) (node (lf 1958111) (lf 120954064461916) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1105927) (lf 3457327) (lf 8117450172732132589576) (lf 1105927)) (node (lf 12953329809) (lf 1008926174237950042) (lf 945853783786061874) (lf 12953329809)) (node (lf 15772377291) (lf 100067101294638) (lf 15772377291) (lf 15772377291)) (node (lf 7584161833) (lf 105014500835364) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731940485) (lf 3342685) (lf 1062926485121597452) (lf 9731940485)) (node (lf 129205167022219) (lf 7896161305839299887120) (lf 7969885260326791331908) (lf 129205167022219)) (node (lf 8929206032956583854226) (lf 1135020364117164078) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8657969261) (lf 1044940128319766570) (lf 8657969261) (lf 8657969261))) (node (node (lf 10182981046451145187332) (lf 1008913528579162128) (lf 846758101591228436) (lf 10182981046451145187332)) (node (lf 1107989974220161190) (lf 1135020364117164056) (lf 1044956067614490716) (lf 1107989974220161190)) (node (lf 6510288921) (lf 8855419053356566134862) (lf 6510288921) (lf 6510288921)) (node (lf 16846250203) (lf 990900776048754758) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127537679366701088780) (lf 119859855065178) (lf 972880879511109668) (lf 85837127537679366701088780)) (node (lf 1564859) (lf 8855392004271011168284) (lf 1564859) (lf 1564859)) (node (lf 12986944728738600517664) (lf 105012755988492) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105537) (lf 7969624018563054534664) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1122313) (lf 3244349) (lf 945830696323792904) (lf 1122313)) (node (lf 1315106069256880132) (lf 1080943082922508304) (lf 891816085010481208) (lf 1315106069256880132)) (node (lf 1941701) (lf 864793394579767354) (lf 1941701) (lf 1941701)) (node (lf 16846266603) (lf 111063492804644) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956875) (lf 3178861) (lf 891789699818504204) (lf 9731956875)) (node (lf 3154468903) (lf 981870486713761816) (lf 8560262135479863541828) (lf 3154468903)) (node (lf 64327403610181) (lf 7822284278442500816950) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 122608700391480) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642899) (lf 117660831105048) (lf 8117477200926966628372) (lf 14429642899)) (node (lf 94905178124558541550665770) (lf 774711505353768988) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8191345281055680184474) (lf 8855419057754612645974) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 1044946171204460618) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730829) (lf 113262784528430) (lf 990900775847247908) (lf 121508719730829)) (node (lf 1614019) (lf 1080958479844114472) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 1004410478438940684) (lf 942187) (lf 942187)) (node (lf 3260681) (lf 8559955857719852957704) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 747672312719130632) (lf 1597573)) (node (lf 1319055) (lf 954870335869190202) (lf 120954064437284) (lf 1319055)) (node (lf 963883583311200390) (lf 7600896320263237877800) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047258181) (lf 81370236092436) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033271307) (lf 3457353) (lf 666609718449569804) (lf 5033271307)) (node (lf 7046766631) (lf 864785696119324688) (lf 972888576092618808) (lf 7046766631)) (node (lf 1843407) (lf 1080981569856733270) (lf 1843407) (lf 1843407)) (node (lf 16980484331) (lf 860285396503117862) (lf 16980484331) (lf 16980484331))) (node (node (lf 1204243) (lf 3391869) (lf 882786895388770324) (lf 1204243)) (node (lf 11289920813158002606098) (lf 123156845821976) (lf 8707854103567829532742) (lf 11289920813158002606098)) (node (lf 972894631594852500) (lf 9298023806540972556346) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023655) (lf 1062954528037240892) (lf 2023655) (lf 2023655))) (node (node (lf 84628054252200188107194376) (lf 94569274605603) (lf 882796790993436708) (lf 84628054252200188107194376)) (node (lf 68723570860061) (lf 1008900885000749084) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890977949) (lf 1004400582565707784) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 1004423677678944344) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 1062924286098341896) (lf 2483134469)) (node (lf 4362346525) (lf 1008919579315667022) (lf 909818391979180070) (lf 4362346525)) (node (lf 1477237858288320520) (lf 8265096200508301541416) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 6912794663) (lf 1004413777510744084) (lf 6912794663) (lf 6912794663))) (node (node (lf 1206973497100812292) (lf 3424597) (lf 8560036924712169029644) (lf 1206973497100812292)) (node (lf 127554691580040) (lf 7084369458605781860368) (lf 129750157590584) (lf 127554691580040)) (node (lf 102158438002440724053245970) (lf 954865381221548078) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584210991) (lf 1062972118746890278) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161436819) (lf 94568939913232) (lf 801722105317441556) (lf 14161436819)) (node (lf 1499191) (lf 1135007169977434136) (lf 1062960570519355466) (lf 1499191)) (node (lf 9076798002144061571222) (lf 8855401031261475225664) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 1062957277017636932) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 1135014319756378152) (lf 107756703383588) (lf 14698373275)) (node (lf 139101174472861) (lf 8855274910680699322396) (lf 139101174472861) (lf 139101174472861)) (node (lf 1826911) (lf 990896930509520904) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 127556167565416) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617434119) (lf 3277107) (lf 7453376393276635529224) (lf 2617434119)) (node (lf 1335331) (lf 1080987066810892384) (lf 7748515314347014651954) (lf 1335331)) (node (lf 8634058124478159274122) (lf 116559775957038) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257833) (lf 122606955348004) (lf 15638257833) (lf 15638257833))) (node (node (lf 95118293049477) (lf 3440993) (lf 7305793435686459179020) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 8855401004873196158992) (lf 891820486144081988) (lf 8633913990596238000266)) (node (lf 48933972369477) (lf 981902372551442478) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175177961) (lf 122607492333618) (lf 16175177961) (lf 16175177961))) (node (node (lf 10537312389) (lf 107213658325016) (lf 7969876226739257507860) (lf 10537312389)) (node (lf 35737953558569) (lf 1080980466318344216) (lf 35737953558569) (lf 35737953558569)) (node (lf 123159866687700) (lf 9298239990318203011150) (lf 123159866687700) (lf 123159866687700)) (node (lf 2072701) (lf 1062958370959122502) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736230924) (lf 131952939393136) (lf 103361878130724) (lf 85837127663781805736230924)) (node (lf 4362543137) (lf 9298122869240100470812) (lf 4362543137) (lf 4362543137)) (node (lf 15101305049) (lf 747674510333100044) (lf 15101305049) (lf 15101305049)) (node (lf 3187075) (lf 630578722407284744) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1677860873) (lf 3440961) (lf 972852294088065032) (lf 1677860873)) (node (lf 88859811120682653817520134) (lf 7084252365015470014480) (lf 891820483057057848) (lf 88859811120682653817520134)) (node (lf 1941645) (lf 1135009372222488634) (lf 1941645) (lf 1941645)) (node (lf 16040943787) (lf 122609640030244) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 3342701) (lf 909804098328018956) (lf 13892706439)) (node (lf 7449468967) (lf 94569274605592) (lf 8707854102468317904964) (lf 7449468967)) (node (lf 51132995510293) (lf 9298023804341949300790) (lf 51132995510293) (lf 51132995510293)) (node (lf 1126035163082014898) (lf 122609103093816) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 963870385950048390) (lf 131954482479128) (lf 8117513229723985657876) (lf 963870385950048390)) (node (lf 103916399648939) (lf 7084306414808068325404) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810525) (lf 9298239994716249522262) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 111058459639871) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117414157133615939724) (lf 119859854393390) (lf 945866977925742628) (lf 8117414157133615939724)) (node (lf 1613893) (lf 864783491727212584) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 909804096918732812) (lf 1990885) (lf 1990885)) (node (lf 3260685) (lf 765686706262540296) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 286725) (lf 3391763) (lf 972852292208590856) (lf 286725)) (node (lf 270351) (lf 131948912074798) (lf 111058459639844) (lf 270351)) (node (lf 1026937276495052932) (lf 1080956277062221864) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 990868890211549196) (lf 1892547) (lf 1892547))) (node (node (lf 92918464454789) (lf 3195205) (lf 1044909888126124040) (lf 92918464454789)) (node (lf 1035927981128999074) (lf 774711504548462608) (lf 1044942872669356088) (lf 1035927981128999074)) (node (lf 1695823) (lf 1008911881190768704) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 120952655151140) (lf 1941613) (lf 1941613))) (node (node (lf 1140957193) (lf 3506545) (lf 8117540246923703418892) (lf 1140957193)) (node (lf 4362461201) (lf 954855485616750616) (lf 7969903275824812474438) (lf 4362461201)) (node (lf 121510599237843) (lf 8855401025763917086774) (lf 121510599237843) (lf 121510599237843)) (node (lf 1675407238955417684) (lf 120959097602104) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 31337759285257) (lf 107212853067804) (lf 8707836061681529323540) (lf 31337759285257)) (node (lf 102816351084699) (lf 8264898035527627112476) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398294557) (lf 105014501302310) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606910140) (lf 990907379560972370) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1204363) (lf 3408159) (lf 7305712368694143107080) (lf 1204363)) (node (lf 1564827) (lf 963877535526600768) (lf 882796790993584166) (lf 1564827)) (node (lf 7047012421) (lf 7600923341861002149928) (lf 7047012421) (lf 7047012421)) (node (lf 7852564549) (lf 1004396185324437524) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3293515) (lf 891789696731217932) (lf 11476770955)) (node (lf 7046766629) (lf 1135001673762045968) (lf 990907372917112888) (lf 7046766629)) (node (lf 16174932113) (lf 1080987067414872160) (lf 16174932113) (lf 16174932113)) (node (lf 132507057823917) (lf 1004411579695415334) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5570256915) (lf 3383707) (lf 1044916484390027284) (lf 5570256915)) (node (lf 12550824083) (lf 113254932529176) (lf 7969939306820854759498) (lf 12550824083)) (node (lf 65426781003847) (lf 9298239979323086733370) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 909834883244310596) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 107213658374184) (lf 1044926379994693668) (lf 6107144219)) (node (lf 12685107373) (lf 864776894657445916) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 882780300131205128) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 122610042962008) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 8117414143935113560072) (lf 9463472261)) (node (lf 4362346513) (lf 1008922877850550356) (lf 882798990016839722) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 9298122875837170237480) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911047) (lf 1004423673115541524) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743115) (lf 3359067) (lf 846753699786588172) (lf 95117487743115)) (node (lf 58827831894059) (lf 7822284257551779889168) (lf 882808888842813500) (lf 58827831894059)) (node (lf 133605361361107) (lf 963875879145439278) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194319) (lf 860290894329774122) (lf 16175194319) (lf 16175194319))) (node (node (lf 46731190509587) (lf 878304191582781456) (lf 972858889278521364) (lf 46731190509587)) (node (lf 65424767508519) (lf 963875879145439256) (lf 1044950570056351826) (lf 65424767508519)) (node (lf 5973401685) (lf 8855446067257749012544) (lf 5973401685) (lf 5973401685)) (node (lf 8255135803) (lf 122608700784708) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237069837) (lf 107214598930486) (lf 120952453529636) (lf 51129237069837)) (node (lf 9298023808194401632412) (lf 8265006121918684200988) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1843423) (lf 1062924286098661384) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 5460866824533992112136) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355786375) (lf 3178809) (lf 8707754990291166740488) (lf 13355786375)) (node (lf 1368227) (lf 756683904919994384) (lf 909824989048946738) (lf 1368227)) (node (lf 14832722117) (lf 138550008840238) (lf 14832722117) (lf 14832722117)) (node (lf 1080992019110461608) (lf 105015977410596) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1171471) (lf 3162467) (lf 8560172032700990390284) (lf 1171471)) (node (lf 130304812884109) (lf 9298239956233342550032) (lf 909834884653596740) (lf 130304812884109)) (node (lf 51132995624981) (lf 1080987063388209198) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986913395) (lf 990896933328093234) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 107214597963800) (lf 7453376399873705295892) (lf 1237015)) (node (lf 1405154423445192728) (lf 1135024762163740696) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 104576584825608357357961242) (lf 8265123246295321624660) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558125) (lf 945866978798223434) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88521223348365) (lf 102265520603182) (lf 990899676335603748) (lf 88521223348365)) (node (lf 1153027620231151776) (lf 9298167905236374257692) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9445746397716005191840) (lf 76972189745164) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260675) (lf 6936642379230459625480) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 74774575611912) (lf 155659)) (node (lf 778267) (lf 878307492667850806) (lf 115456506216484) (lf 778267)) (node (lf 5302181895) (lf 7600878305864728363048) (lf 5302181895) (lf 5302181895)) (node (lf 1925283) (lf 1062954524816015372) (lf 1925283) (lf 1925283))) (node (node (lf 92368171745412) (lf 3342661) (lf 7231790286609372577804) (lf 92368171745412)) (node (lf 1384489) (lf 7822176171160722800656) (lf 945864778902454328) (lf 1384489)) (node (lf 12322920488879339945998) (lf 1080977171810222158) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1639371844329750628) (lf 129755190755364) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9731956877) (lf 3309941) (lf 8560280119092047478796) (lf 9731956877)) (node (lf 7583834153) (lf 1134999473395925016) (lf 8707809067571555745862) (lf 7583834153)) (node (lf 117112149942421) (lf 9298167919530025418806) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 12818743352) (lf 2023543) (lf 2023543))) (node (node (lf 48932092911641) (lf 963877533110681628) (lf 990873289667346452) (lf 48932092911641)) (node (lf 9224227824150620029098) (lf 819749700650844188) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057693) (lf 1004384089891045384) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060608667254972) (lf 1062964968028782655) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 882780298319167496) (lf 7158066364012550996100)) (node (lf 1826967) (lf 1080969474624847936) (lf 1044926379994841126) (lf 1826967)) (node (lf 7047012361) (lf 8855301938875533361192) (lf 7047012361) (lf 7047012361)) (node (lf 15638241477) (lf 882810540257738772) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624369291) (lf 3457359) (lf 990868890009763852) (lf 13624369291)) (node (lf 3825541129) (lf 927820693310390288) (lf 1044953867785797688) (lf 3825541129)) (node (lf 16175079569) (lf 864791188308672558) (lf 16175079569) (lf 16175079569)) (node (lf 16980484325) (lf 1004418176765280294) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 10939293742) (lf 8117315071340380995604) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 131948911902744) (lf 8117540281008563880010) (lf 8929061901273685835922)) (node (lf 103367511432038939215052822) (lf 9298086860234290741312) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248887001) (lf 1004418178778546244) (lf 17248887001) (lf 17248887001))) (node (node (lf 10537361547) (lf 927848736896958504) (lf 882798990016725028) (lf 10537361547)) (node (lf 139100906021037) (lf 1134992876326207516) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980386013) (lf 909832137216704520) (lf 16980386013) (lf 16980386013)) (node (lf 2023663) (lf 1062970465587028060) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221601413) (lf 3309867) (lf 7453367386077380771848) (lf 13221601413)) (node (lf 10805813393) (lf 1008923977362178134) (lf 7969840210036866383914) (lf 10805813393)) (node (lf 14698537163) (lf 8855446054063609479208) (lf 14698537163) (lf 14698537163)) (node (lf 15503777959) (lf 1062972117538930708) (lf 15503777959) (lf 15503777959))) (node (node (lf 11610988683) (lf 3244381) (lf 945832893065134092) (lf 11610988683)) (node (lf 102815948431499) (lf 8855301925681393827856) (lf 891816088097570876) (lf 102815948431499)) (node (lf 8929206034056162730178) (lf 963883575726948398) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1974385) (lf 909832139498405930) (lf 1974385) (lf 1974385))) (node (node (lf 10182981046451145187346) (lf 954870333050617872) (lf 81371645542420) (lf 10182981046451145187346)) (node (lf 100617327796375) (lf 1135012667535654936) (lf 990910673062690904) (lf 100617327796375)) (node (lf 6510288981) (lf 8265096221399022469198) (lf 6510288981) (lf 6510288981)) (node (lf 16980598971) (lf 1004418178912763974) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569877) (lf 107215270019136) (lf 882808885621522468) (lf 51131384569877)) (node (lf 516151) (lf 9298086840443081441308) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 122604674252808) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 7231754255613330292744) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 909801899304763400) (lf 13355901063)) (node (lf 1315106069458231330) (lf 864770297587499024) (lf 1044932977870307378) (lf 1315106069458231330)) (node (lf 14832722061) (lf 963870387358842934) (lf 14832722061) (lf 14832722061)) (node (lf 7449960491) (lf 108864469516324) (lf 7449960491) (lf 7449960491))) (node (node (lf 5301723147) (lf 3309923) (lf 8117459182130410602508) (lf 5301723147)) (node (lf 1062952877763674252) (lf 864776894657298456) (lf 8707809066472044118084) (lf 1062952877763674252)) (node (lf 51133264076869) (lf 7896044233139708969014) (lf 51133264076869) (lf 51133264076869)) (node (lf 8255332435) (lf 105015977410616) (lf 8255332435) (lf 8255332435))) (node (node (lf 5838675991) (lf 116559171977240) (lf 8707754996888236507156) (lf 5838675991)) (node (lf 33539064487979) (lf 1080987063388209176) (lf 33539064487979) (lf 33539064487979)) (node (lf 120410684874907) (lf 9298167936022699835476) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 990902975072010314) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386137229) (lf 105557613084718) (lf 909835981346619428) (lf 103914386137229)) (node (lf 581699) (lf 837764099965665320) (lf 581699) (lf 581699)) (node (lf 827459) (lf 882782497342480396) (lf 827459) (lf 827459)) (node (lf 3326211) (lf 7748299118475156291592) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 7969741112153366380552) (lf 1138821)) (node (lf 86441664369572614215221262) (lf 1080963973643788342) (lf 118755041148964) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 8855256902879259574312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 76973599350796) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3342663) (lf 7969660049559096819724) (lf 1006739467)) (node (lf 57727112241189) (lf 94567664042000) (lf 1062958370958917688) (lf 57727112241189)) (node (lf 16040714439) (lf 1080980470345105492) (lf 16040714439) (lf 16040714439)) (node (lf 139104396091627) (lf 7785406500) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10805715085) (lf 3187075) (lf 1062926485658894348) (lf 10805715085)) (node (lf 1466419) (lf 113261241024536) (lf 8707836089169320017990) (lf 1466419)) (node (lf 121510330671253) (lf 7896071256936496496698) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 1004418178241675324) (lf 7986798647) (lf 7986798647))) (node (node (lf 84628054252200188107210772) (lf 1008913529384468508) (lf 765703198936973348) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 954857689472204828) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861148) (lf 860278797419986952) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974959) (lf 115456506323026) (lf 974959) (lf 974959)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 972852292208754696) (lf 2483101701)) (node (lf 1318945) (lf 1135014321366990912) (lf 8560172046994641551398) (lf 1318945)) (node (lf 7047159817) (lf 8855364989270316662824) (lf 7047159817) (lf 7047159817)) (node (lf 7047274567) (lf 1004411578487455764) (lf 7047274567) (lf 7047274567))) (node (node (lf 15944059559947) (lf 3227987) (lf 747674507715854348) (lf 15944059559947)) (node (lf 128104447402121) (lf 1008885487811018768) (lf 120954064437304) (lf 128104447402121)) (node (lf 63228026216531) (lf 1080963973643681838) (lf 63228026216531) (lf 63228026216531)) (node (lf 9298240007368016167084) (lf 1004423674323501094) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161207443) (lf 878287698908119056) (lf 7231889370199221420052) (lf 14161207443)) (node (lf 1458324) (lf 954863182198259736) (lf 8560280153176907939914) (lf 1458324)) (node (lf 119311441649815) (lf 9298113881832055013440) (lf 119311441649815) (lf 119311441649815)) (node (lf 16510681304) (lf 990899676537126980) (lf 16510681304) (lf 16510681304))) (node (node (lf 14698111123) (lf 1008913530189774888) (lf 972875381952888868) (lf 14698111123)) (node (lf 16980123837) (lf 7084387479601361141788) (lf 16980123837) (lf 16980123837)) (node (lf 14832803997) (lf 1004418174752014344) (lf 14832803997) (lf 14832803997)) (node (lf 1958079) (lf 122610311397468) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 8560172030501967134728) (lf 2617319431)) (node (lf 15100813457) (lf 1008926176385433690) (lf 972875381952938034) (lf 15100813457)) (node (lf 14698504331) (lf 102266124582958) (lf 14698504331) (lf 14698504331)) (node (lf 13282160193960349040680) (lf 91265840758820) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 95118293082253) (lf 3318163) (lf 76973599031308) (lf 95118293082253)) (node (lf 837764100167843978) (lf 8265096187314162008080) (lf 8117459212916736180292) (lf 837764100167843978)) (node (lf 8929206034056095482002) (lf 1008922871206674478) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323242088) (lf 1062954526829281322) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537312403) (lf 1080971122617221136) (lf 7305793440084505690132) (lf 10537312403)) (node (lf 1107989974220161174) (lf 963886874261880856) (lf 1062970466124005468) (lf 1107989974220161174)) (node (lf 14564384981) (lf 9298140911126400680014) (lf 14564384981) (lf 14564384981)) (node (lf 16846250171) (lf 1004423676470984774) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280084) (lf 123156846370912) (lf 990895278289027108) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 9298113862040845713436) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095537184) (lf 76972189581324) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248952513) (lf 8117197971152999383048) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1677795335) (lf 3350935) (lf 8117540244724680163336) (lf 1677795335)) (node (lf 1368103) (lf 6198808649475800924176) (lf 972880879511109688) (lf 1368103)) (node (lf 1613965) (lf 963872586382098490) (lf 1613965) (lf 1613965)) (node (lf 15906726091) (lf 111057050353700) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956871) (lf 3244397) (lf 7748542315054057996300) (lf 9731956871)) (node (lf 3154468879) (lf 1008892084880637976) (lf 8707836088069808390212) (lf 3154468879)) (node (lf 48933972254741) (lf 7896071254737473241142) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315731) (lf 122608834625592) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159239) (lf 123156241842200) (lf 8707773011286746021908) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 756690502392545308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 9298140915524447191126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 1062960575552520266) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6936696433977169445004) (lf 116561319460910) (lf 1044943972181000228) (lf 6936696433977169445004)) (node (lf 1630403) (lf 1135001675372658728) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 891817738975625228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 8707529810309797806088) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 765686707202113544) (lf 1138823)) (node (lf 1564833) (lf 963877535123947578) (lf 1062977062656868388) (lf 1564833)) (node (lf 1035941177349128326) (lf 7896044225443127574568) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047258149) (lf 122605478903828) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033385995) (lf 3162443) (lf 747674506507878412) (lf 5033385995)) (node (lf 31338833174537) (lf 954857688666898448) (lf 990902974870536248) (lf 31338833174537)) (node (lf 1974479) (lf 1135024765385277526) (lf 1974479) (lf 1974479)) (node (lf 139104127639725) (lf 105014500982822) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1543675923) (lf 3416479) (lf 909808493555646484) (lf 1543675923)) (node (lf 11289920815357025861650) (lf 131952938975256) (lf 990900777458040902) (lf 11289920815357025861650)) (node (lf 990909030104334484) (lf 8855392020763685584954) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023639) (lf 891820491177246788) (lf 2023639) (lf 2023639))) (node (node (lf 1269787) (lf 94569275613224) (lf 909818389160312868) (lf 1269787)) (node (lf 68723839311901) (lf 1080958479038808092) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832853205) (lf 105012487716872) (lf 14832853205) (lf 14832853205)) (node (lf 2105591) (lf 1062968266563772504) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 74774575775752) (lf 4630618117)) (node (lf 6509830173) (lf 1080977173353726030) (lf 8707809049979369701414) (lf 6509830173)) (node (lf 1477237858288304136) (lf 8855392010868080934952) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 16040927463) (lf 945860935041040404) (lf 16040927463) (lf 16040927463))) (node (node (lf 1206980094371930122) (lf 3359063) (lf 765688906225369100) (lf 1206980094371930122)) (node (lf 127554691580040) (lf 7822239221555506102288) (lf 7305793462074738245692) (lf 127554691580040)) (node (lf 102158438020455122562727954) (lf 1008908577555300398) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7449927727) (lf 105014501474342) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 107213927612432) (lf 882786895388934164) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 864793387331960856) (lf 8117540285406610391122) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 9298122889031309770816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615731) (lf 1062957271447494724) (lf 8389615731) (lf 8389615731))) (node (node (lf 8043618171440365453450) (lf 11543101475) (lf 108856349229092) (lf 8043618171440365453450)) (node (lf 12684992669) (lf 7600923335263932383260) (lf 12684992669) (lf 12684992669)) (node (lf 794719) (lf 990866691188293640) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 127551134302303) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4765048839) (lf 3309875) (lf 7748524298456525225992) (lf 4765048839)) (node (lf 303139) (lf 1080987068958376032) (lf 7969876243231931924530) (lf 303139)) (node (lf 1663173) (lf 117659287601198) (lf 1663173) (lf 1663173)) (node (lf 16175145189) (lf 105015306240036) (lf 16175145189) (lf 16175145189))) (node (node (lf 10537246853) (lf 3473761) (lf 7453367388276404027404) (lf 10537246853)) (node (lf 1053944578863022218) (lf 8265123208911926280208) (lf 7748542345840383574084) (lf 1053944578863022218)) (node (lf 64327403610195) (lf 1008923970718318638) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248952557) (lf 882810542271004722) (lf 17248952557) (lf 17248952557))) (node (node (lf 117108525670533) (lf 11544059928) (lf 8117450179329202356244) (lf 117108525670533)) (node (lf 35737953558553) (lf 1135023662652096536) (lf 35737953558553) (lf 35737953558553)) (node (lf 1794139) (lf 8043744303011894837332) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 1062972120894373958) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86322065875085) (lf 131952938975299) (lf 891820483057057828) (lf 86322065875085)) (node (lf 8657575993) (lf 8265123215508996046876) (lf 8657575993) (lf 8657575993)) (node (lf 15101304993) (lf 860280996711710732) (lf 15101304993) (lf 15101304993)) (node (lf 3195139) (lf 666607514057605128) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2751602697) (lf 3506497) (lf 8560280116893024223240) (lf 2751602697)) (node (lf 100616656707719) (lf 8043483056850111528976) (lf 909834881834975288) (lf 100616656707719)) (node (lf 14832672909) (lf 927847087897952320) (lf 14832672909) (lf 14832672909)) (node (lf 16846250187) (lf 118760074313764) (lf 16846250187) (lf 16846250187))) (node (node (lf 927820697673220230) (lf 3285391) (lf 7969939272735994298380) (lf 927820697673220230)) (node (lf 91277957943849737030778894) (lf 92362064068632) (lf 990899677946413124) (lf 91277957943849737030778894)) (node (lf 64327672045589) (lf 8265069186607118663734) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329415253) (lf 115461539381304) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 31337759301653) (lf 878294296783290396) (lf 8560235087493820203028) (lf 31337759301653)) (node (lf 103916399648923) (lf 7600815248872875294748) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555817045) (lf 8855446081551400173658) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224653533) (lf 111063493148746) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414155484147122316) (lf 123156241842222) (lf 972888576092618788) (lf 8117414155484147122316)) (node (lf 5704818693) (lf 927833887449923624) (lf 5704818693) (lf 5704818693)) (node (lf 1876163) (lf 945860934504169484) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 74770549080072) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p36843 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f5494e86170e7618c4958866b26da20dc3f288f7272e1b4c34653978e7618c4958939725651cee1d093c5206d1cde39d879f0e6d4fae01b91c4a7d31f2c3c253d5a7aa4f9e22f9282a7c74f7c41b53d5874210d481b53c9917e249c40847e98a0213ec2749147255a4a9409987e8a78b10d494153c18ed61a4a3f4c5ff0bfa136427493c887431fa41d092b0a7770a9c9b643a1874218c49ea47e9a38a1a1c1d086530c664eec3f453938bee21d647a891711cd1fa61d0929d0152434405892490cda097c30b93c108ff4f1441b43a1a5660e8430085ff238a21d4941804b005e1fa4153847e8fd31bac37692a5027a495a23fd1c508fe451c02092b304be185c13988390fd2243443a92830c624ac49c993998ed613fc385447f874218042ff92b3238a21d4941804b005e047412f86170bf604c492b86ed27ae09bc41987dd10b20c7c1b6847f05be492223fd3e3238a4acc1d086010bfe21d4941804b005e04c492b86ed0c2e18c495893d704de04cc952939909ca4ab4161847f05d94f8e8e292b3074221d49418631256218042ff804b005e04c492b811d04be1bb430b93d704de20cc3ee8859063e0db418e833d11ce04cc95283f30bf617e416e92490cda17dc31c828d245509be12f826ea7af0a9c8e253bf84be4efa9ccc8390fd2243438593978ed64e4e23992aca71319ac3474875a38a01141f6825f2566185c9c48049228e21d49d85389a38a011412f83a12566185c30085ff005e212443ac88d0fda20ec9eb484987da4ec4200914709d204cc952483f8cda1a3a1d0c875107e4ac41d092770c0217ec7818f05238a00f4868884924920b849f182dc909321d48e2806524560a5c41f92b104c2019c948863700aa0bd49c49398907f18c48e2804525050e86032922b053a185c959805500ca48ac03392910c6e008443a83a1249219b43b6883f0fba4e4a41fc66d0006098430085fd107e212442c827d059a4e5c19e836d065e495a1d0c87500ca48ac1308617238a0a5c02292830c624ac41d0826ea7bb03940ef81e7046921d6032922b10ea4f729f2c42725054f8e0318061002a044c1c18234a7c322249efc91311ed044e0f6811301c94f761308617238a0a5c1394875a38a0154033929110661f7441f80652456098431b829704f621d49edc2f5249121d630085fb05b60e8435992b0874317ec3008067252218dc032922b10661f7413082df106e1f9443a88e707de194c30b86870c660e842fb866b08be4a721d0c36d0042005495986eb0dda4a9492b837d24ee0cec3b683a10a1e4f660e08164a7af0a9c13953d584e24a0a9e9c47b21a14f463f4890d0e154f368e2803d2566097c30b827507da185c2ff85fd106620ec3ee87ed113e223420093b109b213ec2749147255a4a9409984d50abe15ac94e809d0cd6112a9e5c72b02f60d5a138d3cd253a4f2c44687ed107622243f287fb015243449e98617012a09c405e53cda7a6185c9e6888d0fda20ec9e853d3807e00e49ea53cda5660fb430b840109b217f40148027276213ec2749147255a4a9426a93d3252210a49e693d5a06e4ed486853d3805217f401384d50376134c2fc801f002e3c0c782841f0a7203ec11a81eb02c94f468e293cf84be09d29e6c55f07da02542138429255e40dc9dc862d02024ac433580bd2746112a9e5c3ed0c2e17f401480270152434401f840109b24acc27d84e9255a4f26952856b09a94f1e44f891711094f163f288f727794f0e083903684e302a4868803f0162492413193c304e247129e1c101003e005c147807f011a40da9e0d1c5277f00f413a53bb8c624ac433583f1238a4acc30b85fd012a00a401393bb228e4efc23992ad0ed6211c47a87dd113e112c2af856109aa4a929dfc631256219ac1f892b30c2e145c28792ad254a1dac2b08847271a112a9ddd3bb08ee43429dec6d30d1d4eee02092b3012a097c9d6883708e61f9495687fb039a03029dcc01f002e022a9dbc89f122e20ca9dac01f002e4ece08a808aa763189c021850108014ebe276812502a54eb63148274a7571cac0bd853ca75308fc10b85d7104a249c46c53a782a64e9641c880b91fe202a9d1c89f122e1fe29d0c1cd0185024e05380e48123024c00a80908d2b1cb439787b88d231a542f58690908f19ac349478f825e04b411a478d8f1a1e743c747f18fe2211a44ac8d711294e2e9c58848a73f24249cec917113d22463ee88908003001c000863904f54e5e0038005272d4e6e48b8848a733001c001866d059523ce3b6869291731fa445c47e18fc223ca9cbc36f0dda0c7a42ec7e910b9224e3f08892a72b228c48988b6a72723d43495391914e213a9c7c693271b227c9c5c91711e94e269c3827a9083246442048a78fda229a9c3c8411232212a9c2c51527014e0e48b883ea7030fd4203484d92262132401c90510054dfe12780d103f14df60ba8179005d4dee0bb8173005d0f9e1e983e6a6f30214043802ea6ef086c11181fca6eb099c012860705194dce10e822503f94dc627d84e325554dbe2138435086241829b6c25f04e14dae9b193699462252c9b3c30b13e14d8e9b18a09060e255a9b2c30906262aaa9b1c3090626250a9b0c06900da08d29afc4dd09de45f29aed35d26be00cc01b908aa6bf4d747ef803d1f8d4d7601a803b00823f229adc24b07c1) (ReplayFast.packedGroup 6 0x235c3ff48bb91ae22ea47fc905120522be48288ae913b241444e4855920a215245ec9151179230648a88c09137245444d412b923e04aa478c91f1239232648f88c890df247c43748e9924e23a23f7c9270fdd231e49388c6917f249c45f48ab924e22aa436c92710d9093647f824c91df23fc48648d191fe2342435c8ff10d5233e48988ce9147244c45148579226215a3fdc9130ff521a648c8868905f245c41747db922e1f6a45ac91711691e6e494879a91db24b43cd48eb92561e6a474c9250f3517de47685f691cf23ac2fb483191d217da417c8e70bed20b647885f6905723bc2fb424d9062093210bc82d042d20a64158216904b20bc10b48079052085a3f7c825042d04ae403812a80271fbc00947eb8fd6004a3f3c7e700251f8e3f180128fbf1f7c00947db8fb6004a1bdc3cd06f50dce1e6837286ef0f341bb4379879a0de22b3c5c10acd14b62e1852c8a57170c295452f8b8614ba246c5c5091912462e28490888f0fc4223444b87e2112a222c3f1088912fe1f984be8baf16fc2eb45d38b7e174a2eac5bf0ba94d7e27b935ea8b3092ca2c440787ea101a1f4c25907d150c61339430a87b09a4a1e542987aa50a2a1bc3fb286d51c612493f8a81b19c4a0648878df6221a9d8c3ed276151be31293be8fdb0f343f644c78b92131aa1dc62f2709126e2e6849a85af09a416b42db84d20b6a16cc26905b115ce2e4857288bb0fe422e435587ae0d521acc3d706b10d6e1eb835a899f0fec267439587aa0e521c7c3d5071d0e361ea838c8517099c145428784ce0a1a146c26705190b7613482dc89af0fec26b44d187f61342142c267050910861fb84208a83172c2a0453f8b9614fa29ec5cb0a790d4e1eb835286af0f5c1ab432f84d60cba16fc26905bd108e1fb8422883f0fdc20f441b87ee106a20ec3f7083913561fd84d48a77172c29d43e587a60f921f1c3d307c5179e2e385e68af717242bd45778b9215da2bac5c90ae915e62e48578a85f0feca17541784d2505a309c61328754ffe12893fea757172c9d553cb87ae4f2a40ec5bf0bae236c48f881d079a06949d481d901ce02d408d546d92121c22a35c19728d3237440ac9151029209e4138216a8cf2194461c8e31185218e48a8862a8cb1c24446890ea8c709441f35461901a243a326c64d0c8a1ccaa2fc6970d461852a2ec26b0e9e1d24197545b8c0e009414454598b7e1f1c2eb54578f8e15442c6814b1f9a4e5ca295455a8aa137c27c84f522b55156a2a84ed09d24572a2ad17b0a024ba22d4c74d0b521e22269c3fb09a5514e11e839928a306940eb544f89da4baa976c50109da4bb2a26c1bb01ea08d2a25c23f208f23940eb88239106208a7f3c1ab0e8e12d42b345db8b7e176a203c04b080d1b1636286c30c293f362df823f0b1a175a7e3cfcd1fce073c0e88fc69fcf3fcc0e58fd69f9b3f9c7e681cd208d51268b292f909c24bc2a23d18f25fe13ac9a254458f3e1e9c3c244d38df6134aa21c1af019607daa20c7cb0d561e1aa1fce531f3213ac7a344d3827a134aa1ec3f90d061852a1dc607004a0a2a1c8c3d5072150e6336809b0bee0b2c478885190ee2142a1bc13309a9022600e8025011150d60108088a86750cc27184db23c950ce90484ef23c550c6032828aa85f17242e584cea85b193432487b8863b099418e542b87f604cc26954298e9e0e423f2c7cb0fc9509e1fd84d28fef235c3fb5425935e25b41b18a22a84718543398786a8430124047541f86b205dc047541d87ee190c20f541b84ce1914143439387aa0e4aa0cc1b103f9505e34180b105b950561e9825107c50b36131809b05994c5698a92f5085e4b5298ac43508524c521f4c7d907d1504e3d3879d0e7150463de8774a81f00fca05540d84c60284166540b8c461002446c8d711195026092804109da4eb49d28150901b235c406473b87da07349d8873b111e203e43b880ea80f41cc84184e920a95016a0284ff09ce41d2a02d07309da420aa01c6030c0a1d6aa00c7d904b20f9a9ffc3bd27fb1f3c1f353fb8f820f829fcc5bf0f8617629fbc25507cd4fd63108037279d23ce31088f2a7e71894336826301364efc165939b10654fc642c8808a7df495c3e487b8a7db06440c4913ea7d702841654859922e21629eac305061e2ab29e6d3cd0c52189498253cda3d618848f64887827a135a1a5c3cf06950e861d0888690a7249c429539791b64a9648f881ca4af1d2c3a486148513099c14448f787a61f541f448e187a60fa244fc1a70ad1131e3a884c70aed21d643f884991c623823f9c04d0f1e00ba3f6c74703560dda3f4c3d50eae1f9636187b88403095408d41ff83fe086410047dd8bee21d4349473b8a02048c0a942738c3e09ca346c0ad0c12181c30182df036a00ba30bc835074324643f94275822a0232138c61707424abc31791c52506097c022827507424abc959883b0fda223439d92770d1a495c37688330fba227c42c862f250618b495893cd21a20fb48e2804504be185c30085ff0bfa17ec200884904e2136427487e9254a4a7426a866b0abe112c00780a1063e49241b682e105b91cee41d87ed111a20dc3f288f707424abc317928307da471402292b30c5a4ac430b876d08021a4c3f4866b25391a361d092af0c5e4a0c1f692b327620cc48a343a1874240dc8e282ad27d6)) (q (ReplayFast.packedGroup 6 0x1c22ad7cea11d3e3afc3d687a507ae0f4c75c87870eda33f41b08b4e9b2f376c118821f07a6365c08d8107055e2a32ad6c619277956ae04d80c0ab530f54334866b05be02c475455a786de0b3633682ccab4b1fec41b55a38016020aad0d58f26d9567e3179380ab3b029c16b559b906a1f8441b93df0c3e1b4c34785f10cad56660208151274a4db2acbc5312855565629895938c861082ac8d3cf2b1f1c24ac6c8ef1071562e1b78e9aab1301449c055878dda1c22ac2c62f080d560e1eb958180ca0a12abfc3cd0e8a23a2abec7d10cca1b8aa73c6f929cd55ee3a28776aaf30cac19b54e981e653a2abbc79f0f5e1b8aabac0d9049e07f2ab9c61726d955c60de87590aed55be3e48734aa431efca90556d8fa61cd2ab5c24500fa53caab4c0f501ee00ba2d6c5ad2ac31f4cab05567834a55963a28376aac71efc2c085d8aac3094c2f3555f8fa616ac2f3555d8476236446f87ef1006070c086434d8e3205c41a6555b873a31eaaacc58f03b1555e41e882caaab163c6205553aaa65542a54c39d2951554e15882a3243d5546aa882b3054a4722aa8d03b054e3ffaaa7d37b005e0c8c1ab47f3814e09a43f9554d8b12161c6b7554b847e069c2c19485a90a175aaa4c7d52a6d551e98992f3084e4d2aaa2d545194a160c5d055458b02163c5cd55438a922c22aa0c5550a922c6a9f2d2af27ca4a42a9fc17b0a8152f612294bc95f7160457d553d8e865272a9dc245033531be0b6816f18dd04de09d8137046954e6025808eaa6f09544705535802e007c04753fd876e4ff2a99c589089554c60d88392aa5f01f4a7a54bb8b6e52ec0d6802e869705c41a5551b814e19e416d54abaa3606f4a558392aa5b01f40cd552b8e861ddaa8bd51703ad54a6024808a915f22bc46f552781c60eb4a0c41ad835a05640fc55238b160914a91552582f614faa91c5512a43175ca058774aa3f135c28f549d8f7e527222bc45709821e9c2bb551d87f60fe42ba434b8e320d2a22bc4c10aea14f422b937caa37115c0dd8578a8ff51fc0e954c1a98222b2459c8251165546649181d8aa2f208443854a9834a1d14a5481d8aa2b01340725513879a21b43f7837702ce0c5c1ab43798c9e01c421041a9818206a404d8378aa2302f4a87c801111d1fae3f5884eaa1b01249ea802ea2a74b448a985012581542ea0585d6a9e308fc2a8814b29e23f32a84d2a503b1541e0d9859d03f954160de8390a9570b6c16b86832955540e46088dcaa03232446d54ff8fae4fdaa7ec1ad035e4de2a7dc16b02d20c7442ec85d0fcd531e0d294c6a9f306b40d7802ea9ef1a1c17954c7873a531aa7ac16d03354ff612a93fca9e7176ca78d469033953be3cf87a70f1553b640088fca9d71c8c3dc54e98d82123aa73c6f50f71539612894e38fae0f9aa70c87f1092176aa6fc03f01815376033808aa9b71a0416f54d9898215dc3d3853ca9af1f6c41993cea9ab2374a69c89b0879534611d94cd299f0e7435f54cd8b1e532e3df85d8a9930694a63c74506f1531633c82d8a987227446f54c1918214baa5fc24900fa1554a5ec5db28d2066aa5dc0df02be07e2a0fc7c3283e51c2a5cc8a9089551f61f0947d033552de9bd8358a96b03cc24846a78eb215ea069c6a70c29031e06980c7005d52ce2a494b1881652be38c94ad82e214ba35fc745034a0f342c787bf047e16fc46c88db10da4a94478837906ee075c0ec87770eea4e6404d866d0dda048c34788f52736216441782cb063a1c5c35f88e8a95706f42bc54a98eee248e4118922a94f06ac3a38378a94b0b7c17654a385860bb2a50c0650511527e16d8394a93b507c2ec549b8c8a0a22a4cc6bb091d525e0d385890e8615a2a4ac625292751bca48d3e30d25521e11f9486a9135224247548f889e52360de87590af1522e0a581d6a91311042425487a8e252169cb81d8a90721d42ec54818d76102c248547fa54a204aa3ec81710fd51ee205843ca8f3069c3a184b50acd51de37f9392a8eb1a1c17654739172222aa26c8b528d951263a18566a873175ca0fc777281723c446d43e987a60fa2a04c85110594fee47488d8a7d71fbc46c53dd84a223829eac06100c608d29e0c21711d94eb647785f6913f1d0c44f53a98f7e163c2eb53a182de24b2439c87311c94e663ba86210eed207611f881ca6b701349ee4fe784c650e2496c5bf275124ae1eb941e92535154a24492780764e82492c6212731247e31093c0923b1724a2649198b823f9a3f2c74b0fc9245e18893d4922b0f2c9fd491384be5022486c3ed28151cee021873a920b19c49f5489f8b82227a481c0412759238e31493ce84e7097c1394113808e044a13ac04704e9235e3e487889197187c9dd426d84be09b2165c263059511361f8844c8bb316fc2ec434d879e0d3213ec26104f909ee130827a88930fc42244375879a0dd217fc3d105fd0b2613182c8863f099418f431b84ca0c6a441c3cb26b50f861e583e088030fb420044bd87e612f220bc3ef082d12e61f984b889770fcc25d45698b8215a2247c5c5091d15962e08564904b220c412488191062202439c88310e520664418818842f238c10b482191c62082458c8e3116121de47188ca900b238c402481791c6205a009c877002520f643b883c900321dc400486190ee21823f5c8d70fd5234e46b88d28fff) (q (ReplayFast.packedGroup 6 0x61c09281509b6b36ac1eb81a928360a3c6da95bb26da36ac6da883b111a36e40d48eb5276210a471a4db9907223bc6dc96171b6936e60d483d70c8a0a3400a862f27021364239862f07ae06a46d58645051a00546dc83371b0e146c9c04db98c5e0f5c0d48645051a008400a83d50a864e0438486e5065e3b926dacdab03520f5c322828d002a506c14782b71b1a01049b68833107620e445a880d111a23bc9d88da50c5e57fc9c084d90a1214446da8dbd0dd604949d7870b0b1212fa6d5c3d70352506c14782b71d6a1edc118821f1ec239fc314943b2bbe36946d5960926da20ec41b888d27be100421284fb1b7236f423c847b08c217746e2811b093636bc25895e78cd6579aaefcf611cfe18a41eb81a928360a3c01b936d1cfe00dca1d8f610c5206a41eb8645051a008400a8eb510762234b0b84290802136427d84e91ea6577caf85617906e4f7c41d87ff006e18a4b0b8df1020e57e405e561788fa119423d8f3d1e4a3cd4b0ac76b108d57fe3d287b30e6950ee3d287b307ae06a4322828d002a50ec39a4e7f83520f5c322828d002a506c15b8eb51cde3644aff8e69287610b473f56078ee239527b0c3d70352506c15b8645051a0054b03943b1d6a372c7b0842d1f45584e1af8a98ac230f5c588960f86be3152b06c3d52be5581e7a183d70352506c15b8eb52c0e372a7a4c66b1e91582e72d95c51ce9582602280391b21581e2148f60ac0b182c16f56039b0e3e52b00c3d728360adc75a8e6f2bff10a46c855fd8246049472f8d871cf557ee3758708abf3026c04e95f79d92571479255f5820e3752af9c2f305d219e416f55f18666361c2148f4cabdf020c21495ed820e37daaf5c67128125032af4c427086a36aaaf3c6cf0d1d3a8e1ea83d705b23a8c16b55e5abca187c30e8e68abcb3cec3158e8aabc72fac1838bf0abc30cccaefc1f302c957763f08656abb70f541eb95d982620cbaaebc1152a515756189830b1989574e0f88164ab9b222c37695be9d9b573433695c51d99574605382deab9f026c05e55cd9d6a109c7a455cb9d6a0f5c31a8637051a01946d5447f8cd6011423f93ceab8b0f54ae1c68301620b7aae0c03704e556f6ac689249dcb1bb43758ee50a123b8aaddc037006a386aad7c62926d93afe2e280f3042d3ae645d883a9d6b0f5c754c64f00e20a32751c6031d37007c1464e558c4a4f3c6edd3e3108d06a675f8ea303523ad472a95af1bb600f4add8833107620dc9ce87ff27be11d422f8eb91d52189474d8847013a54cc06055bb9caa56bc6ed8ebf1d4651bcadd55afab7a3afe0d48eb52b5e13ec75f55af9caa56a6022862b0802223c41e93ce835306a472a847308f211ec2308ea31d72376c754862b008a3a6ca37809d107620dc3ff93df017a0c4c347558b813a3882a64c5312927019c2104eb1814219c42254ead8a623a862ee855c9d3f22342004e9d80ce4eca710c83b0ffe03020d4c1a90ebf1e943d9873283531d7c0d44d97890207e23afd5cd1ca906a675f8e55035201049e7883911de1d7c6cb8eb509fe1c226cbce55035201049e7883b111a4ec42398ea28ebf1bb43af8e9c9b0f0f541eb8767827a1bec197475f87aa0f5c37286eb065e04f475641a99caa388474f8ebf0c523ac475c8e9b054609bc41b93df0d26388475f81a91bb63ac475c876b2b8106a67108ea12b160efc7588eb91d36395475f862906623a7474f83971b0e0f2405a803d28de524c419883b107220dc3b3875f10b21ffc477886b27be1a3ca518d9705461b4402486ed0e1213641b2834302ca1e6c08e886f063e53240d454a3816a528aac5ce211d623ae472a8ea11d7e18a4ad4958b2926376aac5ce21009a562aad4cebf07aa0f4c3ae876b078e07cc75a558b9c423a841988e9d1d7e1bb472a862907aa1e943d983d303de0f1c3ae870512221cd441e943b279e01147514eb1ab5e3a841988e9d1d7e1bb472a8629279e20e447787090e0a13643ae958b05ce0efc6cb804902ca04cc75684e909be3a8ca1d8eb09b2f3a7c15c8d96ab173a8475f83d50f4a1ecc1e983c70e6a05740f9943b1d6a13ec7514ea19caa0f541eb958b1d3a04c475f832f0c521b9475095a92b5e5642adfc8ef0e1156be72a803d008a376c2408ea2ab530f541eb8131065e1bec7568ebf09d2137c7588ea32b4f0144a1d4ea1ab163a741ea83d702620cbc3728e551d7e18a47508eb90eda569c41c88ef0e09569e72a8ebf0c5256bc13754939d36524c72a4e9b8cda56a474d558b9caa562c75c86251d423a7c151826f106620dc9cd93df2b4e56fc17595a90d261dc4ae0c47b1d69569eac58eb91d4239541ea83d31bb60bcc01e95a718b231d474d95c52b520c2cae1558b9d4239541ea958b2b820b9433c8ddb05be00f404a95cf10761ffcae555cf9caa4f3cae6c6291d7d572e72a803d0182074423c8eb4ab9309b4ae3d5a501795706750958b1caa3a6c1b782e909023a8c3158045279e20cc9cd95c0ab170f541e98c752b72562aae2ce550c4a51bcad4883b106e1ffc9ef80c3073a1a4aae1ce5528de20dc9ef86250d1d5706a0684711d5156fe1ea83d318ea5674ac555bd88ee3a8aacec3d52b3956ee23a8eb8ab730f54a6255b78eda32aaadac6ed024651b41af95b0ab671bb409195b328db0c7442c946cab670d84ad8c15128c2) (ReplayFast.packedGroup 6 0x4f7c479432b9b0e39ec27486eb1e6a243c385875d0c163b3472d832b0c2209ac004827707aa0f4c3b6876b1cce3a140fa8e63078e0a6417a80cf08de011c6c882b9030e2bfa237c0091d9a396c17a804307da0984017805508de02843f589049e573cd44874effa70609ea71fcdb91c7e189c7344e3f9d2a36e66dc862b0c523d0a6dccf2b1b7238fc02280091eb23bfc9d84f59808a361c0048f5b1eb13bfe77f888e9eb713ac7ca4dc3808a370a728c40127c21a3a71fcd871c7e3944274804500123d661488dc29ea713a42004f4d81160ae279ac88d27613cae6dc8d8700123cac71780411e863b9437584ed2b1d3ad6349877108f63cd26dcc0092bb6182c1988eb51be23bc4149826f10664e6c7668ec91e263d247668ec90012098417a82eb120a36e27a4c00907a60bd41ed8c589d6b00240228eb512223bfe41e8ee585224db275ac0451b0e002475a8dff1c2a37942748ee49d9b0f54ae84eb59b0e04c4766804500123ad4772c2931b853b3602684d91d9a136402684e909f6574c7c34ecd9f2a138cae98fb29b87370c9b64eb5abb61b9478787091b0e3a8e78784e91dfd38d603395d69c5704540484ddf89d610026e1ce9f107536e62388f249b1b19b448f4d89813a158422545ef8c0a0a3223fc027065d06a61378191a7c61a3a004c47f08ee06a40c882a7001106a60c881a91b12002430f959b26d906a62f78e0f035211fc6c480090322187c153936d10761ffc22f84731eee3eb404e80bd0182040408381cd1b8a50ec72545ef88ea11fe0c881a91d6a11fc03a8d8d1c5511fe6c480090322187c9e78db91b1200240c8861f03523ad41eb883b106e22349ef85ef080257a42138065051a18146e18f5b2b5a11fc7664dc389b206a475a87ad044e118c23c85791ea6138c27e8f4d286e38d22f7c83727be20ec3ff81a91be23694afc8065017a030408085ef08f23cd40e695291c5d36e66c480090322187c0d48dc31b723694ac1828f26da20dc9ef847d0bdd36e60c881a91d6a36e26e1cd890012064430f8dc3277600240c8861f03523ad441b93df084e11947a493bc9b8706440d48eb5084e11f47ad4d899b12002401e804508ea11f46f84d8983520644004861f1b12560c1478dc304dd36260048037007a01140c88ee51b11370e004803d008a064441b93df0bde11dc6ef8e0e8bdf00240c8861f1e7a4ef4336866b2bed06469d981a907ae370c032828d0c6a00240c88ea31f72189412f85ef1d6a3d641f79583051e09bc419882f1dd2361c7c686eb1f794ece0c881a907ae370c032828d0c6a00247518fb90c4a097c2f78eb51eb20fbcac1828f04de20cc41786ed1f793ea602393b29d473a8c0048191008a00f479d84811c153a8e0d48dc32b060a3c0c8800904da3a8c23e8e0a9d4706447518ed50136002401e883310764e743ff888d018211d423184792bca3cec7b98fa9080219c42c3844a9d4706a41eb8dc300ca0a3430181912b060a3c00483d51d460b8c16f82e51e360254705803d04da20ec3ff80c11f47074423c8fa89b8706446e195ed08ee3e8aaddd5c726d93e8e0c895bb1f72370c0c88d8d1f4556ee0c88e0b0012370c01b86250bde56ec7b9809d2bbe20cc41d8837273a1ffc9ef844b01821a4c2c48fa908e657b66c68f3aabbf51bc00455bb8322002470586251b8600dcae28ed52b76572e152936cab77026c73fc83b0ffe36d608380bc8bdf19b43358ed52b8a3dca004c1911d1639fc004866d0cd6582a004c1a92b760f5c032828d0c0a36d42f78dd50076386caed8e5f1cfe01d4ae586190012001cad688f5105e1bb474a55bb8bde36d46c880331ba9377ead6866d0cd6377a772c1a91d6a11dc715446f88de39d273fc19103523ad47458e6f1cfe109c7724e7f9b6a3a3c6ea803f1cfd3d867b08039006637c27b0cda5007e3622772ce6909023a3a6dacee50bdf36d42f74ddf9bbe57146fd4ee59dca06443db87a507a63a2c6ea8e8f0c3256ec72d866d05da1b8c3698c6519121a3c18388fb9ec223eaaddc1911d161b4c6da8e6903223a2c0d48eb51cde571473a866b08e63a1404e86190d1e23ec3ff80bd018204040e6842f1c363644a1dc0652a513e8e23a8f3a9ec31ffcae74ee59b6a39fe23a8e689c5736946dcc42f1e3d36d60c881a91d6a3a2c2138e6e9b5702f418582ca9b370c2c1898b249b1b06440d48eb5086a10a47ac419183523ad41eb941b0c8a0adc147828d002a01546d581911cde36447318e1b2b76061cafe8d8d0fea202c0a88d9b2c0239a26cdc4d92b3d363604184292bea17be23b8e68832336ac0d483d70c8a0a3402a801528360a3c15b8eb51cfe36d4315862904da20ec2f78e2f1b1a064471545ef835236ac1eb941b1b6a18a478786250c5617bc15b8e7f04be19141468055002a0a3c75a8833107636e46cd8da51b8a1f6c24084691b1202746d74db587ae06a4a0d82b71b5639fc1478db526d939fe02095bb1b1936d66da81a907ae506c15b8e7f1b95366e09181252c06366a73fc83b111a1fdc6da8dab03520f5c322828d00aa506c1478eb52b763c3c73f8401085238d40c384fd2bde11ec7a94e7f835236ac6da883b1e1e0f5ca0d95bb0c8a0a3402a8015051e3ad46dccf4303231fdc406862f270236e40c8842d08ee57b40414db99f4613642848e511f2a)))) (q (q (ReplayFast.packedGroup 6 0xe74ab355978a16565aa83c2532a0d533611f94cca81f0fb4a07490584c62412481c25f1205220e3e38882aa370b94a8d45ad8ab616b2b3fc303133d59f64e58301133d4ebe27693aeacf7554415182b1201559e604d866d0595549639595248c8318fc32087b8acef20cc136541f8b1e507ab3ac5d9115e1242b39c04b011559c604083612a7559be037841cacdb088c10d81f8acd719cc3168614acd3191c20f566780d608d2b32c27f06b135beb328d6f0aa62dc2b32c54f0aaa2d7ab31c24f01ee08d28c5c4fb0a02462ab30d2db25ba1dac96b5573aae6020ab2fc291001159762e680f90469596e1218196a8cf14b4a33834a92eb160c2eb497392e625d430a5659847a091c1218a64ac4b233c45b47d98d921852347c0ed0d76124212cc2590fb2179a16ed3e10cd6121cb12868e814f029c16e56578f421ea43c25655847e075ab29c23f03b103be07680ef0ff202f29d7c041275d59467c185291db5593e376831c94db0494536564d80ca022ab25c47d1e815016a028bd2ac9337640e68e8890bf158442f8d88912b225441d564783de5452b22c4ed0e11590eac6936cab8301040a842ad855a5702b20c0a705b558fe1ed89acac7b0194a9c563b9c82221c71456399ef615847c94d839b062fa2b1bc1290de22182b1ac76b0e0558ce44788012b9d360e6c185831b0958c628980f0ac5f1004a8780c0ac5b1bac417562b83821d742dd5629867e3a92b13c50d2b7d589636784b0ac33172c2e485092c313b3600c9380916722cc24740118ac20fc46c488a5114e22e44158011097d1f9e1f88ecd02521f9ab11c6790d6d4efe30f93be9d9b158476654618b7207ea9d7c6eb28c24eba3f3c8b90fcd588628595beac3f1bb4385561d82de09142a587bf28d6175ab0dd3c712195866268942f003217f49c056178b961734a14560ba7a2222ab04c50f2b7d580e2848406a783182c26b53bd8b8e17245eb8d6b0b0635ba294c5c90b9a149e058868308b9122e02193bd276112262948527091612249e05601803e0392078c5c70b961572077c0ef01e21f6aafec5cb0b92221aa30d4610e1557de3d187b10e6557d61ab8359064a2db6140861495eb2bd4afa8b690b1e2db2afac5830b122dc2af8c3c30f114ef69de888eabdf221c28f55ed8d521b8a3f1c0bd0ff61f8aaf4c6ad0dc5577e032808eabb70bd413d55d38266135aadfc5cb0b92563e09984d0910f0fec443542980ce1072a02cbd727e316045e853a78eb206f41c950838cd639463118e50a0df099c15d4afb875650a257acaf515f62bda7f6c7d10e713f8e09186ed02a24fc418f4fe180be09ea42fc5f5097d105602584b3082a217c239940490bf012c42f900f082a04940188fe31fc241ba7f1c85f009610547f181cd08e6420a7f1c09d0062105409280c11017054c40587fc9fc311a42339089210607349d3946e90bf11d420a804b10be403412f86291fc220e44814fe189da3f1e37595be90bf1054025885f1f8e3f8423990089fc3247c47c88ef0dd624927e3c4150096217c335845f2009217e31084ed0dd6563ca37441588e601440258ff91fe6139442f84151fed217e02580511fe613943758fdf0c52097c0278031002e00541f984691fda02742b08fc710be112c45288a7117220ac25c86350a4610842088fea90bf1bac33486711fc20b8c16e836d06fa3f8c094831f1d9a22ec42f4fc79f8e574a211c83d28dd105602580511fbe1bac314825f002a0fcc22f84731fda3fcc04e866b0ed6247c2b087dd11ea18d41f9939d116a20bc22684b9090e105429184231fd5574e3148e21279d57463a68572aa7f0bb417983a705bd51b624393e0824f027405e409987e6049c04c87daa8cb1c7c2ae53e1813a112633584488fbf09f442087dea77b203c0a853bb8e5654fa9c7c09d0cd64e3c22453b3807a00dc7e74fbd859e06e41c64f8da8e610027c3c0450c5610027bbc6290dda4db418e885910653d6e19583369eb352449b64f3585c25672766c1291d993cae3158045279d3b3637884be9d7f3afc4764e9f801e0c7a74ec8ef11f1386e0a083389bab011c74e4861863e21844164c7d873e31f2241c32b1cd2120c7314db99c36140474a44839baa120c74f8db91cf53a7e199833709b201340f78e3f826605926dcc4e91d292c8633686928907120c3138e9494db158425f44839baa120c70d8a6d1cbe002419f804d1d2a0ccc376870903de24240b28859023a0c72536ce5f0906386c3d287b31d2a2c845368e7a96431bb4004833f025251b2536c50b0e69120e72f8dd51c7e120a422c6432991120e6ea8009067e36e40238845090629b2422cdb900120a64021805500ce39bc31e827d1d3e2112536c3d707a62cd4590830714d936e6004829904ee0f5c6c882b91b7138fe72f8009067e09dc1eb81151b220ae414c8db9830e2c02195cdb906563a52241c18701163642195cdb91cd238fc6ea832b2bb6386c6c38e7b09d21bac237cf2b0e110cae6c38e7b09d21bac3058ecd1cb60cac747846f090611c47428e75014219c42b084bf272a112a237cd871cf613a4375800528ca3d4c73d432b8c163b3472d8d871cf613a437580090cda0cac00795fd1c360cc4733876d0e1624249cd82f505950cae3058ecd1cb619b46c38e7b09d21bac1958e1b0662399c3b6870b1216) (ReplayFast.packedGroup 6 0x5d1e25993baae8b0b6c055811aae8705b4ba0c5552e7f1efca5e573d82de0652b9dcb11060e2c52b9ccc87060e318ab9bc37d05b1411e82385d4ae6b51ac2ea55e3abc65cd454e8301152d5cd654395e3abc60c341818c58ae670c849e5485190a2197cb4f5731854a449a1dac3b529c95cbe0b8852ca897512c2ec572da72e175ab95d3972ca55ca61978336ae4f2a8c1858c62a9835304248565d849e59729e4d3c903355c962558ca6ae47163c1cf8874ae430914b87571f82da52f2b8ec32115f52146428862d2d3d5c6e2058c2aa9071f1ca418882a62b1f0c2ed5079a62a41e2b8cc62d05815bc68e88aa52d475a8c6444205840a5bc2b8bcb1516220c2458f5715808a1002b89c337064e0f1ab88c78f02f95c3e3e196a70bb55c363e0947cae171f1ca695709827208d2b83c7c329a55c1664397038612318ab80c63d082d5bfe0de81b509a95bf6022803d21d15bee0bd8358ad771244455889890a35aec42856f98cd606a2b7bc04526d93bfe77f8832ad4300840455115a22a3f6c21790f2a6434214980842926415a2e0b896c09fc318f47f04851a146552442854898f4254da103c8491162174c2ed857d040e5222b44c23d28c70e7c48a485190a25bc415282a321465a8464484ab28c6329a43dc8c910f5518e58f87c70bf61e84a6993fb02da0e5c639968928c60c84b4556f580920ceab79c6ff105d5bc6b508bf4addf0d7c9fd56ed807a5694ae756eb807a02fcad2d5a526d946468b7842f23215ba60d395192a555b0e96d907b20ce109482c52dbad864b6c21692f6ad8710a42199316840b5a84b6141dba76e112a0cec1db040607720ccc19d040a0662b73c20b03ad5b962c794cd272e0772b5fc3e909615ace28095a8a147428cb5f8bf4aab75acc5fa955b15495b8e0da9378adc30df419b56df85620a648d356ddadb640ec14e9010adb70acc14d922eadb32c34617835f182d5b5e15782991ff55b565b2840b16a551f6121947caaa70294aa956d3961a30fc2a88c4eada316943c256cf837a0e52b66c07105115b2e2558c4ea6df484c3699214a0f341e49b79052a0d341a4843842720b55b26037853708415b1e2cf84c10a315ad68b0918b2325214642896b48d7f0e8c1db8c7b1956163c35f85d6ad6b5aecb5a87a12d8e54dc04856c797ea5b0e644830118c95ad6b5a866305815ad63d08bf52d6a3224a9b96bf954a0c0c63256b597ea2c7c1b180811ffd4fee121855527f5580600a9600ad5746f4b5f8ffeaaa7079407250a3a1460c141888a96a9a71554a5e5387a70e09eaa43d50f281d428e543830b17d5400eb6190a32002109480150a3885a10cc8ef500584964fea7fec49700e2107a428d0a3072e1e84a6983a3076e0ed41f495372d7621427e4ca691b570c2c5884a9998aa0c2c54c4851ad560244b5a94872aa65b1c344862f0bf65b2480790010ed612c48048487092a11ec16c90051f923ff404e93e1007e22a442888011b555b26157807d150d5b1e8e68fff0ed6471c23d90a1020e5af6543808114d1554e8e5900d055e5b1aa43d6bd2aa61b4c80582af17de2dd45f98a87034a163c0839486aaa7554cb63cbef16ea2fcc5438745283d534eb5d96a0915b534c45656c5962a0c2458856c3a00e479421491f2ad83102ca3d852f117e2262b5fc429237d5af68e586d323915aee3d087af0cc61ccab5cd47b2987530c2ed56b7806a4002b5aca6906222bf2b57d46b0bb55aa6205852ead435aa4184830f17d556de115811aa9c310bc21a92da90eb516443a8882a7f71f1ca708882a7ef156c25851dda07a041c86a51db8bba12c28ecc74727f5474e633830b154d47468e8830b06122a728e8cc5906262a5a8e7c13709ad428e3d096a123b60f943d490a31912473c1ed87872b6e47328e7d1d9239e198c5fa51cfa3761e841f28c8906c62c7a851c7a107ca1ea485191d10f0e473c2fd85f90eda47341ed91d32d2a2a728e9c30b18b1474685187a107ca1ea48e483db23a21e1c64551d18eda4882851c7a10f5247643c390a3239f198c9fb50a38c5e473c2fe866323ba1dac8eb86890f420f943d796af067611ec23090a323a200fc04e81270e6a1fe44008513273a223c225940f0abe13a4a1b91d290871ffc09340c38ff6210a05fc0c3000602faa0ec06728394fde5fb96ab061e4fdc64556b3ad5e2a741878a86ad63155457e56af86220c4c5f856ad849e036408d56ab97ee0c4455351dbad42487c33191db23960f6c3d083e519125aa65f8830518b15a9e46f88ff0dad5a9655296a3860e3192b50c6532d3f1e843d78732ad3b2e341848b92ad370864112811aad33093c0fb569780ce107ab4ac4a10d995a4e24b9668ad2300fc841568f8c72195ab46c24f0235556e1868c88a8c732ac63d955b0736518c644568b8f520e3c1c880ad05b55a263d487a10f0d556e5cf955b195559fe010832eac6f0fccb1b47e784ca1f9a0d4c6250351557e2ad955eabd70fc4af554f3848a53cab38c5552ce158d631096349bbf010c6ef559b854e566aa9ec5812a7955ae2aa956aaab308fcaac55238f7e548aa97c2412a5d52ae3ac94aa927b59fc49e566b8c7e59aa4bac23f12e95a1e01e936cad0b01049b64a6d89ce29b2b41c03f08015a063118846aa9b160caa654798b0e51e2b32c1772cc94ece02293b2aacf)) (q (ReplayFast.packedGroup 6 0x1e843d7821102ce082c0b6816f02d205ac0bf97972f0a5994bc6979106ae0d647e48317064a50b43a2837b2a26098c1ed8c59139e27341b282c50c2a219c36487db2cd20ffcba341a1af32508c3779705033a1f0c0ee824f0d7206840a08145029a068cbcb816d297a01d425096ad044a1cfc7e480770736401203bcc591392273403b8c7e8e7f1ea41d495312c8207da0d1d799284606840a097050dde1b3c1028245033a1f0c2ed81dd0f6e1ea43da87a10f5e5994bc681a3297a01d425096ad044a08ac07a8359285a1b34306954f03ab03449bf847300a501de03b83cd048a1f0c2ed88d9115616fc07994b529d21fbc217809f03565c8400986892971068ebcc97050b7e23643d4819d2f223f243a287af0d9e0814bc69665029a05142c588c7115621b412288510f6e1ed43d0821102ce082c0b7816b06ae0d64a899785062e0c94a16839b06f631644e789c9139a0b1c162861500261b244548c7f083e53a49dd84b30ace112a0d0d7992e0a1bbc2c586cf040a09140ce87c30bb6236445588dd117a20542df88510f6e1ea43da87a10d721ebca7981972c3a0844105816d2f0a5e5c9e596fb2cca5e34bc88325285a3f243a29513073631644e786150d9231fc20f94b51ffa4eea0ced7992e0a06742aa84d92f325a743d086b90f5e1cd439985570ca65e14b90868703425d7ca1141a1848a1f0c2ed88d910da237444d86b90f5e1e84bcc87330ca65c842df86890d16068c0ea8141030e05240d0843f087a5e5c1f6840108220f3c1af8719111a2724474873f10550756bcc87af048a1f0c2ed88d910da2374460881502de07740ca807503aa5e5c1af94b32f390756bc588ff043608ac08d8333016a0e5cb7241a38d721ebc3d097990e66194cb90868b0d1209143e185db11b221b446e8863118205bc2df96af02820684bcb871906960d34abf852d0a5e099431e963683435e2c19b419daf325a74b8287c30dde15440a5858d1f9a236c952819d2f321ea43d086b90f5e1ccc32997210d0e1e1c1cb83ab2caa06947e4419daf325c14b4e86ef03aa15443e18fcd11b64a9446c88ab10da237440a858d029609140ee81010f5e508cbcf881d072e59540ce820b0342068c05a819500ea046c11580f911fe5e5c1af8c59139227343f18c7e903b5e6437781d503ba2074bcb835f2f3a5e6437781d52f2e0d7c62c816d079e16342a887c301e65e6c0cf892c903b15443e18fcd11b221b446e88150b1a052c122979903ba1ea43d7978b11fe059c1118195072201d47e4839d10395e7ebcc97052d3a5e7ca1147e380661ae4a5a80590fc55e7ebcc86ef0aa21f0c7e687af11b221b40ea821b11fe5e5c1af821903ba5e6cbcec4a118fd5e6ebcc86ef03aa5e5c1af8c590aa21f0c7e688dd102a052c122816d032a0f3c46c88ab117a16343d486b901e652d4a74892d0882069c642857b1ffb12cc281c4290a0523febc5835683ab15443e18fcd11b64a942c6814b048a5e640ee88510f6e1ea43da87a10f5e53c4a35978700ea082c0b6816f072e0754bcb9785016a4f2cb7d969b285a3ff49dd86fb13b219f41c988ff073a3f22bccd48903b93186630830919095e5e62a830918d55e5633986b6af270c2462d579183620ea4bc7c32107215e36133826b06a9590633e9640af170c5c19095671f915e263d487a10b6a1e22bc3c2390bae237446d8815254a5b9eb738196af0b317c1848c82a847322c1848c66a3a716445504fc998ea0c2462b4aa1aace0e740d295169533451c2ee914891ff1e843db87b50f5250b4133885111fe0c244e79423191523fe3d087b70f6a1ea4a168267138a508c633486186122e32377cc5d061232020eec1dd2f122a620eec7a123a23f240ee8aa102de23dc11b83e92e4e15543e185db11be23fc46c886d11ba23042df82512f0e0f9435c83cf0e3223a4296852f0dde0edcbc283f302521044b4f91d304ca194c3a287410dae1a2c43057898f4247447e488f7046e0fa4b9385550f86176c46c886d04a25e1c1f2821b0f5e5e241ab41dd8f4207743d785570e692a8662f830b15415e2618b9785a3a20edc1d191d32ace5e123ecc6cb0fb15e061858c5683bb1e848e88fc92f0223dc1f4823704a20f94b9383970f861544bc3858d02963f3446e88db102a4a94b2a81dd034a082c0ca83a3020e2a6abc3cb8d061629e2bc2cc572f070c2c54d578198ba0c2c54f577f8ab655b2bbec329072157c62dc95f0aef716340a585d528d351a40ca57798bba45aabbbc14106755dce2ab9772aeeb01340b2577389865dc629e853b02f2107abb7c3fb07ee14ea4ecc26b07f61bec30a4961876e0f924afc95f12c218524ebc9d713b21852bb6c32506ad5dae2ae9768aec31c640b887a90f5e23044319760a8d71544122814b28d63f32bb4c7a10f5e1cd29ebd3d7255d1d1e3a381ab0acd5d9e312936caecb155464a54c181da5302bb1d37d0a7d5d86296834b09660c5c37e575f8b6a595ab3dc3a307c95546b3d82af2aa15d760d984d4aeb7103c3ed575981fe08d2babc5a50af15d56af582feae575cac2ea50478a9e08fc2c69046ae8f5d1c281567182da59c2ba9c24502da5cd2ba8d2a52ca95d3e07994c182e25302ba6c743034e1dd4491c92303ad21be4378826ae9709dc15d57498e8a0dd2a85d50b2af5530620587192981) (q (ReplayFast.packedGroup 6 0xceabc2d03f020e435aa5cc42921c51ed63db87b50cfa0b7ca5c80ab04695b8ebc283132dc55e6e2d08784ad3b5a7454157998a82289abcbc3c105e55e4e13482e8af17017c13e419980fa0662bc4c16103fd522e2c8948aad3b5d6c53e4ac1ad3a2b02bbcc95514020c1c51655d5abaa5de469a5787848608e453e5785adc60c1c6755779860e3362bb5cac715b20c245585767874e0e4a5e2c58117895d8e12585daaec30b0c17f4ae795ce2b42b51d36515895a76b5183132d395566aac802eac9b0aec023964caebf07b412d575b861229eaba8c13d09a95d1e2cd8784ae7740fc214928aad475a8c67d572d90561502b84c3b307c95c061d39728adcf0c2c5d356e58f521ebc1d386cb86421b2c1c856e39a960c2c66656c5877e0ccab56c05f2e0159a6023808a95832af4b348ac0ad470c2c65756758f7e59d2b4ec307196d59a61848aa895cf2aec1848ae69b3710a498c4ae3874e32ea564cae315922aca56ecd9b15b92b8e571830b060e34f26cdcd9b06265a72571ccc70626338256ed66915c52b26564830915b9366e6a3830719cd29d653a8d9b14de0c24535569d8616332253acb4d14ea0c1c5975669956e0c24566564182661462860d0b905ea4302b1bc8e104360d62b0ec3bf02ae07daaf8c0f305fd56de01e9766aa17163ca854fbd874e0c847de55598f6e1ed409a9708aa630efc1795505859e02caa61c1b92dc50f863e283e0a97302b47e6443da98610f2a59c26b02724de2a44cbc71a320e746a4440d879a1032674c30919d151ae07b8072a8834ac436992aea847131429e537f849608fc1228aeea6375994aa751d9a5e641dc21493129ffb18f40084fcd8cfa0b7a433c867178d351612780d702352eae323841a95f7086cadb49db81ee05dc03948838bf2220a4e6cb6f12ea2d2a4e4cbcb0b0635124bac309165924561e0944091ff5dbcbb143ad85da0bcc1d682de91d72d2c11c8bc6914f09a4176486790ce2f92441c5fb0d99219e1848baa8fc71edc3d487b50f421f8a428d2ff26aa109c98f484fa63610a497d40a5814a028c11a482b80d6107a40ec67d05b51f8ea16828c8ecb102c595473f86422bec365c22306ad1afe1fd83f50a311ae601381648c1f052c2c887bf0aa25e1a260c3b7280110362df91d912e90dce2c181a7125906762c7972d2ab1053611f81a5262a21cc1b9401380261e843d786db0e6501e62da855c8027004c6328851163e01e40a6819d0c1e27844ee86cb0d921854aa48c8918ca0f443d086b90f5e16fc2aa87c7081a31cc1af87350aae327438c976111d621f446e888328b20e5c3b29789195510364f089dd0d961b2430a87a10f5e1cd43d487af064a1bf42858336833b55246449725191e03cc2e2824307a21ae43d785550f8e0dc42ed8c9d11b2155c45594b5081214fca92853b02ce08ac63984c10fde0d7c651970b034e01d4b568b9e829b004c58f87a1154a0904b5188f707d2094465383e50aaa06743df83b7195501e60098b1f081a522464480790299183e2528ca6829b5c94639835f02da325c2a982430f8e40140a68397173e5abca5e824f028201d4b568225021e07da03cc013081a5224644820510a25c9458f85cf00f25daa1b8c40b06e2176a03cc9e113ba1edc3d487b50f421ebc0bd96fb285a01e4364976d0c2901e63d087b70f6a1ea43d796fb285a09dc9e5817b0f8e599464b8553048627844ee8c650d72323cb3486cd01e64eec334860b0bb604f446c84d510a622ac17f94e90c1e24749bc8c9700f20c845cf945718f5183e050855f049e2e7ca2b940d109e229c225452b8c7e199a206c013192e2c7c3d08aa52d4623dc1f48251194e0f945cf839706f716340a58551048201f42ea977b11b6082cba84371915e52d2163c26705710b16302860b0d9908460a58243073e164448a887d10fe205441096e683bb102c29541ad8b7206b20eac3292a0906b6354965683470d5c1aa817705110686b9d8a68833b0e5c4ed89df0d7e2e7a0b5c4c30a7905a610c83e6829b325c639816d28d5004e00997992d890516205977922d1004e0ee84ab0025027ebc98c7e80ef1564a924013af325c142aa80132f321b3c102819d03ba093c3d087af02c21ccc31f80d90b6e12840d681f90d9a06bcb4d860d0c1e4de2009c19d0f521e84af881dd09425e64b828245033a1f0c2ed86ef2846068403b814d028a05040b4858b11b623c446c88ab10a6077412785bf0d7205acbcb83cf06be31644e489cd18fe03cca5a94e90fde103c206809f033e004c39f8fc90e8a55fc389834705fe0dc41639399105905aebcc9705048a1b3c102819d0f86176c3779423034201dc0c3814d028a162c46d88f111b222ac46e889b051e07743d487af2cca5e447e4874500f2021c0b5839b2a4255ec28086d3087d05ae3d7978d067a1ae462c89cf139227341b28c7f2a9e219ca5a80952eb501e63d796652d5a089411580f502d6068a03bc16903425e64a1186cf2e0a09140ce87c30bb6237440a81dd049e1ae40ca807500f21284b568225045603dc07a816b03465e5c1af89cb139e55a408e815700ee1cfc7e441a38f6e1ea43da87a10f5e5e341ac954f285a1834366416b82ba07520b4c1a12f325c1437794230b161b3c1028245033a1f0c2ed88d910da237445e85bf051e21443db87a90f6a) (ReplayFast.packedGroup 6 0x27401e8e7f26d93d5e79c85cb0b9a10a4afb98791ead590e31496432fa1621e23a86e2b10b4c64274930ab107049427698818dd612fa89dd881227a13a489d58818a0213ac9345387813617a6c4085eb0bd24e1c1655881a6da3bfc41985f127360b2a77fceff26d954862c7823f2a4124662c28918b0ff01f40ca587d8436238229dc71f0a7561ee12780d703f9521611f9484b0f3190c20d586f8b4a354a0ddc1bb30dd5466a8c8774b0ef09541f158758c86524ac39d7a71a8d61c60f18164b0df06dc017586d844a15eac35c74d0af51a9e0de86a6b0d316942b958678ea21d5430a5865907a56da015c01b0056059235cc0170d71618e028850f27016186acb86052991617e27d8f9ab0b70124a6e404f809e4e02491c14b124522ee45d890eb0a73804c298df91b161814c2d444d8b8a1704050867108996176454883d277d616ea648e02b08f613cc239850b0b320f415658578e3e1cc2c2ac02102c9612e2e285c13095614e7008dd11bf2565c70158518b8216fcc2856258b82170c37584b88b2717042e186eb09ca164cb1284b88b2717042df876b09ca164a9ecd3d9018151ce2e085c309d21baca39890cb0a31dac2c95473a8e612e2c27c5c50b8219ac222584da77e385ac25c09d088d61260e68594b08f4e744665845826600ba378c6f1063960862dc98208f9f1f3c1f255038cd6112a772c62b1dc914be98a95030a5d50261319408a907092ca41584387ae1c843dc40d38d36034aac8c0712b2161061e1878cb07f197c32c8614b07b1c7c3995361a6c20a32c1dd0e321da109c88455918c9e107a814c7270a7d409e3149590a04b40a481384252049545e0d29517298d60e62058d56979f102c5e746f38dee1bcc3dc583789ca478ac1ac4e924155eae322828a9e0b0e7cbd54f039e0a3c0c11a58338e3a1c6c30a58318faa4f72a2fc7d128be1c6c399552d824e4e8c9f054ff848254b21dec3bd29fd60be38f853eb05b13342bd576b82ba037c0ff4a939512301c5498307185d5756aea976ab05719dc22e4bab88362eacc14c64b0f71366e97c8d9b20f95ceeb9d9298951360a41898309151160a65fe830b151948be14882a3245d609e1fc83f509094d1e9a39302b04b17e430186b6b047019c0465821878a1ad43c6561d843a089406b96992c3a0574ab4581f8f521e74371581d8b6a1e32c0dc3c10f19198632f865924ad196e32d866124ad185e31584eb024a56620aac1070c2e020a0a7c155000a053ac0cc6430ccd605e15295b6ab5b19acad6581596ee2e241848b7cb0270e6c5bd4b3986c60d7459c548996fa30c41ce8c1a97d30e6c5f44bbb97765222c08c7c30f7e352ac07cd490b123502be9cd7f1b0a16245f257c798a216245c357b5af925f1a9d7c629275d5e1e16797d28c9319f4324521f8c56487ab7dc6872f691c8e120978682d71c8c0b549618f9e25820eac75903a952d636094b4ad9b1cacb7d44898c9e5b32077c5c50911025e04b80ee916717144594457aa3a115aa7dc16d29f551a61229468b01b0064010808eaecb5d9458c580b8c7e18bc3335809822a0bcac03ca5114b212d45245805815a0e1c09c81beb007006c011808eb003019ca9c57ff9252515427b84dd23055ff6b83970b185d5fee4678888a1c313b48705347a68e13ac8c957d383725d9a890d1212fa644aa890c4e90a024482bfcc1cd02a6003c05d4cd986020c3c66c57f7834e069461057f5848a25aabf9c16f19ed5fc667c836116955fbe67d836116995fb65d9839919e15f26be48301061e339aa04c67128122412be3d7c718595fae58697e996060c2457f57e7981a2fe41848c16afcb058c02956a78f865a9c2ec46498c921b32bf1c5f50e095f8658c854d192146a6bf091cb23524032bf0d7e123520a4c80d57e1a07a0a5491851a985520a7c8d45735848a5cd2befc4790f115f76040819aafb313ec2004fd19fa2109c7ec5323886a10a499144e189c213cc9a257a589f213c426f917caedb5db464456db89f656a28d3cc0118520c2461f46178c2e09b2805c62724413fee89f914f09d2451215ac33b2f4a0cca155c61f26b10a8615a82ab20163fec1508ffe8557469c15582932031469ebec903a856b5b6c15a829f0552469a90fc6230c3a487abedc61f0c4a18ac98057d9852e4042bebc50b1c7d5f56bea850109d64aaabead28b09da4a0283ad0751fd23fbc2748ff8a0eb5f5428084eb20e95f5682d84ed20a15f4e275920eafa31bac38557cfa3c6447427691ecaf9b18b433357cb860a2c92be4cd47060a3322be3cc4f06123012be2d7c52f8e28c418289f0af8f0c3c1808a08af8b26ec4d3830913595ac6b588bf2af5f5ebcbdf8012af8745740c39282af83137427a9074aab309acaac57bf81b65e5aba8c6fb2ea15ef604d95c8af7701047f457b98c565bb2bdbc6292dd95ed631193cc9a4b221c19b48eb9a4a4dfc47557b3826e1342bb6d76d173d25de125824312ed5ec68be84e922bd5ebe35a8012af5b33cc1af8b40af57069c2c19654af53090c0ca57a79a1a0d7c5b757a582620592bd1c42921e15db61cc8c7aabeb5e34afa4b6daf1a05ecb7d976d16d934969bf8243047a2bda5ddcd2507360e7c5dd4d259a4a0e645f357a1827a1472bcfc745034a248e491877690e7533443994c6af3b036c1795701ae02))))) (q (q (q (ReplayFast.packedGroup 6 0x12240338acf053a14e491d5127a45e5b7cae04539895a0454088811900ce585c2499429083e180c047953508ba118c230911930120bb47ab95c5070614e4ab8511991ee0812567c031011d0a762449801233a0454567809d020202f440087ff111e20ec7958067022a2b3c14e91190d565a0a88cd421224e1404910429d853a0a9c30e84012842446428091aaa17b4e7445a844b0bea12e2567d0bd05222b3a85ed0bd054e427ab88c8d906be22acb74cbfd296a309a457d7fd06be5b645fe8c27262a22bca5a49ab874e0bca4d2c9b9134a0c244d544578b3e115ab5ec6730cea1ee2b52d72314ed59de4d58939060e2692b1ec0a52eb1588635986a10c29508e1df81fe9a4f2f5469a8d6d2e4635c25f4c79d0df92ef65f48bbd073e349a5f4c39917d15056541830717594f2638c816f279252b29c5c83f2716241290fc71f28454556bed921f23d618648f443b9877250528a9c4510d0945468a9962122a213d48aa562189ee13e49635611a2ca13c48af5187ac22461c27a9194ac2313dc2809350aa23503c01f9510abf34f7c34852378e3e14f266cccd9198a0c1469a4ab195620c0c1808ac6956333141868ab0a33b48dc8ce829d23d148de1538291246d48eeafc82a7052248eaafcd203053a467a567c29d2161245e48b95f906060c0456755f995720c3466553dba7b648aaae0d22f23360a748e4522f854e48ba734c0cb0d712d167348b448303060408f95c0abcf0ac415192129ee31d0c0d38f70ab630f4407794b4814f19e417280a6a9ab535498a54eb80261b8aa52d6bd00fe01f457e5443892656429c3c65f3065402e03282b7011d3fee249841e9f6f15ac26a4fb1834a0e740ec4f9d8b125ba27b8c23f0b064fe4a8085669eaf005c02394a49e930d7ca7a4f4385ea59e279ec317066d3cee27d96829e4b172ca754f1f8f1a11ec1794f1381c654c2778d4e7065d3b7e37581252b613b2631596829d6f0124c224eb5879e05b44124d9180120a6c6c84e9f84460e423c5c47d0f1515a62ec95010ad139a658c8e2f876637c63ea83e48faf1f5c1f24da58ea65df23e7c3bb0f9d2fae2dc9840974b15542ed4abdafaa3fea544d75127751bc61df987a825304a437848cb8c3e09ba42bc65d0cc61852425d7110469210e315861f250d1aae30e900a8a7314e411a466fb10a4b5232bd52509125b3231cc72106ad17a636286e28173156c39b405b8f820d92000c63900023cf473486250172016c1958edf1d9219b475b80091de20cfc1378833273621647a182cb001e593a02dc0b900b600041e4c0b505d902e673480b91be20f240838da50c7217a41ea95c31e4a000479e866b001256dc23f88330da64e0c9ce8f3b1fc24f8478f848728390f261e4863980120a4473445e980120f5c1e985e906060c04182827919f612b455e45e987aa570c79280011e7a02e46f8866b07920c2c734847f8c4a0644adb43c9817237c41ea95c31e4a000479e8e692b6e00f418ac84310750b2640088fd11e502e60048e6905223cd478980011e7a1894137883727be0f54ae18f250cd63ad202dcef10172000402d82c9079212b418a43c99de2584405c43159de202e41eb830905cf31cc1af8b1e85931edc1e991d12afa5a9205cc00907aa0f5c1e98c5918d63adc19f82d905ae3b7c305847e80b70f4c02bc205095a578a000c00100ae56e47648f491de1015e02b8eb705ca37c40008397067600247348291007a09b441d87ff07aa3adcae18f25013a02f41ea8eb70cf20b7c00f8101020e54a46d24057801239a4148800104ee0f541e980571d92570c33c82e51e4a0b7c6f8809d003e00f405c8ef107b632ec5fe826d00b60ae40809528817300f40048291072e0f5410f83d31c5e510c0e5826d174e2e941cd805b175e0c4c3558bac80b720dc42b883b0ffe0c541cc80b880af00247348291072e0b0c17480b506563b7c1b78f430c521bb413788332736216474f82c880030024789805d1d923adc0008da500ae0a6c02d82e71be23d849c38e6880b70f5c789805d1d6e31541e983c918b10006789805d1d6e0f5c1e9800100b6316462a83c99de20d7c588405b80ba3adc764800905ce37c473485e9007a0a447928905273659da000c0012e960022000c0091e760a74789805d1d6e00046f882e717d500060048f3b053a3c4c02e8eb71d92016c792890510964e6c42088331cd20004465405d85c656e202dd5f900123cec14e863907aa0f241e984412b8a3b2475b8bfb17fa39a4af2803d11964e1c419883b106a017c02e805b27361ffc3f08f1f059619bc32b81010172124c11e81a511662ffa32bca890cad17a6ae28e69007a57e400485e900be3ce478f45e99d92002475b82910bd13ce6249941c9d6f002417a8ec89d131b04ba74e0984c6026c3ed4dc19d12370470484771e7139fe2e585cd30f1391e41e8f2a9b83370479c8e099c8e56a26e0ce7f1b823824147804b1eae12b4046829100ca3ada7abce092bee18bc14786670c8a0a4475b4e099eae3ce4704845f1ee138267ab8f391c12189423a8fb09c1338247ab8f39007a4db441d88370ffe4f7c04e85c70b9a02f408084750962579c7d84f8b856e58f27abce09007a18ac9b6883b111a1004723cfb709ea14042748f9d1c8e58847c54e7f9cfe3dc422f8f569cff3edc3148e09054a) (ReplayFast.packedGroup 6 0x15163b9887726ce28b43df93a11312252c12485d911ba2364472881526d216dc2a28a2490ef4d9c51693a1131215f42c095188eef094434393a11312626c9b38a2d0f7e21dc4a582490bb2237440a88e511b21ddc51289190a8b22ac9b38a2d129609244f880eb0f7e16fc9d0898913aa0f440128607003a0fdc1fd94790b4e23a4514849f0e1e288c2a2848f06e2289c9dd828d141e25ac045952f1d6a01f41a38563202924669b488778eee2894128868726ce28b43df85bf274226244ea89f107a20fd41fb83fb0ad212b451886bd3112169c51484a1144652a42e9820711ba236449088ed117a22aca08870f290252641cb8a270a8225ac0b38223048a1fbcb4c8563028214123bbd3a1131216dc3b9c2510d0e4e84c4d89888ad34e8406c898884a309445128919274226241fa83fb2c7d09469b38a2d2742262448c92d714521604a3c87bf0b7e27544f883d104a223b4474884910ee246c2ec85d30ee6080c26f856684a313649b38a2d2742262448c92d7145216042b48a310f7e275438785450ba6236c4788777072e094248cd4790ad228c49b38a2d0f7e16fc9d0898913aa27c41e883f707f6169c2db8a29144a1f44a7188dd11b2205446388e91232289c9dd8a0f12d659c44d686653079246638787d10e3224645078a1b06421ccc33297daa9c715f49b38a2d0f7e15a451885d9049212b44a545458a861514bb78a268ad315a4c4e93a11312036423c94e28ad34d9c51697f526ce28b49d0898925ae28a42c0989d13e21af43df85bf13aa0f441fb83fb27f2527446c83971156231c47489cf0e1e035cc3d9377033e15042b485670942289cad88a22b13b1b3c9b5589bb04e626607189ce93ab0fe41fd874513a951e64f886bd0d8228c424f8a22a74362249b38a2d0f7e51e49d08a292952623451389f107a20dcc0b7896ab11327c407580f3129654062508a22a74351e4c468a2726ce28b42c787bf13e20f441fa83f707f20fec353859f143615cca8e81a50f52089424d8a2301e614644b58543274151e69b38a2d07f20fec51294790d4e286c1ce83fb07f21a9c50d81a512d6052c8235479944a4d9c516858f047e07043ae802d07ea00741fb83fb145216eca3c8a2727761c7c507976f12d605940b68543029645ac8af84292ef551e62c7823f0f7e1514a3c95010bad4d9e2548a3126ce12ac4a55475858651d2c22c0db05d1266ec2298891335625e35a89ce8b37166cae858958aba51942a0589387ea0fe406c85b90909624638f8540b11f02d47d8588d8aae6002c44d88914c1296652f858314b126d64da8583136d622e3ce83e6b113160c52d55d187f20fecae85885a99e5332c34c54330016116c2285890b1e295ac22c9970b02264a4c6c98d0b22163c523498d931a162c4cb58018e3e5dba9f5d8430e3e283c513854502e24fac2ea563f82c2147aa8cd2d7145153961908332a9c754c44e754a98aaa25aaa03c57d299a175451b854f0b6a2892347c39d034a1d141e687bd0d7603b42e285911f6252a4a8c881b0d1621b445588e90dfe531ca4c868f0c7650222cec59d25ad4d2e38f85592edd48d61ce957a943b0fe41fd874d30d1275650d87430d4e28a24adc025003a022a428c3f507f64a1495384e9256d0a7e14f830d0602250a14fc93b060e269a128c4a904a2256ca7289d5053e3fbc01283f5003a0fdc2ae931325e64764213808f0cca4d2a14fc9d507ee0fec9dd871f0a82088c10d9377053e07ea309c3f707f21b1c24d429f804a0fd41fb83fb053e538c98f885108521994a109406853f0fd41fd92c33002501c50e86650c264a1491a829f2c7d60063e8802504ea5ff63328732a9c700941fb83fb09d24c3421495d720e5414699f92f309d24d3a7f7c54f0aa625e24ead2d70c2217fc30683f50c0e0fe44ea8a570b0a2984354848501c6275a4ead2d707ea0fe42c5857f14b61aa424280e313a9256e128802d003a0594256895b004a0fd400e8937011601f47f7905120aa13ac7f9505189ce138c7f44fef87ea0fec7f7907309fa414296bc1b32a3928761fa83f725f64154509c42f25ad09464c68251148e12a41288a47142612ac4a74a1384a2291c524831328022892128c251036629142e081b1143a0f3410c819f310a253c12498452ffa28949ff8a4b0b02538c4b88a4914264faca3857fd84a26004c1381b3148a06c450e97fd13a21ad452557fd84960e6cbfe588593a2600412881b3148a06c450e83f507f2121434386b514966214aa48a24b10b092c1cd953cb08b03ac4fb4a1387ee0fec0b6816f14250946128980181c62742128c1fd04a2093c512894f060e27dabfec3f507f21214343953c9427284c9dd8a42afcf1c841ab821b11ed17a62fc86050cb217a2bedc72106aa19340d144cf8dee133abbec3b30fad5b86b70833aaeb32e4c1868a78ae97127cac857118f7215b4ae047798efe1de43dc56df864218e2b0bc4a12b210a7614e8090ab8b420c73a55c18de61352a82c4ad040922b645694b4a9270c84af9523b83725412917c39b2af50a7614e84a1283922be2c7823f29390a7614e8acf095a122403a84092a925fac25094292d9a5f9c0b688af0e721eec3e997b5048a5ff4b888ba4915f5facbf3816d0a861564bda8245115d46763e48732959f192c38f94928a731a041c282de853b)) (q (ReplayFast.packedGroup 6 0x16862d095d0948705bcb2d4a37874e0cd21b8c6c106e128c625397c4945b12744a64a298b861704526433586420cd2513c39d28a127e61fb83fb13ca4eec4fc4a1d87ee0fec4d993bb1351286e3608ebe931f038ca11497188861afec3486be8bcf1f4c2f346bf9436150c50e8971149e558450d85430d7e25c44c7860d0c0e17fc3088973143600b41fa801d07f6290c0b2814b26be457c26d915a92e3286c2a186bf12e1287630885ff0c1a181c2a48a1c944b1f1c3e08a60943f28041848a5e9437286c2a48a1b30d2287a511c0f90935286e51185ab30d2286c5274a23944e28942a186110bfe183430398011446290a513cfef148d28962d589718a9a151c4b84a238aa625ca50fc6110bfe18343038a1d8aaa25ca50dc54d12f1283e390873493e3287c3538a4c93ab08f40d381d6939f1d0c3e08774935b08a43dc498985460a648d149318c565bda490c72106a916962d291e48c7700ecada454586163f82221c9310a8a4f4c2a291c5088600fc2a28367004a00741fc808b011e0404147863b062a4a722a2c44312620d9c012801d07ee022c0478101051e151449091f30c56011431d883b0ffe22344c4812721d926261fd83f7261600b420084d909d626248b44921935a24842a249ad86ce009400e808b022a023c4d682b7051e110c014860d215a42e431580450c76017c31e88331dfe4e0c860856305be0cfc861837d0d12436a490c367003a0094047828f01160404221893107f600fc04e80bd10021ffc447883b0c764824490968309d2485a4d6c367003a0094047828f0116040422183f507ee0fe42d2862b008a4db441d87ff139e109c4d69330939f110c1fb85a5008a04041b383f507f24c1c4d6c115024e60ea4c6c4ad0ccd16968f984272425151622183f923fe18ac02282a326da20ec44684010b4a4cd2221c02d07ea00741fc92e123ca110c26c8545131a438c01e809d135a4f3c41d87ff27b126b61fa862925f12636221854512621364016898983e25dd22a2c545088520b612f882c88870fd48f2844325f120b601e809d29ad110e1fd83f525d21bac31492830e12244441e82a304dd104e375862904be01044818125106620f445a84bd097e1044209882d08861f6a4b5c25f0c4a19acaab93ce9263007401283671262022a4adc62b1b8524c64ad836707ea0fe41fd810112d647948ff920928660454856803f013a02f43fc8801273a223c498968292d7256c1fa83f907f625ac97092e90ac2262428c83f907f62914ae8951d25ae15cc52582190f3a179c4c6498987f60fd497484e525f125ae1b3801d004a023c1478101005a0fec315804526da20ec446840109b2138c27e917b02ca070408a96eb21fd256e1b383f507f24844979932f008a256c0808115220e027405e87ff10763caa4adc95b06cd252e3df8372926317ac6c492111243188c23c9214923324fc4f088ed8616271243bc03d0cd611fc18981268ee700dc312819126d90d9e1fb83f520f21dcc1b383f50cca479494182b90d124b041fa836720a600dc3b9828f04da20e4435887706ca0cf49ba48778ee60a3c1fa836720a600dc136883b0fee20cc42c939b07ee4b5402c83fb25d20fe4970887701060554189830721c6278448282e124a121de0c3835f22ba04a4198925e8ee70fd41b390530ee60a948f2477387ea0fdc1b392d50bfe181c83c8667093e6004337419d8f7e0672344c39707b637c4103466f9366102c4d7436787ea0fdc801862b0d121dcc1fd836720e240dc151936d106620e442c88ef10d604a481283fb20e20d941ed904506621514afd907c86cf0fd41fb90030c561a243b983fb08520a94948936d107223bc435836706ca061c1ed916925920cc433793192b0e498a3b9c3f507ee400c022862b07f61dcc2149071206e0a8c9b6883b111a3d4c83e4773867a0fdc1fa80250c0e400c14683f720c248e414d83f9260e0fd483c85ff0c0e1dcc3bbc2b90ccd1dce36786dd2df24c5a354c32106aa0d4c3d38e9e8d1300e402290068c7718ac9b645a587ea0fe41fd92e109d24c9a2b4c7a70f3a1cd22b1c63d2f1515161fa83fb28aa4be41d8d18909d64d02103c3f707f627c41e88207146e15149b38a2d2952158c4c4823f311251e42508a1d076212b45118a291462160c3e18371125a289c0b398908ac7081c51b8545312e624a1d8c207146e28745148545033e069c0d58989143616e41d895748a8b4dac4f8894b01d6081c51b83d107ee0fec3e594790a8a28942b1857d0b7216942d78989145228b411d81a70b82127c511940711b222ac3f7849102ce102c51385cb0a821e9c3d793ea8ac715145128207146e1aa4a3c89f1129603ac1e883f707f65744c1384a9145202d4516849f0b8209242bf8a23313252a44c485d5034e5cac46c839711561fbca77849102ce102cbcc4545840e28dc354894b0b6a5744c1384a9145202d45168249295262644c481a70b065cac1cb878c891f0fe41fd986a84a3150cbff4207a74226243b985a70a8a54042a28569020228a43b9825110ee1ddc310876d0d0e4d9c51687bf0b7e4e844c489d513e20f4449883eb07ea0fdc1fd86c101e624645188689139e16dc51286ff29520efc2e9820711b223b4455870f0922123ca40863b144e239c2a087fb12d6059c05f82450fde158c86c4919895a) (q (ReplayFast.packedGroup 6 0x184c4ae459b8102227a0cdc19b0b3626ec4be8145004a17fc1fa8607003a0fdc047866701022594817459b833620a4256859b28b6412a309c07f1269166e115861307ee0fec9dd8089028a0fdc42a895d127619bc2cd4855828a0fdc1868951126a21544a648c98852368242ac08112cd166e03e9030833720a44b883f707f64eec42a897d13c2255c0cd859b119228fa2cdc59b14be20a439081450d7e03e45238d450f5226648028399072e1b2c51048c990aa25f441483f707f64eec528895712e2066c2cd8a5f0f8e090c35f83711411166e1fb83fb277629444b881450d7e00b41fa801d0ab612945248a3f1192102cc03896d24f9066e528816f0486051435f83f707f20fec03a819b102222fc4b98a5f0ab6129451f840b2d524a3c3c8980728fa1a9c2ce859b177925ce0a2970a92af2154012801d12ae022c42a897d07ee0fec9dd8a5102de20a40a2897314be1f1ca5f497392fa25c41fb83fb2776051435f802d07ea00742ad8a49119201f4c03902f12db167427584e302ca2a624b3c40b20612156012801d10aa1cfa4b2d031084e40ea4afc429086a4a52414c20712be552471789e10cca20a24afc2070faa516c4acd87d2095255635682ea929f0adc33348c9828a0fd41fb83fb251e4a04214903490ab12b4045481b8bba1212344c49b09610f2630885ff0c1a181c4af4145828a18442ff860d0c0e0f241038e2f12bd0f260a2896507920514183893487bf2574180896487931a240a283c9095e2574187897c87930f643448a3107be0f740a286bf0c2217fc306860707ee0fec4ae896d12f20ac4157835d087a259c20583c88d130f7c1ee81450d7e18442ff860d0c0e0fdc1fd8965061225f4253866512da0aec9ba93bb12e60dc4254897887934eec4b941dd861225920a2c81b0956206c0ee81452a92081c12188c90d7e00a4306885505be1a2418489e9129e0f041df8a0d130e1d1445781a50b1e1a1c1e4972a929f00a406d95f29193552410386cf143d077640d81dd0e42552410388c906c6297c4a389b6919309140ee833d10361afc10383630f8e23244dd8a1d094e50941b889a691930914390894707ee0fec9dd88c914a1251e3e897fc83bb206c4a3820706be07724a3d549103524deaa4820692671bac48cc045204d23263e386bf14120dc42508a3e90ab0c244e2481b804a17fc303801d0116206ca2d885513460d8c1b0820711920a8633382a091931f44470821b2096271a44fc07d127521a6717820690ab206c42a8e2f2f8921563e8829f2e12081a14fc29f1037009400e808b1052199440d89189053009400e808b05812076434883490371afc1b382c10cca1cbcb84936a900f1ea43c4473f8cca0b020a2c99306be051439f8945060e279239fc99306be05144f2830903bb12b450c4145903a1c84508899307960fec1fc86a707ee5b7c190873f02ce088c115814503ba289440d849b129a27e4403481badbe088c19080290c1a4302403c6bf147228f41b9898a83bb12ac5164145903a1c8439f96df13262844414977f07ee0fec9dd81450956290449b414582ce0fec1fc86a71452090c1e58145034e1fbc403881b118207741cf84ab2916253a0eec6bf14a6292c25a81dc828b00b400e81c102ca0fec1fc86a706da1afc1fb8a5b13e229142c8814b028920a6390873f07ee0fec9dd824307f21a9c1b686bf144a20a44fe8a5706e227c2414c321124209dcb6f822302ce1c8439f83cb06da1afc4148959128625542c086c1128e516449b88d90752214cbb0838c90531c8439f8a250642248413b96df0446059c1fd83f90d4e0fdc9dd8a2904860f2c1b689f7149e28044998a610d821d0c4fc89971336069c1cf87ef104e20a450d891b11922154388871527325d5444f49f9805218341d4838d05b6035c37884792a6127de390873f144a5b7c0b383cb0d7e0dcc19096df044627dc1d3833293ef00a430682db071a0ea44c1481d903a28444c9835f13ee0c1c4fc49f786425b7c0b387210e7e0f2c1fd83f90d4e1afc4fb8a2520be0c1c4fe8373130e0ea4199505f82020f64bbc4a41875253924fbc1010e420fec1fc86a7004a00741fb977f060e27f44fb84b5011601f4205905e903b264c01483f707f25b7c19082230456290440e849a94830c1c4fa4a1193260d8c1af8a110e42418c39f8a40a0c7039c014860d07ee0fe407580ed13ea5b7c19090c29483284439080e71482418c3e88613215a03ccbfe89aea15b1f44bfe89a6a0c7284407380290c1a0fdc1fc90632172250cb6f8321215a430e111849b21831ea4b72949ea173284439083fb07f21a9c35f83f7094242b44fa8a0113fa27e4bbf89f70816161425a930b0bba4c32856c0f3061228fa520c029141a256407996df0642290411190aca0c72844014936320c62824b6f832101e6088c51f90ad948e20763d496e5103a0e52831c7c707f60fe435386bf061227f42c0945911b623c4344952b138a1a1c1d3979c9423279407580f3128a128450849478d7e25644a58946a0971c841ac50458f7e175a4c9c207074637c24a9c9530afe16344c94953932e161c52b494787f20fec4a986a7128d27c61fc83fb13e1405644293b094370f4450d4fef8f4e1e227a9d22f2816516275fc42920953a7e82a9063084e41fa526c2452d5d291e1fb83f91445) (ReplayFast.packedGroup 6 0x4c6a4aec01d29651f6600e87d892af0074b354955803a55a24a9c01d2a9d254600e94ba8fe700743f9494d803a5432063c01d018d1b1600e86c4928b00749f74943803a495a4a0c01d26f524fe00e937c927b00749bc402f803a00ba30ac01d0c2924ee3b58690926f0bb40094935924e1dac3fe880111de23f4385c70b125f17d448f49299b1a3a74b1a48ed8dda409a42ec85d2c9d238e20983b31291231620588ac9187452c14b911a913f089c4d648818f823d4a306c23f0c19067611f819c8c0f154430341dd89e20772438c7c1245d0fe61fc89a490d309145d248658e9a5e6a42ac0451dc921462a48e8889c31c6c27048498aae487a414c7c72ec5208eb2f8d9090331d34bab4817807a238a3bbc6271e751aae31586aa836f06dcc1646bf8f8e6042347c93d028919be01d97f88c270e74bcf4611847e512a306c7bf2a15181e11c977a8bff1624ba645a184ca53ea2cec03d2f79166e11c948a86e315241b844e18c0a5dca26fc5552e41136e35d9720895f098caf544a78d6a5efa247c4f909c1110e38d956c87f716e43c643f9828a0c041828a2e87ef272cb3e830913ba199483743eb87ee163c1f543f7932216044ca43eb8b1229521f3c977145609144b443bb84360f9a1a4c26b04ce24821a0c21d11c10c663a2824b079e16fc0d294cd0b1e2364a41886d0fde0d041bb425d8c02099c3048776832708ec3474145938209a40a2895503260f045054193828a1ab41cb83fb130a0e9c4f381a504ba27fc2c788a7016a064cb29425d8952051210bd17909d245ca0c9c82307d505161fb8a0b077627b41fd8985073e08f413583f928c621fc41081930672050410b89e7028a27ec2c489d4842f0eec4f6839f047a06940e980b52f25064e50583fb130a0fe450283a713ce0eec4f6823d28c621e44369567034a21fc410887d102a22041cf87c5079624bc135825d04ce0cdc1f5814113fe074c24e89f312c6171435d957f0e1e0d544f1831902da0d240c98217233600dc04b43fb84d65b121fcc3bb13da09ac133896306be24844f143f787820fe21ddc9c107ee282c1dd83f984d21ad417543f787f227041d983f713ce1d144e0844304d20fec175940112821a1c4ff941f0d5a2812221c397082709ac19943fb84d261121fcd83113090fde135826907460e3410c988b071d0fd62d5855b0a350fae11f858f11ca532a0a2c1bd02890f7e11c95670b1e21c45508849031641120b4c7a70f3e0e8c0b483908793102c45588bf09221e5cb5443bd8a1e4d221d8c645056e50c21b3c53106f10d2e2ab982e8543152c521429fabae04549da806300c24d6a128d455125209441d8427980960232103c01d0ea61d5cc1f41dd89ea137c975419b89e213bc26d92f082e3161c2c8858d1b01051613582690eb20e52016c917152500a661e8b8118525c8c6204025804a410421792c4804b10a42139048803b007401481710d9e287c255829f003b21a449b820702e21afc22181450c2200b401285ff0c1a181c00e89d7079224fcc18855b00fa260c04589d102ca052c7f24171833624dc0b889c5061200a20cdc171005223b449f417190d20a7c49b817100520c2425089f482e31afc0148145200a0e5c1ec86cf0d7605c40cd97c50582194cb9080db29ed066e01487c30d7e051403a977729e505c60ee8028811f1f0c5264089885e49f2014c0290112066c9ba82ba811305141fa80892516023c0b8913f07ea05141fd928107f249fc1fb927d07d6104c8de4171805219944b8808f1492156c52f8089028a0fd42898161250a266452c858f0b42298a047c3f5005205141fd808925024a2c33284d9157a5f54272802d003a25f40b2817114be4d2c2ce98068113051401683f5003a0fec044808f09b22af49b895e110a105c60cd8a19028a1afcba9408f805219940cd8a1912e2051435f83f707f20fec524988d0ab6294452f897d0e3205c4122808f251a4a6494794ad0dd6189c46288bf0e12206446c8909032e175445a8a6c811f066c014866514326234528817112e225f42ad8a5f028a1afc214973f2e16298c4b08206811300a4332819b143225c40a286bf062e0224524988d0ab6294452f897d0e320d2c12288651186205ca56842906cd0226014866512e21cb40a286bf07ea0fdc1fd84d92faa4dc4044934b0a82297c4be81672e6902261fd83f9033600b4308832f0d4e0c5c50c81450d7e2944c03871902e2519a014c025003a023c0cd859b077a00a404480250c0e0a2c2ff82a081130094303828b04f202244a242798fa2051435f9537040e0c044f284af14021f1cb8f83de811305144a18279011240421b3c1450d7e53d2014c3bd033600a418189e48053166c00e80250202023435f8367077a066c303828b028a17fc01483f507ee0fe46cf9011205e3684818903304f2109c81d86670db61b74b9d8695207a189c186938b040e407c29c87d6877b166c0cd89bb13520ef449d81450d7e25740b694ff0482205446e848f136e4d2c25189b30cde4f22247c1450d7e173cba0970b0baa26f4103857d27fe57444da897e877b269c25786bf003a0094047836712ba05b425389af01e61b042e283cf028a26dca9d82452e9e5d0440888152e1626cc4de87ef11ba081c2ab83bd033e17544d8848f12a5166e2cd84ad12fa02044dd459b8b36)))) (q (q (ReplayFast.packedGroup 6 0x2840a881fb02463d1c2858f2f0dd6136473686290e122424488890b10b220f49ef812906623c5440b88472c9637d2094cef5045e1ec41ab8ee1076258a40944151945a07ec05081231e8e142c79786eb1dea13646d48e6d006e18a415495a0824702840a880492016048c74c89f50c4e290c0fd84d91cb21c2431e826113ea189c1f78909121e20bc44689f90eee3a4c23e8dd882a3048c52184291b29048e0fd84d90c56370c15180a1145a07ec788850b1e021bac26c89191cc9028652181fb0afa147cafe80a102a209f402181231e223b74376873b11c637a423e8f0c824709f4021822f0f6257f41ab83b103f613640bf8eed1d860cfc09184010c563a62091c1230b961724442938310b2158c18e828f0dca603426b417f945a07ec26c85cb0b92189c9d8888b11de05fc08e84d70dca1c220bfc1fb09b24ec444588ef111e203c31380430a86171c2de85c90b9a122c0a9817f030a07340e281cf0e121c3437486e70ed21dac0ce8f9d19ca286c6a9427dabfa07ec26c8e531c52189cae697151c3d054605081fb0afa147c52181510852363a0a8c8c92bfa054409184291b3905460a8827c88df061c6e7427d83f613646ce8eed030e122a0a8c1fb09b20544053c6ed014d05462148dce814f189c23740a1845e1ec40fd857d0a3e57f41ab8a4307de13642e485cd1dea38cc7a38ee104ca048c3768a4504fa36a402c81871fc605441b68809101a1f6c4878095124a3d04c158f29013a02846fa80a71d9509f60918ef514860ec4752863d00be0cfcb27885b10820a6413e4a459c6601047364a439cfe39cc73f8f2303f613643158dc31cfe3bdc0fd857d045e172c3d885c9051e0a4c1548ea71b5a0ec40328357284257ba520c33f025128fe3328a3d895a024251cc477023528c606c80e32de128b63d187b10e6928a61528772944b28946dd84291e65289621684251b5128866e7876b1b91287e3228666943b11dc0fc4a198b9617345e78bdc94234f0422e4a0d8c065282505ce7f085239ca504d5b7276e3622423c771108e2c844f14a058b022e12500c03d204d27fea81800f310127f6314961e93c73ca42948eca8fbb07ec3ee8e4f2c1214547c98fa10a4a27f422f96388fbb07ec1f7825f0f461eac2be87850b9617242e6862513c614542848e531c4639043b5863d0dd61f74c1c8d768fbb39042b08e3d0a521f7471349e38f461eac2be878513c6394c7d396091f3214944fe856108be3e0a4fec5c70b9617246b9855516c1278e1f785c90b9a1dac4fe8eb31c8618f4b048f850dd627fcc1c89e30a523b443eec66d0fb927fe2e585c91aee117c4f149fd8b8e172c4fe8d7b0aaa2d9a4fec5c70b9a15244fdc40b1ab527d637586ed13ea39f24fcc66b0cda39e42948e5c93ef1bb447149f5abfa39824f9c83d126127c65428a7f0b022a0230ec61d00861002100c0db04011e2e00a985483f71e8c3d5857d03f61e2c3c249e9ac92387a0fdc1fb13e227a49de49f18b8e17240b889f10afe16145f349f18b92171c0b88be30b162f7a3c5c9f113ee27ccadf89f509fe1e2a4face5309fa27d24fbc4e509c627d623a8f4693e73e6427d84751e5d27c60fd89e9277a1ad45cb81fb13d24ef435a85c913e2160c64949f183f627a49de85c70d6a32524f4c1fb0b8e17244f493f117a527a62e385c90b1e16246b3478b93d21e2a4f6c5cb0b92047409284d11f3127a672984e509f63904b0c8e328f1713c472141fb83f6171c3c589e913da16141df83c3195127b64f481fb0b8e17241df8ca093d31e2c0fd85c9077e0f0c4f2478b83f617243c583bf19251e2e0fd878b13d20efc64c49e9878607ea3c5c1fb0b8e16041df8c9483f715f411082290b9207f4071878b03f627944f3cc990b02324a4f2c58b0afe32920fdc2290afa08840fe80e303f6171c2e585c91936328425a8c9483f71e2c2be8221045207ecadf81fd01c6171c78b89e508ca11f4b1c8771195127962e385c919411e2e2be8221045207f43d587a30f15278e7b585611f09278637586ed1e5e57f477040d38e3a1c6c3d780d32af9275e2da944493ab16c4ab043bb8e325cba0b4c1690d960d5c3ce83ba93a31a64352861493971ad4c0d49c78d3a1abc4bf49c5860e0c3460249c185c207b4049490d830e3b7a471c62709f61dacb05890c8d1f238c0a2830311c60a3c34748e391c6008c133801b1e99238e4cf84130766238c0a249498e9a5b4249cc71f0e69069e2c481a691c72704b3b830112911a3e49c81450d1e0c0447149c1828a0c0cb3b49bd884a43c24ddc62d0d6d26de0379666936b06f43ac83a72f1d26ce12780d90b6e26c64c381f8935f02c434182da90f703f4017433587520cd20d3c1a7289221ecb4449ad80ce09e218ac107006e0c54c0b49a98c1219143218073005d269e0b68a4c934b1b04af849a39a56332467c8e891a75266ea58840b296a32d24ccd69f0dc5265e3a1858111d2236482249958a1a50aa4a7c645129d191e3239828803b0074b1045e9803a17a24c9c01d270d264600e8eb690af007442b498b803a619a0ddc01d0375261e00e94f8930b0074b0e465b803a196a330c01d0cc1260e00e945e92ff0074c19497d803a52da4bcc01d307d034e00e80d292ef0074aac4973803a57d24b8c01d16d925b600e94c292cf0074a7e4963803a) (ReplayFast.packedGroup 6 0x216e2da9584909700cc6da413f82e604fa423c0fb01ea12c23aad3a72ea1116e22d875530da126a0b4c321074605a2407c62d3031202615282a7210d1fce036806904691fa6b6684d28fcb077c11a47df8fbe1f948c184fb22b51f9627184e522c91f7ebd8918e8fbb02b411a47b98e421cca3d8c745073a54823d5c62504dd028605089b68c8f0284323429f81420a7a3d1c0a12c791e3e05096bc8ef30284b88473b81425702388c0a10ef11bce050884a8d2b0284778466f81425eca052c0a10149190605086f28b9b02845d545cb81424d822e4c0a13085171e05096628b7b028432045298142539a288c0a10fe504de0508136896f02844a6446f81424f52235c0a126b50ffe05087e487e70284a1643eb814225121d8c0a10fd10c76050869484fb02843c7426581421ee211ac0a1046908be05086f3239d08a64bf8734844346dc19f91a2830b003c00280bc82a71f4c2ac985682471dacbf1869281e300f401d911a814357dc09180f1145a08a40a981852b5202846e084611cf106160c2822f0442048cad48dd88443048ca438220845f06140918e131c9e3f14110950f2761088609195a9013a00fc0508dc10b8e173405e8101096211e436790831d2503c651680f1045206142e685cb2852048c1ff82211eca140471b422189b2048c1fe83ed01e208bc2e587b10b9217341108f11287e386472989ed2bfa50bc2688eed06ae182c0138265076211747618f830c7a017c14c833f013a1f7a110c4d902460fb4078822f0b961ec42e485cd0a0213a47168dd31c820884afe942f09a209941ab860b023a009c1d8845d1c4638f402f833f013a2172119c4b70e2214b20a8c39f2905048e0a8812284530284b188dc0824739b40c28df51e8e02846e085c70b9a18a409184b108c211e43678f291e8251bc0fdd3e32711048e0c28df5007a3d1c31481230202571c9e741c5ab8e4efa0bfd46f007a571a094c6050bfa199a091c09d0136278a078c7a30f621cd40508dc10b8e172c07885110ab903c60788dcf025202846e08da90246589c6db81c51265048e0788da90252373c31481fb014237042e385cb1b1e157411485071b6e1bac3848911107a0a8c49840f1825207ec0508dc10f461ec401b82a902fe03c426c85110a0e1ccc73f81230c5208ccad040f181e205fa119c9e10dd610a47a74129846636540948e82846736540508dc10466144407842339cda282cafb42298a02373a0bfc17f2bed08862e585c92c7504a60508dc1085a11cc09441fb846608bc3d1822104521ec46d081fb1e0610b439c8e7f1ded07ee2e385cb0aba02846e087a30f6228b428887331dea39fc2148ef6838b373c6db84e91b510616050847b1b8105fe0a88e7f144a04a47a84153814211e46e04151814211cc6e04129abee39fc6d684331e45048e6e78f4708523d92050d5f7014211d40918a2d03f6028428a81510252054c6e44129825228b40fd80a10a2a048c0a881c5030a05fc18e827d08be38f218ec1290dd607ec09184d91b6614a44948d9884fb061c22f8efc838b3c442378e52830b05440918a2d03f6028428a8a2102a61dac78881871ca5054e72781871e19054651681fb01421e8c3d5857d0f0a088428a85c70452172450e8af4825328b40fd80a10a2a048c2848e7f0afa1eac3d185cb0b9a3d3c7208f011b6e061c09481510f0a2d542058b66825328b40fd80a10a2a14247208f01024636dc0c38f99044215f42e382290b921d743b58af51b2e3e4a091ca2d03f6028428481851cfa0614091812902fe054a0c2c1fb145a0284202900b0a12145473f84d9030a3bdc7b28e371e9e3a9c02081230526590a0c2c1fb0142101480581c502a209f40918185025109f60208a2d03f6028428484d91e023e647578f930c520a4c3b5936d107223bc38641c583f60284202900b02a21f720c2c17f01421e8c3d5857d0d0e1e140c28f832ca211ac33694951c31061609281fb09b2171c2e686eb275e249448488b5310212f42c189fa82ff28b40fd80a10f461eac2be86870f0a145473f85cb0b9217342b08d571aee102c7b28e370dd629b445d892482a71e8c3d5857d02521a1c3c28123145a07ec05085151cfe15f411082291ce639e423581f913d22862094c0a108ea04a20a8c475014104a60918a2d03f6028428a84d91f8a393c3758e930c524ebcbe881cd1212384c45a846b14da3dea091c1290ed6048c05084751d2504a674c812383f6028426c81510246189431481291c323f140928041039a11a40a98f8302fe20220a8c477014104a651681fb0142145423a8e4e824715f41148a2d03f6028428a822103f21d7403a822f0b8e1ec42e485cd15ea048c15b894706b212c40fd80a1145a14541fe85430ca61364080847508be10fc44c889d115622fc46f81291ca638647c1812502a205fe9ce88b510bd04a651681fb014214242a185c70b9617242e687690ed621a4b1c8d731336354a091ca2d0b8e07ec05085c90afa08a428a822103f20fac12f8405045e1ec4048980d2bbe04041ac8123066e0cec197836d074e0e8c1be847502fe04a43348979040905fe0fd84d9121257ec0a8c8090ff228b40fd80a10a2a1364729866f1c3104a673f939b0252386476d82cd1f8904a61f986eb0ed620bc7af863d1d79048e0fd80a1080618144c640a1945a)) (q (ReplayFast.packedGroup 6 0x9b217ec03b010a0a3c08081412b0a136404e80bd0ffe20ec13682fd066e155c1a28347127a02b411a80091d2a39bc73d8e8f09763a121a3c11d0272202c11a81cd1d090d1609a817c85fb050428d41c9813205040258f8b049a11d417983a705f6072425842fb8ece0cda126d04b00c6022a0e4c14107ea56120e3ce2104d904ae1d9987682472adc1808acc82131eb42bc40ef8c525a1204cd585283a226414782b7013203bc23b847308ea117c084914322361d84846410989b2145428792b32532473495e90d725564a8c95b85252b6e15844f0883281df026444c82b7051e5614a0e845f01de136423b847308ea04248cd91bf2236471c8e582610c7a143c42e91c28213048c84681092299048e31484d90a2a143c09192a92562435495a92970dd61584292803d09723ae49b6412384be042485b90cb219e0f7486941098cd600f4adb847f106620ec41b93830ffe4f7c093891f06164a4c7f0922c81df13640778109251a4704914914308ee11d4314805f0c7a145428790cd25424a7494d803d2b6e14943758eff106620ec41b88b50ffe4f7c126410988be4a7a077c51708ce450a04cc47501320724ac280ef0a2e145444c82b7051e1364a0e810902464c949a883bd26ae11dc2928561222e278c01e809d26da42f441941238a1e145c335812326224c7c23b8a0921e9048e28785170a2a1eac419812b007a048a095c4d9025611dc88691050a4a15844f0412b88ee444a091c6250cd61eac41b93df0d2620ec3ff8833273a4e0c0d4809d10be540c060830b0b123f84920410988ea02640e4958501de143c28b851511320adc14784d9283a18a409182fb007a02749b68833107620dc9cd93830ffe4f7c06080bd04760404084866b08fe21dc4799495123e1b3c18584b12cf23f841f4951724662b8c8e84109813a00f4314936d10761ffc0608833273a612c41c88ef270602d41f88109038e12f491f8f8f00be3f842b18a0111da1c3441682fd068e0d14374876902561e6a25ec62926da3f1c41c42fb8c5209bc41988b5097a11dc084910b2206158417d44bd906e4f7c419862907e2097c33586930ed611dc85d91010c7a58b2091c12308ee18a4879899b21dd048e314803d26da20e447787090e1a1bac986876b261d02660e480992b0a03bc287851711320a3c22f958509b211d409184770c5243e487d90f70ed61eacac697d0824718a401e936d204e20e441b86eb11de4f7c994812326550bee3758525097104269a191110dd6280204cd58501de145ca0e81090132117c99d410988be4c2204cd58501de143c04c845f26590266ac280ef0a2a026422f93348133072412f8899056e0a3c2928475097a189422f923d1efa017c31e847721fa00f4adb8eff106620e417e82fb11224e0c04c84170ac60d1408444bd88be4cf20e4c1c9097a117c90344bdab0a03bc28b81c9097a117c90044bda83a072425e845f23dd12f6ac280ef0a1e072425e845f23f912f6ac280ef0a2a072425e845f23fd12f6ac284d91132072423b82b7051e149423a845f0dd6467c85492052c6a2424487890b270622d43ff93df1fc2093625e824d1275072623b81c8897709841eec63d10b90726ac280ef0a1e145c44c82b709b250740e483dd215e427c85590a704c218f442e847521650f7607781c92b0a143c28b851511320adc14784d9283a11d41ee84bb23f247c433586eb2c6a4e7c6c444bb897648340c7c66b031d12ee37584bb242a468c33586211ff912ee37585610a4a278ca2684b887bb0fc490891f52416469490d85250dd6098431e866b0c4220bc41885f711921fe442088b91fc2093425e41c9ab0a143c28b851511320adc14784d9283a47ec90e920f216a46ac90b85610a4a278c23a90b5013a488ca8189e107b903be44c82b7051e5614a0e847708e611d422f80ef224a447c89481c922550f7645488a50ff223d43f888b927123f8425d824d861606120e4c66b09b2063e3b5891f0c4222ea077c4d901de45d48bb90930c4a56dc41c883711de4f7c8bc876b0e150426459818f021207242e883dd049903be26c80ef213a1d864f4809d007a4db4419883b106e4e0c9ce87ff27be263406091950cd64e24a818693061616244fa40ef87e218a41378833107620e441b9383273a22d43ff88ef27be27b401e809d309626340608103021227e48c6916f226239240e3805f0ac620b41a2833f104e04ac2b086eb2fa212e422387690ec203ba4fcc66b2712247c18589f5a2d63f8489749eda132585484d49e98c4a18a48ca49e38ac217ac2f68d89272a12e24f0d39d116a540c00784ba936f00f4ad2898c93371dac6ed826e931b00f4093494d8e3e5dc24a2c66b08fd076e33581da92674714148922a92530c3c1828ccc9233573c70487f8901700ec40580be9223332c69683711a79239e2a68d7a913f19fc22e45718ae2227a44cc8990121238e4c58578919319ac1f886210dd64e4c9c448bf8c421dac49d88bb9d3a1c32117c98b045d228e1ea820704c922762a6855519be310c1808d3a913354e4256862f0cce180c08c847508ee446408c801f30120bb416f83d5070611ba42fc09d02fd2176310866b07e2158437588e70bee228c45c89fe8d8f42848e381cd223506e60dc81b5005d023631786c70096117c250849b01fa0232363c6c70a55) (q (ReplayFast.packedGroup 6 0x1f8a196c2d1065a0e42739c93f0a7936663628d989cdf021c49e893f026e1502736c0ad05bd3816a238ac7289e1f7a039c93f0a6201ca6fdc2a52431260e2e78e051bf61efcb9f971f2fe523b6332906f130623b2732c3172acd398608c811104693976192892095c72b8c13245e98fa217a2306c39d0c1939667298fff0536466a729c291054a0a8c8084e4f8522398a724d1bd0522489a721c0c501a200ba4fdd1d52b524b024c4c9fb0eda5cea499c989126539062a19525193538f681b82a52389326eaa08c9b163938de0b6970c96270d8c1ae8b129c675d942a78553163938b61ce8c7498fb0e6463e4db78cc236da64dd5410a9a326a714c15702ba00ba47dc8fb107d071601e81c48373261c0dc4bed809260340b24afd97e22bf41af8bec9307260c38e919c87e700241f94e2798c631c464d8e89191925ae1f8896a9c4716146504e218512007c2bb4e1f882607f40ff8049130d38660dd85748213089c0844b81aaaa2e0270ac22301662502709c4d304a10e2e1c58139065d0d6e1eb8941005e08d409c835a9c1f286411a4e0998620d8467e4e059a5e33f469f8851199937fe3df94389bf72cd45a54d818b8e3602307cccd174e33243078b2496bf2d645ad858116bd37de5858c2d06be30526facc2906be3042623cc47161e152c6284de984fa0592418c46f1061376e2c6858b17153766021908a8ca31c9c3284be3806e55ca2bfc57f17c5374e13e81370a390e561e38321072906e60dc83c688bb02bc0dd845c921b00d44864dcf8d020b626e4c3d70c2a1ca429481a28fe302843f882349b872104c1e85cc9b832ba45be93fb170d36ee29884d69b6f1f2c3c34db58df20cca193c327127936ce26c895a950309045404dada7720ae26d4c1a50c213686aa18b0a9b3b0cc4bf3448b8a02122a089c4770225366634286149b2f363c15c46b78c5a1ada6cac6270c565bec9114d9189e6463a6c7c6450b9536367ea94b921d9185e0c386169b070c841e3422f845e09926c0c0f512a12f866c1858f0b022f826bdd16f08523fda6bbc7530eae215a58bc64320510ec61ea826507622c5a5e2c15b005d0626956818920710bee3d983d5045a150428582fa822702d49dc81132c8e3d6a089c0472aa64ee4089473192fe1cc25a1c58f17892cd659a8b47164a21445a14d57869e0cda35bc78f0d6d340e32687330e420a32652c7592d9d286600f8a1899334f2c1bc4c418c82509a4ccc7d113312f7610f823102352f4e1578299202d1e0e12781f88efb1df43c14b5596aa3f4421a97a2979f1c848ce4bbd8f9217225d5c05127092e9623c82589517299c1af8a8a972f0d7c60c4b6d87e60a2a3b0c62b0ec12d8654990a496ab4374873842f1f9d2c6e27e87de958f1f7c2809446957f2b1c538835f157d19d633a8b178ea61852571cf250e4e18524dec9bd21ba10ac87349bd886226f2566cacd23be10ac8f44acd886210948fb4a93a14e109c8584a858a02443253fc07d169529b6320851e94c743d487584291fb9298627585012209297e09b942694b74604274919494b3423c84e84e921291e0e3c1826494af16d42424a559a6a2d741af8d0294a7294c27e84ff2515294e9428501256d294627d9148949f140427f92f289e713dc27c84f325fd293652691611fea10a48b64a4d949a10d42138fea949b3fa42179156949745ac8af84291fe529268a492b709da4a9a394c7290e4a1852523c98b148b06ec2bc4a438c160cba33fc67f04c9044e089846f2cd128b6a348868944b461c97b4a2188f6147a50ed1bd2392109c8df4a1b8cf2185250cc02702f9282e13e83369413264417d47818ef61e0413249ff8df21d6a4fdd02d24e610a493a49f99f96432421490ca93eb5ebcbca49eda05a49cc21992768d1b02ac07f4537883a5a5c29b868d0469278e49e895501652786990899ba9c24164213906692ef1f44417c97f0e650096012882f257d2576b4d9698923f44dc0c39246921322cc3d3919c91db5a7cabe48c9905a1ada45dc277001214a41a8878f0c2922ce3e4878690b7155c1bc48418f4e1e74399483182fa08d2417d2cd086a410a196c32d0c2920b64bf83ea90170ca419947f18a6e10723d5c04b29b91e6e24f841a8ed30b144ab476189fa370a385c6dd2de117de0339668839304c4017409988ee22642fb9549010a197423a81c901320504ac2804b066e0cec13589b30e160f1c1be8327065225b44aa802f10ae1164059470b8c5e216c3e486e992861e12349c085066e09ac4ae8977127a04d4abc823510ae1eb434245f7913219940e484b10ba30fa4b7845779316227a2b9c3d5064e0294017452596262c4458b8e89163512f649f8540897706ec2bb44b9844e087c0fc446785a21a121dec98b0ae5072623b81c8868b0cf42b141c98392199444c41c988be11d417983a7114e0bb47c580990282012c0e482fb066e412c192894111320bf616988568393072423a88a705da3e2c04c81412b0a1364a0e84731132044408c83370a360f741a2904b046a0bf41de8dfa868b021409a893d05a60d141fac32510ad0d162ab834487bb02b44ae43bd801238547078dff1c0a12ec6fb42fdab0a0bf401d8085051e04040a084d9066e146c2ab8345077a24f44ae811d046a202c0e68f6c877b025405680bd046a1ffc73a83479076) (ReplayFast.packedGroup 6 0x2b342d24dc18a9a3a2267ac30f2f95336623c851e8b4706cc2d18782947b28f49f24c458d020bb260fc6d325ed0ebe35a82ed05e60ebcae14a1dad6a287475e467f935e0e94ae1467b8cf619fa49ac4ff12692db62e48b6c97830fac3c08412972f04c4bd049598faa256259ec3d70e421e3a51eca3d250e109494a4b0798360c245fd4a3d885610c493e4a37808a2f0250ed6b5231613f49aa49f786c60d7459e47e78fce5b624d5c9ab2b8524ae50e8ec3061e6052388d7af0e2100a66ec8029147a33620a6c03f13ed00a60488cf5005228f403a814d040a54c417982ed2f2e0e5c1d382c31256449c51b8539095637dcb6c98150fce393a51bc54309562c1c6e08c2d141b393c618492b947a60340a68e37040914e65cb8e08829b00a4a9a809119ea150c51e83d70e4224ac0248ed12a620bcc1768a37072e0b0c506817b183e14e47e684ab0942180c1328d5711d65ed40d187bb224e2f5c18b8c45029a6052768ca3d0409029e28080a69d970e1c75cd605065d393e4398c1a9c6f0194a1894210c0a5c02622cc45186e313c1b88c06941b412c5068f569beb0f044844b138e42254a57ecb1315f933d667a8dd9aa9202426c1d6d9065a1f9cb8d4cf5947a1cdc66cc5fb2a6a00a460f45fb8c0617ec3334c3987660bca589cb1318d60d8458a4c278676360c19b4c1faa7e081260ec53904c9303e66c91a697db00fc6ec4bc1807a01048474b3580ce5a4a50eced11791260e3d787a90dfa1f62488c5ab0a4123fe27193408fcf0c24363cbf906be2bfa014c4751dca0244c01802905d219e4a9a82df2c1a603419d8333070e046425b40299dca38bcc0680910d0e28f41df83a7078200a431686670c8a181423c84ab0d8e2fb4bda86bf2e020cdcb6694270aba36645e091a68d8f28f477283c11c5e0244014862d0d0e0a741df83a70cce12acbda86bf11d611e425081190e3a194c1cb980d2a6a600c36398150fce150c2ab8edd17ae5c3c30686bb18711f9eaff85210282012425b88ff033e18442c78c4718722c3c26d8c528d8f136451e8ee5078238bc1718091005218b4295829d077e0e9c33384ab2f6a1afc475847908c6128408881190e3a181430186450ca60e5c080980d2a6a600c03a8c111222150c3978557063a176ca0188dd113610fcad486c7065e20c4b808571284201544c18299213e46948cb919f2332468401f809b0fcd1b1e1cb835906aa393c0b3833100621b1c14c909f235646948cb96330eed1b1e80294bd0d8e2bba488c521126601242a4855511fe393c59a8301165500a677283c1074e0efc717829d01221a1c51e8029224e6054250847909565ed4475891117da469c2a7858d2a8e1574b6683370ece3812488d7b50d7e605439b85430aae3072196cb05181e0d7c6134029947a3b94048829d1c5e0b8cac095df00921c84018958307820e9c1df839702026034a9a868700ea0cdc39b8733069e150c3dd85e11cc25ed4475819f037e128423184790abe2444014832d302a3b748d3904702965fa2488d7b509b20d2c4888a1d302a307676e8bd70c1a30261c78c3097af307c60e837117f5287615882a3236642c490195cf27463ac2488ca1d200a56a448890c9248e4a1c32a859c960f401460a8c511c6e2c2a1c7c30918110e361c796ff071900a61df80292f6a15542a78cd9160d260e80289829217561c05e87fb12152cde6fa8b3719ea0d845a246318c62101a5e0ccd91d963812196cecb0659183e17182b4805300a4bda86bf072e0e9c30798150b1a53c443a8b028c1f00a4bda86bf1d9621d430783051d7100a666c8028838b02740e24bb997722f5c1cd8bc09dcb28f4048811922313b7e76f8b749dc3579c9eb4edf97e62fdc3068bee9dbb2e246298c4f0c1a308a76dc4d70a313b2e66c8edb060a0c3c7658ba69db73ae476883010b2233aa768d81506022eb2765ccd9060a16446664ec3b02a0c145d34ebda60613fc97d4eb9969a2f246a58d1b1d6f08e40a585910c250fcea0183f29257577c4954e4f8e5225f2709c0192869366626c8e1297c324149c88eb0949f173c5f048a38fa2228a486c4ed121927d62a4947a82ab0a940aa497189f2293a3b4c4ad13e91d4e36c87688e571cac4b8438f8ea60e3a608cc111c9d274611f93a888b71b2422d408d811a0262424c6a313a10e2e37c838a82eb05d442441b78ea206da351c4ad0d1d1a5e3518697095a1a3c30a43f384ee0fca0aac03702a936461f8940898530e74a8b4953af1a254a196c2a3056248620dac1b506592ac62778ab089e730a4279961098534bcc97c84ff22b93006256868f1b312ac627a8d90951f2ac46148a8f060e3002759c3572f1a2502757c2ed1d4a0b7a753c4e716364bc24d2c85311562694a7482c308821a12752c2ed06fa0bca74cc03d2b7526562bd899511c525f6bc6897c9d2710b493e4e83a50a4a4c21490389cff0f04459439385a60bb2196c413065a0e4a73ec139046937d66fa8b069877049ca76938898671f444c9873498230a640044851987630cc608885118012cde1b1835d166d393e727800892ab104c4aa4e7b8fa21cca4c2c3bf130a3512612cc251cf538267048b4e972f2e5c5874c25a9120e7c1cc8c249cf72e2cc098b7c871f0ca41c74e7992da39b25eccb4b0a9a34ea57bcaf70a9a2f623f1cfcd003e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53ac34382bf07fe06a41578299056240621ffc2bf2dba06a2130c26114d10a6e14d8b1c87170e243ad429b990e0d7c6384261ac262a720e9c71d17ed06660cc904b07ae1964b6687d10e421cd42ae81732c6e248432f84ad0d1e0c8419289790d8a0ffc33d85c913161a0413081d306620f1c2db8a6c84c305dc70a80cf1e81074e0cc83d72d9a1f4439087350aba12b43478921064a25e41ff83210cca05e472986cf067605844ce41998cca194c0bc84ad03320f4c3d680091046074c1cb829b1bee1dcc12495e31e52245403e85391b961efc21e863d0dba000431383d30a720fb400482610d9e37143b58dbd08f63d842308daf210619aca3b93888537208c1e98d9f17ae39620e9c82307a6199425681d30ee61b743d683d3116614e45eb8da283a7208c3d683d3095a367c7878eef2bc6245436e8f090eda2a5403e8b0e833319947a686db0dba0a6c18e819907163d4c57e83bf03a612b434786db063a1cb445186dd05da0cdc34086f28ee72a2c54646f384b639b416f801f01561bca1c5c199095a1b6c33286dd05360c747a68f532bc60efc0e986cf0dba199414d865f095a1a3c36d86590e5a0fac18e88a302f2394c17683371ca21a048ee95c305be1dcc26c86b883a71f44256868f0a5231144bc41998cbe12b434786590db6199436e829b063a262c39683eb11463d340bc80b51ea2066429c81d3072e0efc7298df7140a2df45bb830714ed074e7a6866503321b7414d872d0cbe12b434786590db60c744c58f51016a0fac451817901c611ec47585391e9e30946fb8a050d362dec5bc833f246506667a68f51016a197c256868f0cb21b6c33286dd05360c744c5872d07d6228c3e881791ea60e5c1df975f11d6394c728838b066e05040cc81d315d22df45c387c72ad5074ebfb81d28333207c952881511b60664585438b895a1a541c58021026a127c3d14f538cca1b7414d872d095a1a3c36d831d114636d27a8c4ad0cca578a379c6b90aae1bca5bdc69b16f53d3e15782992036404c3b6901c9e9b1f5c717983112c20e8c33281790d9e394c4ce4e1584565f9470a4da39b46372c3b68dc49b6b36d47a34a6d8aae29b4a8f4f4181c2254a799cff10a0241f2542ca85212d3b46829810721c539665469005152139465468a912d4a2a523b9c7731ca1294e21492908ee7294c8de877324fd294e31180390802420c44789f323812946529913f14a2453a728d02f1f965a448194089a50e02248174c33807e39425ecc22b1c292c2e5878ae913a22c2a539c23b14e52996124823f14c92dee82288d910da28145c287ed16f52816bfb819c8d37163c50241798a862f6439b8543095a1a3c33281790d3630ca5ecc54305720a6a5a3cbd90aaa15245a3429b853655dc7f646c7865a5ba4a5a86c694cf3ca45334bd780fa3ca214dc4a9053506463128191279d1b0e1689766853712b434785e91da20a6c4fb8f3317a63964256868f0fa2194c6198e2f0d8615a439a85c91cfe1c7c29c8df70f7e11dc1fe82ed2a620b0c16888eb0bb6237446c889b10da10e424f87bf065a2f5c20594c7170539664fb84ad0d1e1f4479987350cbe17a47a089f7095a1a3c61986c30fa215a42e487350e3e182c1688e591e8f0cccaec833a9e832fdc23282ec9cb30b8424f98792d86400c72c8d8c853712b434785e905363b4636d8ed09e774a4481b842925053b463e885690b920a1a749cf091cc60c546cf479b9da23a4c817429b895a1a3c2f489f71c5e3ccc81b92b124560a6c3cd928308ee43440838a8d152240141cb8db725661db454a479b8fa210a494887350e3e1e6a799c7d11ca624e46d04f2f809a0cea794cb03060e2bfa792c0a905a61a12791c07112f93c5e81e829b24613c0631795889cb31894256868f0d9e30cc334819128dd1dce33587729c13008478049f79cb205e41f484ab2ab52076239825886d70dac40e936c8a7338244fb85388eb71a043ad4f1582c20cea786d5911e193b7e1bc86a89cb312a40bc4c01886e41325fbc7a70e3630025f7d7ab1ca5268613285bd0d9926764ce8bf313422dd45fb8bef299e27420bcc73702f208140bc8e3daa92428a0bcc6dd02f106a6c1887d712c20e8c76f417982f25524a824179a14605e425694a520f61a3c3678285200e30cc33481a8850b38f414282af1c7905e6b588e5302f2326a729ce591ca65b5a76dc60b08c2115476d4f118e520d62786d6cd083659bc32583589e070e8c3eb4da19b4215542a68c429e03007c0df87f29dfb18bc50f4ef78346506a67bc54b06c633da77ac4f509ee453a778cacd065d1c3613e97748e0f18bc50f91a88bdb1c342f68706978b058c5e24eed8fe6526a772c58915bd3b4621984252061195e23a903c850b0a8c80341798cae0a14244828702f240a2761c6bd09bd3af681c876b2079359631798189a6f144cc38457f82e2162c2bf4d218d7a330a5afcd2116bd2ac655884f29a43152c6b24bb99a422ee469b839d1a2934865dc839f07323482753d1212f9d38161e08e049cfb1c24ac386eb24b9393e26987de9c6f28dc9e74d659aca16046af4e2b9256052c60740299c5600a267bc36119ed381635a981c9bb306ec2bd435b882607bc01541ed8e420d6a0f2c1ed03ca08d267ad7eb19ea2cbc1808b4c959b04d473e47df9c0a1f7c27f8ea68b4b) (ReplayFast.packedGroup 6 0x5f5c19b5011867e3dda761c2ed1c6528ae0a28a2b12d23b0c517500ba016403c52e855512f5403e1848144a01728ac2aa89689ffb1bbc7d3814b10c13fee941895b23893fce4ad8629248e5bb48644dc1a5664a0c8e296b3228d24b61708f4681571eb41c286f9124202aa48ccc7f18b231ac6e08c828f471534a3d44dd8d720ce2207c7a309b9047e0d2823f079a1efc439858f073a59d4308892d290a103c01d811f123120b6316882c9fe3190c7fd47e989c63e1a3aac7e90ea93fbe2dc81fe9fdb4b048ea915112b5194629886509fd708642bc4fe388663f8a7ebc95b20a9105683984151fad3f8e21290649fbf5d645ba4be997d2329a506ca0d16f92fa68028c888f3f1e7c5f44d8195f65a6c1278d812d193f7628985150909255634082da82bb093c0fe815702ba255265fccbf06123462645cc872e06329a28ecc6719160c24655451b8a3611cc28e485fa422441c42f932e9fa312843244fc78fbe1774128486190c22e4a5bdcb7b1a913f1625686ee94bf14d452f438b8a520e2c1324e2d9c5a322a7d3c4ad2e2d25260e590e8913f252444f8784951b16e40fe495583e625545464fa18c4a5244adb4f9d92fe55b2323c64708413e6697d86d325f937d635a8df4960f2c1c6114f93804e5c026fdc6b5075e12126cfd305211210a49924d9789a60cda544ca89279536566cb82c090c321845cf46ef8dde325a687cd95279930f61338071005d307e98e842f26a5220e3668bc08a57220c295485190a230f23d9c7b30a812ece60f92f494234084a06904e874300e420083a1010515be4eb956e815f04ec057856f1421290e6878bb30b123422381c37d14865cda30dc61b0e05310e6cf8dfa986b443c90c935310be4cda602cc05188630547448c349f1f031c57d49358c4224d27c5c2e115f53c9611a8acd0bd13b2e23a82ec994355146504b43818e046a539c23914e527265a189c89ce73c9416982ee898b009c2628e729c1f08dc0fc88ea971b319c5c68c570c1a318a07fc0a301fd0fbe1f683ef25a5368eb2c8aee98a316fc2e185c51aa11e8e6d187a318a137ee6fd907e9a6f2964c1741b5804e06d416f45ef8bde3d1a055c2df1cda02ac7074bd9a0ee041c8834b39854e0acc7ef469f8d3e20b2563c47908c615d2558cb392fe12a2e5ec904a90bb150c55846c3825e34da2f4c0ad1d9512fe563857d1515001e3ab86c2800b18242f44003806e00cc01c90a500ea4d748588f01216a143c85586eb09b2001422f90a90a2e42bc2b084bf1172000c0038475216621742f888a50895072613581c8943709a450d4a5d8d1e12b452e4a2f8d1e12b45174a158d1e12b450a497b8d1e12b44bd49dd8d1e12b44ee49b98d1e12b44dc453780ce14da4cac98b132901ce00a807293c7021c4f149978b82265a6e1c75f1b8538861338e20945b15545164b1b8faa20ba17dc3d705f515ce135857290bb139442e48bb84d622ea18cc39906312b1e1fe8ac695170ff458d457fa80a15fc5454ca1995232842c48b9c9f0b01c415c4f65813a071a7a7cf4f0bfa50aa394c7291ec93e0e07197749efb319c553830b19552966111822b14b1071e01e81c682bf261c0fe415982be05640174f7b971a0c2c5cf4f6ba6e24a2a532cb93173e0c4c53c4725848a29920d1c6050e4a068a7b2cbd912e53d861858ac28f671e7c3d94f5fa73a111a7abc72912e53d4e5b98af9073e2d320d7c1af016519c618996e684f3019413c40118ce200420d3c4b3034d3d468c2934f09da4cfa7a7d58f03662c3a7a6c1e903c211ba3dac7b5093525e600c96a08d5725e435591ed0c3647a27a0d2c312b6475a75fc05f1d7d3cee261851c8af706ec2bd4f298d7238fc7394a05807e10044478801107a02f4ae7893114093bbe812925f0852498a75fc2f51dfd396601b80829ca313ec4ad4dcba0ba41b4213904e89af14646e584d69c2b4b1c75f92ce95cf5b8c5734ddb88fa0ba26e5d6410a41371683e84e920e1202640492210566403a6d7d05b020e43aa6d1cddb09b9367e15982a7201133a65ae8a7106262d12638c2530b62549a622c2530b622fda5ffc25317ef07f4a0c8e6c97cf16c44c74bdf8072010c7ef4bd7ac2e60ba5c3ca8d0f152e061bc93ab1d512dee6748d84961f50acac7860511c52c2e13b800895ef10cc216925a95e72bdc2aa854915e521ee07d887a900f1e844034ae9959a1a5254ec79f1fdd2a5635e86bb17fd2a360f581e304692966059893e8f13250c3c444cf8e9a133a4bcc6ab0c52187c98143f387e60a2247fc8ff14b225e20eec5590839066e0cd81dc92f360dc8f648ffa43a60d48f3419b833623fc27d897891ff066c47f92f889bb2e0461e438da74e5d441c641dda0a2077497f84dd26892a2e5f3858517bd2986231868894b313ec271920e940b02748d847b38f4e1ebc3d98ae292f3139497447558eaa1d9a4b2d34725da45fc274916092bf10840124915a0d24c8c96e842f260515ee4c5857a921b2964451ca6121c243aa3eecc59296a31fa3d1c591170d1e6e083952c8f0f007ca9f477992861e1a3adc0ab0fb9029605295148d4f32944d786a68de7186c486465ba7864342044c08912be25920bcc4a902f10ffe32d93e8853314cc3bc41998f363cea0bcc1790d5a06644cc41a9ad9a15720bcc199057e05e425695e30fa2)) (q (ReplayFast.packedGroup 6 0x28640568e610f4a08a20dbc555165102ae01482b7022a0174176811f0232602430580ab0cba198c0bf8461022224f40db82df06320f54264866e86331c6c305805d022a3abc37e417f810a021c24280b1287a149c49e8577099a12ea08fc4a100520adcb66805d01860454aa484ab02fe047c1b982ed30120b0c18c83092a62129c1d38aed166221cc5914319895a2ceca9884a7074e0c645b94373aa923e9a08fd54902fe0d7c08f8b410612315208fc35f022a12b408082ed30120b0c0da8309142e3404a9884a7074e155407986c1176a344408f8cf2836b129c1d39531195a2e8c4398cb882ff0df40bf41af80ba0454aa484ab11d606bc0da82432a622c720dad549095606bc475805d022a54c464341af8956552402e8115048a092c47595311629017608c81150052198caa484ab010a01741f388eb12ce11e42318e0f1c3e259c25683c302ae19d44f1405d8d0e00a433195490cba12ac329805d036a0dcc261970f2d4e402c2be85430232044408a80290cc619742558085010e12b42508463283a291c3078af51c3e259c33a8d37035e153c4a88b5e8ceb0b8cb11460f8f92271c39a43738d0e00a4aa48085010e12b44bd847908c6291c5b583730d6a2c7a1b9c119022a12b45b9953d072e387c7a941b58c1e01740618119022a00a433195490cba02140438075095a06d42aa867519f628bc1e7816d094211e42318d2d148e350c66580f30dee1afc5168373028226c45e446f78d6a322233ac4ad00520214043835f142a11e42318a471a160d7c34384ad07b603c4a9e86b51a2106d632995490d0e01740da865301861a1c02e860f09420d7c33a90192e1d19d62aa805c8c1f045401486630cba0adc04389210692118c5458325143513765b284a10a925b5421e44c38d7a1aec1c1c4a1164d0bee2568d3d094234b4b60840b0f2210f20dac4a11a41017601482b700ba0d2449081b50e5e2cf41fa41b580520adcb669875069204540438463036a2a2a02ec0c3022a00a433195490cba12ac04384a108c650740bf805d20160df417d41b58052198c32e84ad143619e438d956f2ed257fc2b489bb05c639e40da86f906650bee2a18b471696253469b85531436130c699405d89565524061817f08c611e4250805d05f6194c25580292a921a1c51595ff283a046408881150cc6197404384ad2ed2268c38f894d305e34dc737956f026e088c50d867913761be437884c305c6137217dc4ab00525524061817f00ba1284a0e846308f21a1c08a86630cba021c3298075095a1f1480782fb16a21aec36b8901113651ec5b1871f129a60bc69b956f0446286c33c89bb0de2130c30742fb895600a4aa480c302fe1f1402e95ff0942507423184790d0e046408881150cc61974043828f0ca601d4256835f19fe1aec36b8901102a226ca3d8d050e3e2534c178d371cde55bc0b38223143619e44dd97a90de21bdcbc382e302825fb47f6417f895a61ca02ec72d0e5e00a42559549022a044406184a108f2118ca0e805d0f1e0464331865d010a021c25686cd11060c744dd817f05f60e9c574833704fa05942ab89a306fb406c4ba42fb882619d46da417f877e387a02ec029010e089c000810900ba02cc80b817f077e5c120bfc22d05f61504713855d078205fa17dcd87202505fe26c82fb2b52268c742901b15e901761ea82272b72017425386f1056a2eec26c95a91ccd03c65a083092c1d030e250941d00520adc08a828f020205fc078809506fa42848cd91bf237a46b401f80c286fb0f741c18e99217d03c60808029051e0454078811902220df41ee83831d8a42fc926827d2dd63fcc49e81c109b200aa1c1d6ed219242dc86580450c7a3afa1bec119022200a4731919b235a09f417a8145127903c61be90a1233646fc8d680f10187573c31e805f0186576a1bec38307ba5bb41be43dd8c5218ac9454383a49a44d4b59924686fb432486b96b3211905fe0bf8269023204440148085010e0df41138987015a0f741c181bb141606fa1bec17f0ea609a4255941d00520adc08c8111010a021c164837d077e1c0c0f6802f141212f44648337157a2b3400095a91cc5232613e8bc50aba57fa381c269095a507408c8111022a00a415b8101012a009c16988c910ae0b1437c8921066e20c427086b88df3046408880290cc6197437c89d9064a0c7429d883086fb05fc164875309565074014811902220454aa48101282e0b5c04a802711920b5419b837d064a1bec4188abd09c23f121bec26910ae19f4340831d1b82390438142d5890a07cc1e38a570d710b261348119022200a415b808707aa0ea41be96e1124209f4418893d02ca0b54270885682ff1d4c1348029022a60240bf896d202e369416a885682ff343c014828f0202505c16b809502fe472c85091cd237a47048dd803f0cd60b2405e417f84de20ec41b87ff27be05fc86a96fd017905fe0bf90d7219a431c33588f291933794731817f1e111d4e23c87530002398c78796db1e0d1d4e014865d0cc612b423c8679143609a408c8115010a021c46482e302be1d4c19986fb0a521cbc28c82b48ea709a43a948c98026232280dc35f061232d280cc4db0d7a32c2690c55509be136c6904b41895a0b9a18cc4ad06be2cbc5a08b5315f203cc18c44bd8e3e12f280bc41306760ccc098893ca027) (q (ReplayFast.packedGroup 6 0x49c43c690c5020e40ac032847524c211e44ad926d09fa54a489e478d868e49bc30e86d310dd18761a3926f23720a9c3c692611262109c932864f1076223415681010f4650ec30e47a3868e49bc3c687a324c11e363c6847524e11e363c6845f24ce19ac8dc834724de0a9c23f88ae8f1b46e41a3926f054e187c9308931106e4f7c9c4842724ce510c93242ad868e49bc156902b0f1a20a4930478d868e49bc426927123721e34457c47721891e3636982a70c3e1e32426c84d08ea4982426c2ad20560d1c9378829a372019415389311076109c3ff888d24ca193ca21861d2bae22b2156c34724de46e4156883b0ffe10d4414926124ce21349388481131a4312426d1b9068e49bc15688370fdb4f7cad64347a3721fb4862803d110640ac15283470ffe22bc93087ed218a220c81581072372117c42648af8fda4314441902b020e46e4152893110761ffc456842924ca01c47f848ada18a21348dc47ed915a1fb493280710c8a10849e58ea8915b40ac441c2b7005121be23e9270905310d4414484d931a499a414c45f24c11fee02e80908fdb11dc21492608f4710d4815461da27a187427b913b084e49aca649264811b26b4046479da74a053a3c8c1cd09991e36adb847f106a17c4aee42cd813621343fd93df059a03041ce8b208ef319e4a8d97448ea71d141ce88ae8e670274b4094ed29bd1c6620989848e075bd404546f988261f2432e86630ef11bde330981e8d271b04a60466f8f0a13743a5874910ad183e05584008baf297c11a45b3aff61002264c2bb00510f1626483c50b661e3435a84c889bb21043c244cd807a562cb4344c9a7fe12ac25496f089870a3c0149550887b56aca768b2087eb557c258438389b20e0a1f3c91f20410e0ea13819a86fb259c01443438c5a1cda18cc0cd12810bf62aa882885f7004cabe96f0835f2bac03dc07b10c255240d742c98d961e746bb87b8835f29e47bd807b835e2e741648ba10f7e12b453c831905f62dd403d855510d25c7c46c8fdf171e21b417e42fb85f62e6438f894686330bec5cc871f128e06bc5ce82c917421efc43488d910da12b453c8b75061a0c6217dc1af095a29e45ce82c917421efc122816f0a96176c46c886d05f62dd403d830d2e7e0c665c98361171e0bf60b48b9100261f442e48b75130200a46f889592fce0e5caa88645062e197c4c587ed17350bee33287d105f61c3c39942fb82de06bc5ce854b05922e843df82450bb62374460849f2d522e52164c2c914f225845c9830d16ea23b453242d585aa2ef2164d3fd05910b563a4874b10ae2f3a164c4ad10c108860b7854d29fd07b601489f6836f05bc2a697dc835f06bc2548b9f06260fa45c941af895629e20bfc28902f105d60428028823f155404740c38cf62682055ca3717d9025e1228195102a23742eb90450f86314a02ec05d0942026202ec097036e047c2df80ab035e017408c8111022a00a4aa4808700ea12b425080c318b2322458a8c6b18fe0f4407987c302da21a451688d9028222ac3f794e9033e110405986928187025c0db811f0156552403a84ad0186322458a8c6b0f8605b4bbb8a2c818700a432e8663022a0174250826902fe118404b81b72a92030c16b82d502ea182c16c417585ae009cb9440c3805209a44b684a10591025e0db811f015606bc02e80c30232044408a80290cc6197415b865300ea0bb44539809094205fc230809707aa0e1491d82d1127a215c09b8318812f15f417682c32a920a3c25680971a362cfc6898ced27f215540b688dd29aa226c2059531087e345c5db86071a2a256c2ab84e102ea0cbc11040978afa0e5c1e685bf095a54c425386bf0bb22364436809717962efc5e48bb12e921d1435d834311d1025e25686bf0bb2236c95288e50b7e21cc0d2965319fa2d3c6978a33146a3ad4308803b0286025a0dbc02900ba0adc490834902220214043811903da04540db84ab015600a4aa482b72d9a2d1c08f81af00ea194c825816705f64c5446e889b0942320c58a87a318fd047e3298029056e12ac02e81af015655242508d2b169601d466483d101e6047cb668cf902da321c2508d2b0b8a04541769809058654c425383a7178e352468c81a510de531a08fcb47118a34ea055c4ab095a02ac08f81b592ea2dba08fc0ab023e12ac3298075095a06d46bc84a10a9a356420588ad19cd06d605584ab2e06030c1af80ab00ba04640888115005212ac15b8085010e0bb44538309196a06d417e81ec836b397465a40ab823e06bc02e81190222045401482b7010a021c32980750f8e02ac1a4892103da06d443488dd11360df418481b70942316c3d18c5e86fb194c03a837d095a327425087a3191d0df601482b7069204440428087023207b4490805d022a06de17682d307e906d63e38075036a0c245958549087a102c1c141b5895a1372055c11f035e030c3298075095a128405581b516762d4c5b287190a925a2a0dac7c706be340468385552d7102ae32980c3035e047c250805d022a01d418480ab262a237444d81b705da6024161837d036a27d459541b586be06d21becb2706be32c20dbc0f1162102ae255811f1936150c014805d0612051408c8111022a0bb4055885705a624f40db8373abfe374a0dbc54f036d02ae014811500ba0bb408f8543028a1284331860b0156) (ReplayFast.packedGroup 6 0x12048bc4a19851e0242240c185225602348c987e122ca256c21387df22e214c42499428863f28548ca912b0fc24594022808d2326188c0808029051e4db44ad96eb0da60c7a0c2c5dd090228548ca912b0fc24594022808d2326188c0c2865527c2121c25881010da630ea50ac7e122ca44ac50c8a15232610d421384311ff245c48c4829d05760d9c4ad8a2f88f21f7a50ac08d1ff206143f08a192256459450a9189085245c440782b906ce11e425fc4bf12b528a64a1831c943344ac15282a71455285e249969693d328643f0d12b08be45e4239918f08ea465423b909d0fc227a40ed47e18fc202347fc862f030a0a3c14a8a1f226520d618a8ff88fc328d441a912b08ea46543f095b710664e748c9861f142d1f863f08ff911f70a3c01441db813a56dc0ed866b099a16247d046558c3e22a49ce883d11ea09cc32a93888fc328d48c987e108ea46523f0c6d30c32041c019845f187645e2240c46122f111fe31188fa863f20dc2c895f8830b11fc7fc87e1213a041c0198481232a1b3c89582a513d2605c419883b10b21ffc51496ed030a02f42fa86692272025416f82db06da3a9418f81d08fc344ac23f8ff9054a12044f4803726da20dc9ef91950d9e4e2423291788903120423f8ff905661b748c944818fc2427423f8ff90902459436e843523251f86356847f1ff21b74256810705822a1a23fc7e100ce11fa3f0c7e108ff45c45178475232a00a4147912b0d9e28cc23f8a3588ee4272519c475232a19ac41ac45f22f11f8625687e12cd242723f0d12b011a464c9df88350fc25d2c519808d232644ac30f86cf2d1e44ca519c08d23260a9c8954a2fa2ca0234213919294573fe4046919281830c744fb408d80ba03048b2847708ea0264046845f213a4654243828f22f24f8489598651151030602e87fb051e0adc8959133229e2154419938312f24ee4060917100be18f42b195db067a0cfc89c81d12dc23ae2060c7fb22560adc8998855107622343ff8833273a18ac022805d00ce3ce4a0e966922f2121c84e809d27c25a0c22380c1232a161c23c918e943310d48b24a178cd602742668fa1089611cc2c4918e942b11d42199164941f1564c174a0b84621edc24d49f58e8616046ff48bb844a08740fc446ba79622ecb6643b1949e5f4a052c4650aae0b2c14f85150a26142c4fa872f0e5a0ec49fb80a508d60584b00446bab26004c24d43f38b1e3b92052c68f0596087411580a301fa02921d8c2cb08fa1a3c33286590db6197c0bc83b10dd20ef41f9821d0456028c03480a582b202921f9c2cb07e6007c036846a93eb155c16585150d1e01340b080932a2a580423e80a30c665a7c42089f50d0a191c4bb87d52de127d6347969f1082126c342897727ed1e26332872f0cba1e2435b49e58d7254521a9c17706a5278e4f18f6b256d278e4f192a709d24a124f1d37109ca4a024d6cbb9004924163e8873488e32f243388a7c823b002426c8e3f02ca3a8c08e847103a229047ca4471808a002427490111dc50b2e23d80b508ee120c000804d135a07bc165847109b213ec2718e3f1f2911c605a8477090630444ad800085973cd4004847700022154419939b008a304405a832b1f663b9c76982f5120a3db42388fad0cda3c1c165833f001e3dda4d6c477016a0cac19949a18b16256a4c2c02902f1260600482770ff6569c0bc497b80ba398458584c892eb1b4c61a494d93ca388c654494980ca569c26449478aa608424a2c03f2c5d248eb34891f80ca13220aec95d2d362bec0ae490986760174209941b1e8e51ac1678bc48d6f1cbc39686b692034bbc98284ed22c513564a49162837706ec26a48c98cda4e4c41f48c5847208f458a48af86620d52456c745047206942c8892283470c940d1486f94321d6a426c7d5141d211637596449053104c6db46f98df224223d1d46f10761ffc419939d007a19ac04e844b292a03042af962a8f1b130c3228e528cff05ec75446178552185a268c50b28550d1e314803705524db2156c1332b2e14c4268875130f2125c18e41fb8c4a07ec42a41d1855a48948dc82910f1a4984315885512b620ec3ff888d03a249c423e846308f24314456926724da133408387e909de13f40e0902b24d249ac89e827b80925f5a0e8d1b9055a48943c6926110aa20dc9ef883b111a1ffc419938327360a444ad8045068e49bc3d1846508c243149368f430fd213bc27e924524d249ac89e8269016220a43488fa10d9e17c442681d10b1a496442280bd001609ec184867f135e37ec5bd84ab15a12116156922523720a44083830b20563f844229264909b215441d87ff008a18ac14880bf29be0c2c0058efe90533bac3b8859124b202fc083902b009226447a697d68f4746e415692250f1a498442a883727be20cc9ce829112b60d1c93792672d021e8c23d926d09fa1dc42c88585227a496475881ef248a0b840d747a3a3720ab49128855106e4f7c3159267271220ec3ff8833273a4e0c14890c5115a0c549f0830b2056121c7f0941d24c91e36156922523720a4423b847508be11cc862927124ce49b430ed5b70c4a19ac04e84cd10663e849ce9532868f0ab491291b905220d1c930847508ee117c93890c524ce1b4c4a243478ca60ab421a84272056499415d829c855b46e41a3926f054e0ab4080861d0da6)))) (q (q (ReplayFast.packedGroup 6 0xb2c00483d5043e089c1e982f518ae31641b78399073606bc5468c6686df0b2c1e9832b9e363c74519870a829b1a1c08e82c30ebe0b2c177800100120f5460882f518ae05341958deb06de378a0a6c3d500120bd462b83d318b2188c01f814d0896399c1cd843c8ebf1a1c161811d0002087c11382eb1eb602d40fb81af089700241ea83d305ea3d0c62c8c5727360e6441988551ccd04763af811d07a63d6c05a8a33146a112c35683371b0e28bc66c95d4889728d47ad80b507aa0bb4ae188891eb602d45198d0f149e343c7ad80b5090a00046dc8a15148200240008855106e4f7c419939d09b20f4c48b809d0cd6133422596810382157c3ae85bb0bba57fa527cf5b016a0f4c24289170002183caea895b110a16ac7478e75273a51b4258488987aa28d47ad80b505da570c000803f00121b3c6878a4f0c1e2994444829127be3a3c9c48e7494cb256cae28e8e949f00246dc8a1503f6290671c85011efd28d67ad80b514660f4c02b86652de120fe1e98fa700120f5c19f848381e231aa08ec11d0ebd0536315803f26da20dc9ef8833273620fcb76411d94821b740008a35066204742418e951cbe05347474a4187ae0f4c1658a3315820cc408e80091cbe0cfc7314a35859628cc198800904ee0f5c1e9811d1cbe3a1473181f3067e2b040bc95ff130301242898a2a823b30441658a330002002413b83d310aa256c4198859130200b4b7882b9077e04724c0d5ff0cca2602519c05d17b904761988049023928ae4bc816494330b2c7ad483f907e0c2cb3c4a159f825acc72549fb8c8a3bda461c8c3225927a602e808a8987035c26187829377041cb4e49ad839a42024d3c4ad1619265e82a904108f6072c7e74971890e56424b1c6d3020e30ea247c03b091d257e98e842d2101250e3b686911d3a17b2247c03500863f3a0edc1db091e13fc2739340924b13cc4b8885d09fa4d3a484c4ad1ff9227e44f848490df1c7c64d45f3906620e444888ef082e17cc49242a985525662428d599001a2f8a039c01f00e50e461a48390906b188c9c444c58032131214fc2cb053d144616585108a7b1f3429e40ab87fa02aa346c23f14e517a6034868c827304e42f443ef87e20fba03cc4ad00f11f9602680e50f77079c16587e48f1b29b4290477f88be3b6a126c05d049900ae0158f2885330a646204073804601ca3bcc7bf132d057e209815e8ed35f046e24727ac9a0b02388c0db0bdd1bd62ad85e68bdf12b42f782f28cdb12b406b9531077e17ba32acf0d2a4917be03c82e88a7b1d34ba344c392ce5a6a1c8c72112c50e3e2c78383a99a1d4c43988db0d0e0b0c952988f05d90d0e61990830cda408a172cfcf1fb6420c7e9423d9fb20a948584239847208ec11e8a6e80f312ac03c42db80ba132203cc07905b60b94b1194c50e9e11e446b42e58cf20b6cadc826900f2588c3b4897f0f0101e603c834285b701e433c826905ca1acc16d8afb07063c447ab8a1f0e6d0e0e17182db30ee11e4172969b30f611d42508afb0d6a01e4134833b066604c41c78391065200743c68737101e242458b838310a10e461998f470ece181409486f50a7a14640cd841b13590e3e16d82e3066661dc23c82e52d3661ec231847509422bec35986b500f219e4134828f05820ae43229591003a238c4ec982f1b4a14640cd8bb91e8227ec57a857f2a9a15346af42db80f2095602e8736840b352c2c78bc8812f1ffc4c640798cf2025c16d8079298a5b8400f9825095602b44dd838f0ef20b0412a8204871f050403a897b0992059c14681691a061eec7d38a2d19150c9e28986b8812f11e4171951b064e00a45ee85ef012e5f3439785bd07120cca04bc5ef2a360c9c0148afb2dbe20d4a8d807905c60c9c23a85ef0d0e0e4426198770a860e3cb6c833b0f7a05043f38bfd16062df460686bd047205b42558df70bb6163cb87809711b222ac250842f2dd10e46014969b10820e4426198770a86195419d832102820e3c2558711073e24aa388cc2f1606303461687bd134d0e3e618838f18a5195693c927324f639448dd45ef80f219e4a8d832708ea00a457d82e330ee20d416f8017003e17bc2618c250052195482584890049195615a8f470aae18144af45ef8c5a287c094904b1e8d0c9e171867904d20ccc2f78329064e215c16045ef85c6546c33c826905be39b400f865515f60b0415c862d1eae17ba32ac33300ba13244bd834f0bdd0c9e13482cf064d01e635a94c50e9e01e41d588d680f301e433c86b505b602b4b8e94c480f31ad433c95b905b61954437825700f11956adc87110efe19e413487af0e4e195241ac83505c60ea4a624835aa36093c33c847917ed1f8613495712b86386232ac6af12862b8a25fc6730d99120601880e526b90f8e32a93e0863f0f8c01641db891e3d420c2c3372dc21d9a046c08d23121f848b28433086228aa046d12b030a45e43f09165011a3fe401c8a15232a10d4214919322e2190c0ed909d08f6463c18f82a9229d0c7e335862326da256c4198837273a4f7cb4087df0b0a14c422284870835076e50a9195011a20d20c2c08d1ff21f848b289e9232610a48b886432886124c899841b052a118429884be811b061484e8115011a17dc8b8408d811a464c3f0842722c9061689587e122ca28548ca8623030a463c18f8a1903b6) (ReplayFast.packedGroup 6 0x3b0214ad3e1271a20d203fce97052e0f8c7a2807f08523d8a03fc47f1c2e0a5c01b85c5052a3e049f0952d115201fcc324295852e0f8c7a284351f7e190c2198fa50926510c230841b1d823ed4298829512b6138c7cb447f88fe20cc9ce984f13e511fe14b80370c4a572a1f1c3e308ee385a1f1c29708be0c547c042978b8a373444b8e17007a0a5c080952d1f020f8c22f8f4487c7373414b805d1f7e1b4c014828f0202225c70b803d0222046404387b308fe10c47b18ed91f4a128429b42979b9a225c70b85c5052e3efc1f18f45145e11847c093e11c8e22a2517c3e31e8a225c34384851e723d8c3d98a29851e1fea1f1c8971c2e117c23988991f023ed4147861c852f225c70b83e31e8a11cc22f8fb51f021874147829704f23b021f1c8971c2e00f42e28a291f6a11841f18f809453225c70b8a2910762234a078227084e616c7b14a29912e613250cc6370b8a170c14b805f26da225420b4897912e11dc7a24897912e27ce2328f80912f17142e0866b088a22a441e88fb12611ece2e285c3084e3efc4418ec100be18f420b89f3112d07fe0ff9377286e1eca50ac6810639282e4e3919c93fb15542a48b56922f0364147802915f65a6c2e395512936394a38cc3bf0e310d7625697ef095a0d8c1ae8b3a8b9b1dac27889fc8363245c20d85cd0362500a4d6d079135a10c47f149ad935a10b42159056935b300496c491781421072069cc5d01a638bc54740d3922e051462e88712baa034c73d8c5d10e238bc4abca8f0cca575248bce2f18b921c648b83d910e212b460749298942353a493cc6d06be2c62438c8710956335a438c92719b621c448b8151175219b462e4871922e2ca4121835f19660bf446d88f118ba19b40fb8ba9197a163c438836f8d0e0dba493c917095a0f6425386ee922f552466246e98c4a3d620edc91703b65e9404646af8b5e11d4a22919d09521f342d789cb0d5e12ac34784c108ea1ba432e955a923b041c493491b9fee26b47ed491783b63d4404684e522f51abe35785af0f9a18bc26e400180023bc2444c0012cb920fe0008de88d6f000435b4831800228a20aec00102b91e260008788855b0004156482d80023d323adc0010eb5208e000882c8c8f0004323470d80021c323f9c0011b011fc60008a5e871700041c547db800236523dbc0011e491a7e000869e8f6b00045c3429980020a623c6c0010f191eb60008eec8f4b0004620478f800238223c0c0011599079600081e48cf7000433d477d80022f023b9c00116d91dc60008c1c8ebf00043c0473b800239ba399c00110611c8e00087f08e1700043be46e38002363a117c001045d1a5600087f28a6f000429b40a180020282348c0010f1d1906000873a863b000418e461380021a522ebc0010c81173600085cc8b9700042e545c78002171a2dec0010b7914a60008528826f000409b44b7800212da2c3c001123911be000846e87d700041f5427d800209f2132c00104c908d600082348a8f151c2a9854d1ac1151e5b1854716b515fe00085d68ae700040ef8e2903ce028216cc00105b105c62bf954d02e235ac2c78d6689fb163c11f94cd272e3ec2113c4fd044d14eea1382c580020b1432044f780fa36ac58f44b984565cb2225cbf129062fca21ec2431e910f5e0d78c7d1c59030e000872f01850f563a78e7e87a724a460440c1800203021b7c8db254a2364436836f1f6105462c781508733177c2f18520870f155c544436fa946531a0fbc3a703ed0cae38f977e863f5cc47fa42d9870e11bc2b942cbab861ed2164c44f093508c62839750845b13d427b808c844f13ec046421f899a24c44ad88330b0e3d7a0fbc4130e420b220e7d57b0c26246c0a0886d1cca0cda08ec9572d3d04262ab853a804f02dc3ed400988be126a000c027001209dc00082b8809f08e43918da28003000402787ab001209dc0848a0b01321322084c45f0001013e113811d045a25ea013d5ff0002117c239810907a6073c016849f00ae1ab401384a903ee00a44118a67009e1eb43d283d70a86569c25c87850aae301410f8ef91d26379210fc3d707a61dcc29c807d0d3636f20fbc4770001073e014811d839e0002027c00107a60474027802d0052073e23b8bdc809f002413b804f0575047602780010f6e1e94c43404f823a000431793810032005c027958907aa0f5c1e9866500ae1ab40a6c2ed1d720cda08ec0012b0a002413b8231043e0f4c51c82b90059009e3db87a52bd1000616580010ca6002413b84c90002194c004827707a60afc0bc8bdd0059000608e800107aa1edc3d283d707a605340e78f1b1daa570c7b982cb1c1600fc18f94c505b20b5c7dc86e30c16009c31181f72de20cbc0808fa717ba12ac7748c3b02da01d4645883f2e0d0c7e08e814d039e3b541658e0b07aa570c7b98f1b18220bcc74595e51f4613320e7c1cf059628cc004827707aa087c17995f30dba36b418f42cb816a28620e7c3d306563b1c1b784ad14660b2c518847b1c4a06bc0e78ed286df00241e980012de2474472d86dd10aa3b5c41b81fb27be3b3c34884610ee23b4a195c3d300ae0f54a62959d14660bea0fbc3d507ae0f4c6348c6b07320e6c399414d86de0534161811d00120f5410f822707a63d6c05a81f705d206bc17a8c5718b20e64195436f829a0b0c08e82cb05d2)) (q (ReplayFast.packedGroup 6 0x223c41e8903042a39da0ebc07b015e01fc0eb81e308be11cc1048141041d082603f80af00f6075c0f1847308be3dbcc2888d3121e234447c876b041238ec2878f011eea24bc30d420f9cee3dbc71d985107c6240a104c1e303ae01ec057807f04123d9cb1288b7119e61442398f6e8413117c0f1c1d71e4e01ec057807f1cd6118479b85f130a1075e03d807f015e17149f088a9107a075ca378e6a83af11cc2e293e1114a2344c288e870b8a078a03dc0af00fe171420b807b03ae17842268f3683af01ec057807f03ae11cc10484611e4d08262e28e6b03c74f8421188a883af171401f84f508c23da49f0952d052a22a4188883d12623a0203dc07f015e18843cc807b03ae078c2e28461271e3c9a0f1c07b03ae01fc05786210b8a00fca398501041211840f1856a8413171423086c283d717142e196ac83c701ec0eb85dd0412136475085310a6a083c13d804903d6078c444846f0115083e057846100fe18842e2938f102d08262e285c10b7e61bc6ad41d780f61e6420b807f015e02d479b82ad007e51cc7c481d71b7e09ec0e398411e6e01fc2df9531002632a423f848483af00fc2e284291eaa02843cd8f6e80f71e6420b84d900fe02bc05a81c70eda01ec79b82ad1e3200fca398f8902663cdc24280a11eaa075c2558209085236fa104c68f04f64ee4416899083af02847aa81d7089e125432084270e5e3eaa0ebc0a11eaa17142e085bf18a228ec6a984cb0852109c22a8dbf1f56215c014407b80fe02bc3b68543082e17142e0820f0412084c2df85dd00f62d446a985a7179a052c0eb881f102a065403e8ad3095a55246ac8d2b0612334a03dc5dd00fe02bc20b87990f6611842e085bf0942127c03d85a715be35fcc1883131a8101ee2ee876d0a8616fc3f4880500f6052c44b807d1545225e10782090426065440992a503ae01ea402c5bf16391fa62ee8e2f0eda150c26c85c50fd200fca398501112e201414a48979c763d9c449c27b0a62205e6d884291e95201601f85c5041e082410985bf013a4f84a9688a91002537c0eb881f102a0c4c5a58a7f03291fa679387a31cd51ece26c8ea08f33105c05784730b8a1136743946f10664e749f08798882f136403f80af0c4217143b584fb09ca13fc22684171e5a117c361d38f1ecd113627884fb0ed618842e28f3108be4e3c7b44417815e01fc3b5857d0c4202d42e28417089a1b0c22f856a8d87171422f95890bfa565c9c78f4a889b071c79080a10909105e3b58621089a38c4735876b007a1b0c6d39817112a105a361c5c10b7e09ec0e085970be30f8ca3744178b8a170c02c82a5082e17c4374444d88be1714226856ba71e38ea226c5c500a23c04ac485fd0c02134429a844d271e39da226c5c5007a4e3c7ba8a191d5611342178db0889b09ec032943b130e25ea057c1c700fe17142e080af1e7e113426c8e9108e63ebc27f8e4d08be3c047bc8fbb013a6174223444d838e02bc79f845f1ef211343178fbb1d224efc2b58832889b02740e380af1e7e01fc2e285c1088e229445c88d12c4a3e44c318e4d089a11cc7d7456ba73a612a057c1c700fe189c0578f9f09ea10c410a8fbb1ef210947ae8f390866371a057c07f0c4e071c2b58f5d0d863e4429880a11ef2085426c84fb1d423eba050c5310926107462880af0bc60282361c1c700fe189c27482152c4a3de445c846111161ddc7d7456b807e01fc31381c70ad63e4427485959f1a58922b5c1c7084e3eec2148dc700ba01fc31385951f5e1774283856b0a02393413d952900921b0c0f5846e8ad717042df82151ace15ac7bc4595838e01fc2e085bf0eee13ec44588d10b2a07040e6827b1c991e6622f8f6e8f270a3c49846d79f0e375a2f0c4f530bd11362e085bf3091071e23a81c6842b612c9e39682838f085403f81c71de6118c793984b0fd222a20e3c215038e01fc313803f08c61004442939d30963bec01f862708c61004442888f273a20f4c2587b31ced085623e8df311261b7410a86770cf217ec6fe8de1051e113436b88a8842b11f40e388930dba37cc10a880f051e205a10ac47d038e224c36e862d0bc237cc10a83e91f3a17142e1855b0ab234c46b18d4d0626129456a46d7907a24c46eb42159bf21b7432986870f32082410a87930b8616fc44b88a10aae35e436b8429120e362c402805d021a2b6a450c6530f32082410a87930b7e35b421486d71b16241c02e8805021a2b5a44bcdf9084a380a449c47d038e37cc6f38e0d0562205e4ad8dd68bc309a413381451bc20bd46ee41c788f211f403f85e11be63cdc27884ff09ca3cc471881c71e591fa641e8e6b0f6718a41519686838f118c793809d309622a4400884b1b4e09ec01481c1051e071c73545e189f611e470384631ede612c454883d102e3a1a23fc4d909d20ab427a8f891f3604cc2f0829887c720f446a43038ab21f4c49c42ad89f614047224297938a30b41818cc880ff3a5c03f8fc3052e373423a8f4508c63e0423e8e1730964e7444284351f7e10a47b184791f6a3b243f4843309b2089c7cb82ad1f490a5e03f8fc308ea3d1414b8e9707c63e0423c847d1f6a385cc25939d110a3b243f484ef044e3e5cc308fa487c701fc2318fc2852f3d8c03f8fc308ea3d142e285c308fa118c70b8f813096228421388931f7e18b436e894f2d5a) (q (ReplayFast.packedGroup 6 0x409457b8eee87f746149569077269a48445ec81870c4a21421a8d59106a10fde113895a87e720e42fa93d087c700dcbdd42998a123b3414c43c3878627c214cc2990f4a190447185330ae10f0e1f98ae10b062b921d0c4e509ce02321bec541093212e21adcea50c250d468fc91eb085240321a3c0a513c90c9e7ea906b200e41ec30e907686332654ae943118c4e5f62156c6712eb50a562f7801284af0d4415c42158bc6096a109d1c5255a4ac4868861d2539083e24b841a801b003475a4209801a55720ffc00d2afd07f6006951283e3003441341ef801a1fba0f5c00d104906b600688e8814716e40519840821f072475940a38786201c0d6810f01461a3c23e937308c6126c0e382bb058201c438141ad821e06b41e284b0835b028c087868f0f9607ac0d695ec83d71b741ff41e78f9219ba0f1c82d2a51075e0319528838f1a74321882282ef1bdc2e440a3b042028c087868f14162faa051c0a3078600a40bb8fef0f9627dc1e195a7066605e432288290db214a434b417787860fec31680a30786043c347802913ee04a42fd880f0b723fbc1e183c502c215743e485a903fd028e05183c302ee07c40ab833328ba235a0bbc3c30675028e1e1810f0d1e05dc112821d01be518405183c303e238a454e806912f905de1e18f2f021e1a3c0bb898706320f0c11a81e7067505de1e1810f003e05dc0a2c33b01c61f92087c0d90786093c20985b926e607f41be968c815f0fdc0a240a190ba13cc4928227230901fe2a1873680f707cc193407399323aa201cc1ef082615ca01ad5912775003603d800d006a00e42398e06807301ec01a80391ba2071c708800d00fe13fcc23845f1bf900e601a807b007238040e38e11001a01fc23985931c0d00e601c800d00f6071c01a8e1100fe11cc22f8e07308e37f201cc00d00f6071c01a8e1100fe17042df8dd70072362c239845f1c0e37f4278876b309e380c452827b11a207042cb403980f600d4006850f1e0238340e38e1108be37f4c279859115100d623b800d80f6071c03f800d006a37cc79f8e6b007220cc9fa4039a73a1194c278f26806b00d400680af038e01fc27d84e90bc23ebc7c48e8727ea20cc9ce8429309e3d540508f6e806b02bc087800d0072084c01a807f0c4e071c2328401111e20f41a380731f5e075c7b7407380fe071c1078f0a806b071c03f8e87041e3a42006c0af00f6071c03f80351be63cfc79b800d308e1194793400d806a369c0578f3700f637cc006807f09e213fc2728f311c62078c7964035801a02bc03f803500e613ec27482ad0bc236fc7c481e3aa5209ec03180610f7501ce01a80af038e01cc7d78e87008a075c10a4073806a071c03f80730086083c6e381c700fe010c107800d03c63eec4418ebb008e08247ae81eb11224052104c00d29b9078e023807f0086083c0e3842729ba3d72039c035001a01cc1048257008a078a12bc1c700fe083c2138e4d1b8e38d47ae4209838e01fc7dd8e8d008a083a039c00d006a01cc0f1c1c700fe3a4470e8d9330a254a4a1d88cd00ce395c44881eb1ce101ce0e3807f008a083c7268dc72bae220c0338ebb1eba3cac44a81ea806b01fc057807b1c0e13ec10980451bad0036057800d006a0824039825700f6071c7088d8b00ba383403f859303c6109cc2942578b8a16fc25584a101b632320f1c07b1b1601742188e0c80e701ec70381151b7d00d600680af006a01cc087c1c71e7e01fc0578f370ed617b448788d330a101ce057800d006a01ec6f98e31021e045c13e81c71e7e01fc79b876b00ea170c26c84f109ca0d6c3868f311e5a077c6a28e4330821a540398c9e806b01d403d81c700fe170c01a81e304ae136427d84e9055a381c7c4804d022e043c1ad97d7026e07bc0ef8d451c86610478c869500e61db464f4257807201fc10981d7041e08562328f6e841f189c10741e3807201fc2f0821303ae10cc2328f68806b071c726803508663e7a01ac1c700f6384403f8faf09f60134087811700ea17042e180351f225f5c28581df1a8a15fc64984cb192100d603f81c71f5e13ec01c86270b29003608080af00fe050410a8035030e078c31382ad055e122c00683a083c7085401a8187020201fc0e38f3f0c4202bc79b84ff055e21447354035842a078c0578ef3006a01fc0a082ad0c4e071c2e08401110a22d421498831e1601fc3138401111623440eb98511f123dbc7aa80a11f3508560a080af038e01fc10482ad0086084c08a8dc703ae11946d8421380fe189c03d81c71c22381c107c5b330a1078e0a080af0b8a16fc2a1885d0a42078c494420980f637cc08a8da683c7150c12b85e683af586cc2740af80f6071c03f847b08c238446f98dfd0cd6613c454939d107a221447a93b11ba21b5c03d807f09d213d47008e031bae01ec0e38e1100fe23cc6f681f31bce09ec1a38d8a80f701fc057862100f6075c01f94730802085444588d130a2078c7b384611f11078e03d81d700fe02bc31082150b82170c2df81e30412118471d850d041e3da42ee8d671ac2169c449420f807e1884200888f107a08542188f75086610946d88f4b00920174c1187931ced082601f86210802222c4689851111e20f4a378e8683c701fc057807b03ae00fc3108401111e20f4481888b11a261440f184611d0d078e01f86210802) (ReplayFast.packedGroup 6 0x652135c0f11231006627995a70c5e0cec19b826b00320e04190832906fe0c7413a980b0fb2026425885e30fb50d06a0185bc8533134cb66876680330064009831c8033569c19b831704d60cec39784f308be11cc23b862f0f52143402b865d0572262c14c83412702006430984730a563df4b7883e930620d440d7841509ee2a7c5518a6915360f7c524452b8956128401a855c8683155c1bc83410fe654dc1e34341a7ee126c1a096f08a1b1cbc279862f0096253c02e824d12f2184a279c66500ae18bc35186db0dc20c7423a8005131619843d395a708ee13c6176838b066d13be3e4886489cf2d9c2a48b70828f2bec1a540278076051c01344d7ab7a03ba25fce2903f104ee09d975c87430e849a484ff23011266010942689030104b034419849e26c21fbc9db079f05cc7c743b592561844bda4351929a279c64a4343aed214244c142e59aee0c72145cefd1ca509ce1bc82b88477011c179420f879e0f2c1e68cec840f1e3c14541fb960a2bfc5848da11d122c020c8c6250999049e103812708e644fa093c207024e11e48a64127840e049c23d908c824f1a1c093819103f6083c7f241fb824e0d0a0c8c127229610d41398fe4824f00fc31183fd040e049c36784ad0cca1b6c37084612286027461d93892106041c47a84d91fca4e7470995030abe190455e412783f63f9401f83fd040e15f421484332282451c54c846122860644a078885111e4e7440093e1090e1064080812683f70b941cb8623040e01743fd828f056e44b488d885512b61184419883b106e450c9ce87ff27be027426681fb07ee540c4c6968104761b548a384f50bfd0b961728fe506a228a434380b506a20b947f2805d076a446c498895b10664e741fb8ef5228d0fde10391db090e11849f09142876b19943eb82f32bc50d461728fe50d0e083c01442e585ca0d0e21a914a85cb0ff41da429d8066258a139c29d084e4502103c2732292446c103914b054e0d0c89f895b086a13bc2138fe5228e45041a882e509090d0e88d820722960a9c139908d229211d48a6861d07ed081e103914d08ea0d0c1da8fe4840f0d0c7f2911b04e6423418a820707ef117c8a14343a2360d0c44c913f14a256a21a1c273211a45241a8914d22360a3c30e914308be0fdc89f42e5a2360b94a2188c312b50b96a2182e484e711f423b9149229a446c89f80450902452c1a182a727c609ca240d13f040e3f94441912d05220fda1a1c6d306850ed6103911a86a311d4014828f08f2446c89f8a5112b50d0e41a84652285083e147820f227e00fc8a6914b223609cc213883722824f7c15d94432b5a450a172cb3500ce11842498a172292107432884e32289083e8a6845f08e6450c8a48029051e187488d4207a27e0a94219895b228e10a48a081918c86136455e8531041e12fa02bc05703221b3c71e419183222fd42548191040e015c5fa8029076a27dc2a18f031339081e4b080568323015c060c0c1093e0a3c0c88e2f2145064625080c189ce1f5426b80c11c5e53aa060c4d709ce1f549ee83e907ca38bc32f84ad0d1e0014367828f0052004c06694a5018227dc0d787a70dee262c1038dcf1942394ca0d949b13f638846e48499003e0cc4334855d09021364278847305ca0644800834306a106461518191207913c648d819120110c7e59c831e89af1f5426b44e7851e00a43ea84d70dba554226bd5372d7d12feaca853100421cbc3d244198962564420c446bad9a0a0423542e9877e0ba2144c289095a1a3c25f860b0bfa25da25fc4ad0d1e0a243e884bf0c0617e441744bf909212fa265d43b0575131615d943b058112fe144899889330c9432f87d10c8a1994256868f0d8a17244c58489070d0a263328029093205e432282870cca12b4014849902f21c8414487d127ba578a144c6450cca038c1df828913f6007ca4944998c5e12640b0958889331264332847708e659b4825942330622bf224cc7d10cca12b423b84bf0e42126423994233062578a25fc6590cca0a1a24cd5a70e6907d60fa81f312190d4e5588df6852f09fc1a941f1aa1207c2091c29702462a4224bc4e52bf5122e33583f126da1ba4b798832843f18ac04e821e88ff018403187b488ab285442b43958942564426440d589420e5402e84ad057214aa064c11701aa032413e802e872b12841ca4423895a2ed457c835f17910e561ca84ad0c7e12fc3248936872b036c009429581b21fca13ac47500ba11dcb4d87af0f4212b439a84732b4e2becaa4965704ea0d647e887830f520bb41ca829484eb0174256980b08ee004c13a83a705721f8c176427588ee18fc25682ef0cfa5a520f2c40b2d7610e20e9c5350ab905fe00f8f22828b1c2c0f340ff874e0ca419c40cd819a115206fc5190bae135a066c4ad093e074c332865908ee0334b00827502fd033633284ad0d1e037c0668985283603fc4a081e50289074e22a84650fa2108c39a865f08fa12b4347871b13261c840e982d11259108e23d84550db6033c23b8423147e11f40bc977d095a1a3c002865f063a262c103872d0fa21994a6d8287051227ec175838700420cc4443878d0fbe255a22ac47d133103fe03480fe889b1f440bc890500e21e9c3b94423893e564423b84ad0bee05e220cd41d02f1105e3258419098a00ba209c06109350e4e067839287ff))))) (q (q (q (ReplayFast.packedGroup 6 0xb4245c2c105721914146416382c6122c02b828f00260124026801b002a0b0415c86650c8a125c288850d02022bec7d3828d0dde322c2a886630e4218e41f5804d0036005c00a96df1c520cc416b83d723aa4b4486d97b7249d125e24b85118956143602480570582199424596f08a0715dc40d449780ae0124160866509165bc4024805705820ae43228013009a006c00a8afb051a51941ab86630e5e0c74294898b286e14aa245c497091513de3d3833106ad125e6ce8df08917012402b82c10572191400a828c88ff28948c3916309f24c12236c73700ba4ee217dc2fb00ad11a6a9f82ed0c161b2422a445388a2126a226c7c9138e0992222c91f2ce508d6088811905b61e04c02897b069e1cca0ddc1370fe206ec11a40098d1e0024258403b946e429401d911c882b1c841d383210d521b2c4fd9412865b1cdc2a1832d095a5b64255835311d64c5446c88ab0d8e102c20a871f0aae467459b84ab065a0d4c25696d911d64c5446c88ab0d8e102c20a871f0812237445e80db0052103c67a892b0fce2bec7158c0d0a8205b425985030c0d10560fd8c1306be30aa1fbc3f72095104e2aa973915460e062568c8a86df0dbc8ce94650e6d0dbe2da81e686230b94160429d8582015a13cd211220e0c54997411b84fa144449e811a84e318342c7812f86de2742096ca2b02ca04bc096897a843f0704266421380ce104a108c4b108a6126a004c87b001107a628b9588838f144c23f4197832e40dc0e38475053a00a20e3c271032e40dc0f491c52506084c4a792af038e4ac47709441084e24c4948883728864f7c41a929c838f084402b8197206e07a414782710426253c94191c508fa43442318479253a071c9564213a506065c81b81e911064abc213974b252107a60cb903705b6084c95891c5245608444998057057607a43329283008a2154419883b273a2234b7883e90962121c10f92ad06224aca10fc47b08c243449f0929c8427084402b8479255a0a3c23a928304263fea108c197206e4714108810100ba036c9578ee121a2187cb76924900f20e5410f4211832e40dc138821108ea105423c92831ff6084c9564211a38a09e494192b1032e40dc1388415126220dc9ef844d07020adc957821f2b5a08421c0c44d238a09e49418271032e40dc20a8931106e4f7c419939d1ff64ac415d846925223ce4a0e929d090e19acb4093e1088a43442c2838088d348ac8e28279250609c40cb9037082a3fec02292b10c4a097c31e8469253a122c959446984e2065c81b8415238a09e4941893110664e0c9158fe127b611944d5444d832e00a481b4415851e3b844998a3f143d09e60cb903703d20a3c13c8932870311ec956421f83d228f2109c4fb2565071e10f89711479065e8e281c72506084c958819700ea0a14498883727be20cc9ce8ffb08ca11ec0be8429253a4ab415c92910cd65a04ac88585090e1112109c47d032d071e23b81978426471486880750cb60a140cb924908ea5ee49414197832e4abc03a81c70cba05f20e3d1c5038e18a495941c780ea084c0e382e30cb6471486880332b9620ec41c87ff11de09c450d86e524ee471495987050ede2634956846d2539084e03a821302fa0a7614781e884274ac494191c521a2065c9578075062a10a494e817d25223e147f841c7a38a434403a89f7051e0ae40e392b1062a07a494e92832886294a0e3c475032e4abc03a89f70cca004c163865b051e47148688271250618ac21496ed2522071cb1192488423510c94e4197832e4ac430c843504224a0c94e8477053a43420cbc687032e4f12108c43527cd07a623b847308be084a0cbc475256105f60be84752562117c94e9037032e434418a91c482fb40dc9418429086a05f494892af0db611320cbd03708ee4a0c066817d84e210a421a929130324aba052c0a516ba0c245a240c98c4a4a22052c87119d1023e10d80370446355c371403780da526c15b828f00da08ac10d82230c8a099c01b96c92b4e5cec064808f1ffe40bc314826f014a20ec7e5888d0eee40e42898ea102f6172a047c2b7006e1914b6495a72d56099c10d822b00da0adc04780c98192046a047c1e9043601b40968665056e191401b96c92b4e150c0a08167014a27e404788f7070205f41a796f114ea07dc19983c1077e2b9c02789bb032e1644108881315864a9451343818436088c0bd87da86ff17744f1408f856e191401b96c92b4e02944fc828f0cca5cec314826f107223bc41d888d0a8605040b3837f14e22b640478ad707d257521bfc6292b4e142c2898e830eee125c94040a58cca04b4036822b0436099c026802f014a1c3473498312de107a6133821b045601b409682b70c8a00dcb6495a70202041c4fc807d009a11ec01780a903d213644f1870d0a6a3d3a0f4c267025a01b4026802f014a39a458c40a584ce04b4036804d005e00dc06780a4806f00dc15b81990cfe0de201bc2b7051e04b4036864504ce18bc0288f0130c600bc26c8517012a11dc01b81e91ffe42848e391c3020e00cc05e86eb0ff21ff49ce88ef092e58d42f591cb1b1211a48e04037a39a40fcbc290d7006e57220f4c62904de20e447787092b0e1bac92a834f1d3507860f081e9046909d62ac89d484071b4c8f541c3808a2f7a021c04300825ada086c2030416083403e810d0386) (ReplayFast.packedGroup 6 0x264bb48213063505ee5148135826a0404911810d222e4d649df883b0ffe4d44218930508be05ce4c6933c826b4d649a8843108564c143d59324821b4d440869359022a59a4033842b2649043602e966900ce4c9423b810d26a1047e02082910c7a3bfcb4282f51066494c9c183450f6d043621293048207189415540f9825612ac25680f9180e30bc5868409189e1f1c43488d9115652d42508c3681f303e420484ab185a1f0c081886911b222ac25096e881f3102408182430052122425683f90612043478696cd01f212946018da12f6a05bc297870f06b205fc1aa821b026a2d0a086c3090812040c01484ad0fce2fe40b684ab2f6a155417e811f032e401446e8141118252bc60185571c56035c1cb895c820712b467a40d1883610743028498818b1ae400d8390806b031401a9724818b00d42e88ca6806b040c0d7983119120a841738103035e015cc1896f1006a03440628390806b040c0d798310e425bc40518cab006a058419a8c7b0e8a3194644810d0496168c65181ab2ac6236443681fd05ee529a081c103154a55244ee801300ae040c5528c8905422c7c07882d519561c843e38c65047e07042aa89d111b221b4463817327960d5c02d8c9d04560dc4647849b088226bca4b8ca3194a0f1c1994173862e0c84ab38c7a82072c7c2aa80350206163c2c18cab087a328a081c103072e04346f88c88821b0f6c1504103820200d4081816d02de31cc64e8557109a5bc2081c23f00fa175446e88db11be20549528803021a06540ec810304120f446324035992e00d46f8954930620e5c5528b1f06f606ba01acc8905420f6c12587c700ae325c18885cf0026277458f835f0aa231cca2c87212cca237446c88db102a2304429886d118e4a9463296f105aa32ac26e86ff0e020bfc63d94570e8a22040d78173062e0c8cab283751c86082c17c81ff02f6067c25984ed2f5201d457d904b111200d46478371193905ee02b872113ba59941918e43049e1d1c65181b304c605ec2c385a7097d098e4ef8c9d0e2a098a0b9c7212cca4f2c1ab822b02e6390cb46893d0aba11b217fcc650e420db4b6f97330642059c64e835504ee13bc25a852d0f2e1c542578ca30eb23294bc882c3035e0bfc106859a895f159c2b2820d095e0bfa25ac4b3096a1a9c65144ef8f2a1d0c2968ca309661a9a26ec9dd0026015c64482a106be31cc16a8cab192e0c44b78855128b2237445e83db2a46137439e8745096631ec2829791121113762a8945911b623c4a9189cf0e8a328c63d83210d4d10f600989dd0e9a113427742a185420f6421e81af0b06328c2be96f11f4e4fec1cb94ab0a1510f62be85cf014632ac2c08ca303665bc47d395750aaa0e5c5f443118b1a162c26e81ae85430a842aa8b1e85430f64a2c887511ba0e5c2858815062231ccb998321193a5bc47d38e1b05410c4658f887528b2237440a81970a16015c00989dd087a01d4188450b87b25db463d80a3073632aa26ec0a31955128e53b8b7717062de43498b7e892b156c237c7212ad9119e4bd85351d410f8e7eb9008876b171c714439396d20d7c684438d905a1e2a1c3c75708cd06867d381a086cb1a841c940ab870e549201dc0ab007505fe00a817e808b01141f1431b809627a2069c87101a5098e13188c8856b0ff430742818f9213720f1c6b10d3d055e1168a84823b055c0f1811d009228aa08ec1570662142c0ad8161023a0ecc1d3952900ca132401493b90d1e156c396865d04b6007423786fd0ea206fa08ec50b02ae0cc434780292a52019426486650c5a1adc396865d0ef61df437e811c82af54a4032802909924ee40ab86790d1e0ccc42b832905bd055e6ed815683bf0b946da831c82af50ec0ab868f0052132431689810f11055ea94806500ce007c0b0868f0092055c2ae84bd071a0a64199415782ae0194014801f01461a3c12984b703be0ba425486b7057508beba8833684470524ada41dd8676006c15a4169877e5e220b1c9bd3075016e64c8920806312740ee401b802a006c00b8e29178a058c024804d028200c42f78afb0662016c31c850c80b717bc1e083a7072e2bec09584ad00b624ac58381a50956103cbda86bf0769016e15c82c10c8a18e414640378a9e151a018c1630946145c0b4852b009a01240b18015002e006c5e284a30a2e05a401b833d1c52014401881410ad60e5c19883b307824f2c027802d051e0ae416082812baa29d4573831b0aba1f4c39086390cc6088c10d822b00b621ac41c826d1d4223fc3f8822f161e1254162405b86ca016c2bb830706262eb42bf8cc08aef15dcb51857f8b2230a4a3a88ac8aef0ab4541431ba7962b240b78553067a0ffc8018d8d1b361bb4ad788331072216443587212ada0c6c1b2805b15ba515c4dd8a2c8ae7164461445718fa61ee201bc5170946005c0b1804d006e15aeaf9816982d207dc01640378ad6145c02480510662022431c8037124115ae28b81630a565ccc1d38ede8a57145c25181630092013400b95f306620ecc9e582730059145e251801502c6012471784968a1b0a3c28645039fe21212251c0150036005c5e281630092014402681790e7e145c17982ed074e0cc47e684a32f562662251d3cb0e4224144cc80050aba197c18e84a30a05145e35681628a23305460c8873181514365f79550892f)) (q (ReplayFast.packedGroup 6 0x20ec15a936d23d24784ad691ea83eb01748aa8029051e12b408081c10b6e07cc0fa96eb06b20ab44a2820323d10d6602e8ea708ce16920fac029051e045402e835903ea058e233816286b312b4156835586aa256c19f4355a1621b4c8594345822a17ba1a0c119022200a4043808504d200bc3c0811b066d02c6250807904d2121405885270ada1f82058c4a1090a02c4293802f026e12ea19fd0e70da643a216dc4ad139908fe25096970c9e0b6a097c23f025d04ee09d8cbb1ec204ec68d42f78f920bda19ac3410ccd010e021911c819318ac064431181b612c2183c3c10c5a3c7a17fc721283505de36e86db095a1a3c3e586650dee05dc3fd8785283611cc0bc42f985f209c418580d285fb1f54b8481ae85f338bc54f42f7aed21cd42b4844d28890bd63a783ab2fbe22ca138c03504e238bc69a427184e22b6418380d285cf15740cb42ad84e260c4aea4271806a06ce09580350366129c6b841b385ea06cc6b480351a6a2d7408082ad17aa082417341b3806a2d7469a824303662f5417a82f91ae20bdc52a89b51a3e12ac1388d6c825f04bc30642f783660bdc17cc4a700690bd625582f4836700d40d985a70de10bde2558d2705eb35b42aa8b5c85cf12ac6b642ad877219b4aea40a5895a0292155c41303410a86273855511cd0a6628480d18a62034212fc47504bd0a4634687251501098e3a5874910ae210212fc26308fa080402b83f90d421acc4bf825f005a00a457d82910a7e0a6450f89ac853333d40cc889d17a50a464078489224d098e23e820100ae1acc12f8263094200b2131c057096200a457d826301f226b2131c1590d0e194c4078a1f305e412c6d081fb2f6a2a54b90425f895600b2100c96104be07b4148820109421a3c35086b30d5a5f3413142938fb22982148c291304a127c12f8ba503da1ab40f6812b096108065d2825f08ea07b435684b12f9a00a4100882b1359097e12f826b8cc61cda12fc8f7043a552434787d504d62e9412f86770ce61a643488acf0d110a4635086b304e75524347825e84d71f54470821d2a6e5c641638ba504be19cc34c8b3d14c23aa415c42638faa1cc212fc7d50451088e21391fa843f1bec08f420bb0ea09ca0ecc2ed2de10376232849a819703740658b1282b305646178e2f006905fe2db817e82b30f640ac802c838f381402b417f81c605a20acc159185e00d41d9815930ee30ba0acc1d900ae05645c481c7134e090c1ec810118a612ac627817f0b1e2744b9188db2db24a941048c4b136a308c76e87b1144e0f7c31082228413274446d88f1254a2364463858f073e1f041218f050e8627d4aa5949702924e6461d41d9838e30fc7028bf482b3071c61f89b90b6e093c02b802901ae3514b4d80f501ee05640fc417f8a8605fa0e8c5870769071eb65817f0b9e136461f8543189e15740e383d9134e15f40e88b8928ae052c6119733182e5b64ba941c7838e2e240e8c66d17e9071e2558c4f07b2269ca2b8bf51846272cb998c532db205420bfc4ab134e313c0bf81bb8aaa065a0bfc3d9134e5b64390956f18a607b43ae85cf07b200a40dd84d90aaa065c1ed96d9082a1c646118edd171206941ef87b10c42163c0ce863b02fd06ee01485cf07b230fcb6981972db2105438c8c2328ae2e220cdc3a71015061638d86fc82ff514c9cb945882f7249c640417382e611c20bac0352de22584c1883a307d23df40d78b8d2e4e1d4cbc14173855a505209dd36519820c1c5624135aa920e4425e826b1f4d047e29884992b29043626c8e3f0335040e3ea983c818733bc599854b19e1012e3698034804f022c10984b08047488c01180270636009c23b8103004e117c013810d08e64d5c88b802300524cf406195290a2a044402540c3851e030a025d33d004e012c2399357023e4d242b09117004604d4014828f080e180470c821f107e02341d081cd17a1047e0868023004e04d402596030a1217f4300811f037504d608c9672823f445c013847326ae008c014828f022254a4061c7910119009e47d80c3260a008c09a9529011a1d849ab8091222e343c498883b111a04ec9928461260a24c441d888d0ffe20cc061911707da343c12f933d023e5a0c2668027084e017c9ac82b7248504ee08696831bbe13647569348826b030c88b930500460434080805d26b200a40888119010e4efc41d87ff084e4c9408f8a170926180c304845d0e45047e0b9911681873ea4011c01500aa019c031806100ca4c94921863d004602340618175257a0a4c23b8d0f2d0a20cc9c18563067e0744aed811f24a6270419d40c391f6030c982845f0046023488b8135039a3d9499e413588e64d5a061c023011a0104032924300ce4c94010862b0ec24d5c95e9685106620ec9c1939d111a158c19e833f03a2100404684d909d64d24ba886fb1f6e06142af933d1d62494a011c0652486018c08681c726ae4af41498135260a256c26c84e30f160e349a483330df604ec2e3810d00ca490c95e8293026a4c140bd81c726ae256c26c838d0666138c9a49751053252343aa8067264a26bc1c486fb09a214cc011801f0122109c9ac866508d2030a0bdc06100c6008400f81750fca36cc7c14135929204369119351021a445c01e813500ba05ec0bf8d0f260a4db4212883b264a223403396832a5211fa0bfc13508be) (q (ReplayFast.packedGroup 6 0x2ac05ecce71ab235e436080b181e60792055d6652f1a11dc25580010612318c4a98afb06ca3d5a052c4ab095a2d1c0428555010f15346bc830919bd02162558b47095612b40da84ad0a922d941848b2a80f7128432a84ab00f6151c2a78555014901ee780847508e61c84bc6862f03ce1974147800109421954019847708be12ac03d84c32d362bec4718639110e05c40ed83fa80f704046cb83bd06a2217a019c03300f61cda019c07b006611cc23b845f08ea128425580010156021420188410aba040cb4d82c10af2021c0808b3706a614e42c5911126a64ce40e2921a815701ec23984750501021e78680aa810b2eac03d80012a920b0423b847300025a6c3c1807b010a00cc23a84a100ae02c40438f0d065902c6256892a810f445448d8c1f039a464203dc47308ee117c23a800101aa18bc03d969b058e197447181e7010e569c39680190e5e13c2043c47508e601ec00082c703ce1284043800108ee2becc17847300f60b1c22f969b0c5e197447180ad08ea12ac058895f01772bcc1508af50b1e16242a68d728163117c23b808508ea0404999910b242a26dc3149350815b5a6c14a8f010f05025eac8814680f7194c04284a109565524256807b02b1021623a8001095a0a3c383803308ea000415882af210901ee54a97b509be33d2019c08508ea0004256807b25723bf478b8085095a11d403d92b900023594317847721aa117c95084730956040404b80332b4e618c0cb81091b4100ce080800108ea11cc22f92a108ee435481e80330159025e81e80331e0202b203dc00108ea40f423b90d5006611cc95a845f25424af404284a1095a0404329807b0e6e10bc05692970a2a0a646e192a90faa1394607407b8ca6000423a807a810b0a3c239847708be11d42508001020240f495090d50066025c0cb80ad2b4e4ae42178085057d02b604e92b5257a049c0e680bb0ffe20ec07791ca812f000423a903d086e4ae404b842d252d025e2508087ab2200ba042d591252d01ee95c82b3207901761278d4501ae08940fc404b81361facb3c403f80360722017c05d05710046256851c800300bc0148085010e045402e8075095a552439b906f000200d47d384ab19161f0c008886112ce25ec0b3803e802312b400080350222017401495490956322c3e18fa720de1cdc0428087023201d40e082bb1a061f2428e801106765c4c61381b912f61ccc0b385570c0e01ea008c58f038221a446d92a5048a050441f8a2d144e155c0b3816f18de5b7c63b400180ba00a408a802f05da11d435582bb0bde0e9c336811120de1cdc0428087051e0464080839508c611e435986a10e520a34302863500020cdc41f827b09b20044025826f12b620ec973809721d5012e910822323d900460258011140a2a4a008d1b523ce478485291af23c61bb4008404b84de256c41c88ef1cf900fe5168141083211844d98a590ab900ee883934d18764cba017c4ab005e00fc08c802904d2044409b893d0eb600ec12a403f84aa00bc03c845f022a00fc7ee847304d200a40428087083238642ab8235066d00fe08c81110052021c2508537005e12ac042805d270215742fc93bb051a132201dc50903a500be017803b00ba12ac03c84ad006a00fc5d99549055500fe01d84ad006a00bc02e8119022204540148087010a02c425084ab00f201d429b803f09b21574a3280ad2a9215046458fa702ce1f0c516814112ca012c480403f8076046408881150052021c04280b100f6141c01f407b895a5524377403f8232044408a8029010e02140588461094214dc1f78543007600bc2be807914ae16dc2cf8513035e12b401a805d22aa12ac08a80752a92322c462851d0f86174c46e889b087610fc31b804b004613548b192ef13ea527442286eb13a61d049d6402f80f600ec02e8119022204540148087010a02c4230807922aa1284255826900ea12b4080803f017e150c29b81630802223c40080bd012a00bc08d82d70f0204dc4b6897b027e059c49f85251d42295caa4851d070204d4ba04163823204440148087094202fc29b803b095a00d402e8115010a02c4255807900ea13642ae9465015a55242a08c8b1f4e059c3e18a2d028214044b2804b004502fe01d84ad006a01ec01f805d0232044408a8029010e0214058846100f24554255828f020202fc26c8e3302c6025405e87ff107624c49b7416384d200bc08d813704a102fe01f8269095a0404200888f100202f405f8095038200bc4aa813706e637642dd93fd0ddd02b613480290222046409b8467015a24f203dc07b09b200ec2558079022a01742568e3302c6442c025910882c700ec256803500f6136408c8111022a00a4043808501621284255826900ea1574a3285372a921cec6458fa7015a1d6c3e1846702ce228c516407b807601e4014828f022a01742568355006900ee02e8119022204540148087010a02c4230807922aa0a3c1a08095015a08fc1a281f5007601ec5b0826f12b620dc87390df0fda43a203dc029010e0454088811900ba136441f8163121900ee08c8115005201e41a0805d0222021c04280b1015a08fc1a2809503ea4554147810100f6136441f803b2b760d6203dc05d0232044408a8029051e021c03c9155068202541a2808501621184080820300f61cda101c03b017a20043ff888f11fa) (ReplayFast.packedGroup 6 0x289c01283a7160d0166526801b2fae28b40b3989509b2144c74f858f07a622fa01dc4ad2a9200cc00082c119ea1c644958003011227840c3814902964554250800309560004256810106222d540e68e9f08c2372c61d809d0da6544482b403380020a7200bc001002e00cc15e8df500ad00ce0518033078207747028033af5e0c7400084ad04ba098c02b4017af5e099c00b831d0c8a098c418830700ad005e1338a0b002e099c0e384ab06dd005e25594652339000e0018017175618042fe847508ee117c7ee805100025a6c57d80332fae50dc12781d08067000423b8afb0956000c23a845f002e3f742ae9465175617e425098950972107cb46878a805f0d7c65c4017802e000c23984750002015c03f82c703ce006200bc4770bde00ec00084ad002e0a3c145803308e611dc00081011886202418f84ff126a22fc369823c802f0004239805d08ee5a6c16180030066117c23a84ab095a040400b83c1005e056402c83a700f615d4284840f12e901ee6248c21189a21cc5c24059805e00047c58003095a035477e812920961cbc3968f930ee100be23b80012d3609a4239845f00fe01ec317802f0c8a238a00bc3c10abe000c019847308ee117c23a84ad0202016403d81590da630d406a8017070a0c7203fc001058101662af800108e60174255805900f7000400182c1066e0354396872f071501662af97c70d36160c5c5403b88ee3b2a00bc62f0e5e0cd2001d5490006065c23a84a10956000400b865506922d1c02c856f054201ec01d8003032e128400b865509562d1c256808680f7054414a8af280b312ac00181970942005c32a8b470a8e153c2aa807b2fc1005e001819708ee11d425580171d86000c0cb84ab0106016403f8c9a8107000c0cb84ab00fe2d1a02cc059007712ac01d82da80b300ec0018197095612b42a6805900fe35e202cc003032e153404282430076005c019847308ee117c23a84ab0002016443f887911620c2404b86bb010615bc03f82a0812f12ac65a408580761284255807f1aa1020e34587c50796065c1848083035a1c4c38b80850ed649346c89033085a1232042d0d3253e492c1f88fe681071d8c3a1929f17c2492a02cc3e1072e0bba01dc003032e155401d8003032e020c03f8003032e00ec041847308ee11d42558c9b02d20162041c4ab1c6601ee2a7896f00f501fe00b847708be11d425084ad080a138403f82ed015d01fe69b87370ad25da46b2868510ad00ee001819708ea12ac5a381bb12d201fa00bc003032e005c01d85550956000c0cb8b47002e09a423a807f8a9e2d142b78b4f080a12b45a6847700025a6c57d829508ae48dc5778b4909663dc201dc01704d2000c0cb8001007601fc14a8083000611d41848aed0ade05445984083800611d42568af90ade05445b9407f895638cc03dc47308ee117c23a84ab00025a6c1798397290601ec04180ad00fd020e2a78af080f705442c685831ade20645ac4059832e2bcc2b78151054100ee00b80030375005e0018197095612b400b803b00b2154c7198871061206ca02cc003032e005c01d84ab05861534134847308ee11d400084ad080a100cb4d8afb052a15bc209886716f65a2443c886d00b2531c1848d231af20b3c168982f02d6105c30a405999be536491b81a719c900ee00b826908ea000c0cb84ab0aa634cc2b78b4708e611dc000969b15f60a54a6c9237178e143cc078189024d005e25582da8007005c00082c100b2000423b8473002e0b1c05680030cba00bc146862f30c6050400f84a10076567c04b959108be5a6c47184ab2a9223ac23a81e7051e04d417982ed074e0b0c03d8b470542021457980bb06be30a4061407b806611cc23b845f08ea00041938279095623ac01984a1095a0ec457a86d500f6268c1af8a4280f7176c4e488d906be0c244368cad1972531c5d140598002128423b8017000600ecacf802f012e11cc163845f2d3618bc32e88e31a4a146a01dc015058200bc32e828c802f00044fb847708ea000c095866d094212b401d8059002e394ca9f85fb06590166000800308ee2bec01d805913ee11d4453847308be12ac2568353139619b439b85391aca60bc2b48a4500f62f4c67b8cf480f712ac1a98473094212b46d0869b1b064c4a02cc4ad28d6359439b403b895a3bf439b4003894200042568f0d0e425e3439b80031dfa0fdc4fb40038e6e11d4239828f0ca60004aa484a10caa3c3419e803308ee117c08080a5064e000c01d807b00b2020c3fa886b06d212b4b6a83090eca2c9a03dd0ed260e4c4c30e91f2807711cc23b845f00020a3c23a84a10caa5524390978d0e6e194c31781e72cca01ec32e8405148e02941938183031a000c01983fd095a02ac35f85db11ba236c44d88c111e210e405883cb00760c2405e840b0822334466a858104664cbc4b59210817b13646678ce319ba1aec2c08779269e484488386e7140100ee25686bf020200ec2058d7d1aea082401a866d17b500ee26c84ad020235746aa85810e864d3c4a19399007502c6019847308ee117c2508001020202c42058d3f198e34e41e880f3052a252c5e140b19a5e34a42c0932f2a5a441a055c4a10caa552439b8653014a0ff425584ad017a02ac6958cc91a761aec05840ab895a12ac1fe84a10caa1cdc32995490e4218bc03d8405014a)))) (q (q (ReplayFast.packedGroup 6 0x94010802f1862306c1c78b7c805f000c00684ab00220ecc475802100020b0402c82b90ca6191406a8277051a007c01d802f174e0e3c666402f807600441d983a7041e003425588eb004201743e1802f169e2f2c67e81a510d205b446c81ef01e600ca017c05d0d7a00ec00684ab00220ecc47580210f860e3c577886909be128406d88d90d0e00bc5df403b801a00441d983a700ba00845db8d1d167e32eca66803b11b2137c34384a101b6344c017d53f05da1a044d24003801a12ac00883b311d60e9c02e8021000600bc0a8858f06120e0c03d805916460d7c656407b80220084001802f0b1e003425583b311d60e0c02e8309074e00945fd402f801a00441d984ad12560e5c02e80210022003402c830917465bbc576400380ba00340018309175d000e1cb805d0022000c03d8059061200bc598407b80220ecc1e9805c80070094010800d000612ac80294830a86160c03d8c47081e5b1c626407b8a8612ac00082c105720a840478bd680bb00940108011001a12ac2568159025623ac02e807b072e0e9c02c808501062dccb778d10810b12b457c842327f5020e25681510b1e0e0cbd6407b8e22004202ec021095a0044095800d095623ac6a58bc9040a0e0c68d8011074e1c42012c05d061e01ec00684ab2a9223ac02e828f004200440018001095a0c141e98cf51256020c1b094cd195e236c95288f1004a32ec1ce875309fa1d140d283df144e504434580b50b36123cad940258e420e9c20a83210d5227ec012407b80f60034aa4802100ba0a3c256830f12561f0c1828b2510e20204a78407b801a552402e828f004212b403d808387a6163c495407b801a12acaa488eb004201743e1828f095a176446e8815061e33d418281b70aaa331c2ab819680bb01ec08b821b004212b4aa486bf001a12ac475828f0022020c2a180250bb6237440a808520960d7402e96711a2233ec0a88bb4810b17ec50f949b0c5a1e1a041c0212a920a3c00084ad19ea1554142407b851e000c000807b004a449c24489ac80f70a3c008800100f61eb406d969a80f70004729405d895a2be45b9815116990086008812b004212ac25697b4804312ac01084ad16f50086010800d095612b443340218022000416382b90042086c115806d168609f43c083368043004406d8011000201ec010801f00b217bcb4d83a70106053400883a7072e000415c80710042016416080d500ba003425588eb00061a1c19b87670c262b1c3978084810700442f783a7072e0004b4d82b900f601c4010801500b20b0406a82c70cba01743de800d095623ac001814102ca0d2c04182ed0d0e118c511801d08f2131c0428543197e073c4d1858906123392042c7bd197e073c0cc85890726603a041c5ef000612ac16182e32b8612142be8c29197d01ee00880590002122a02cc00105720b1c1608663000612ac256872104fe016202ec011000612ac00084ad14ba36146a3808305820ae403d97a70e4209fc3318059879e18e44b98323018e5a6c02c82d308b2017203dc001095612b46a3800d17ca0e7c15c8277058203545b78a5d00065a2443e887f10f2218c410886d011e01ec686834d1af2021469183a705ca27b2042c1a50b3609c4754834a80f707dc03d8638810712ac25697c902b101ee7328d2280671284697401180ae5524256807b00221adc019401189560e04008800d035e128404184ad006a027cb8b8003000202142aa899b09b50216256803509560e04008800d035e1284041807b299a236c95288d910da163cb8b8013015e23ac0018001004a0b941eb83c71f92262470a8a272ace061c053899680f712842558381095a5c5c2aa800100f602d457d800d035e00d4008809f0d76020c042840b010e60bc6414087895a00d4184815101e2195462f4085a99a236c95288d91156163c83087dd092205441cf820d030e5952041d4cd11b222ac256971708121f740a88f0d01e101ee2558381002200340d794cd11b222ac2c784ad2e2e000c0008555094201ec0cb807f08123c3407887dc80ff476423d8d8c80f700342558381095a00d400881af09fa3f240198013015e0b9203cc557110d00ee35d86bd0942330a006c0d900025a3407b80f52d36093c33689170076028c03c84bf0afa05741d4839701ce60c425582950b4e38cc03d8fa7095a00d4255838100221b4436a82450ba623644728c611f921d140ff870f035607f4006848280f73e9c2558381002209144fa949d0e8a31e203cc2c7133d00ee06c800102ba0ea41cb968d01ee03d457d969b0cda12b401a9831122e093c25580af097e25442be85a71c66112c0cb855d28ca0e04b8b80330cba0df41228875262a12cc63a8c8511b2231c3a3402580f20094019800100760d241fb403baa92000401982c10006009489380790e3200ec0444079800200cc1608025224e03e201dc4a10659009600082c109125524255800100661c6400b84ad004a0b0449597b519ea00ec001800101120b0403c87192a9212ac256847d08c611e4b4d8afb0942017403d8539065a163c0408e9e80f70a0c02c863880bb211c0594059962600fc029403b80020b04133828703460072012c003000227841608089007624542a19549002e12b425597b50d7e0004019871911d6176c46d92a519ea24ac0018059055e05641e9858f0eda) (ReplayFast.packedGroup 6 0x1140f780e9009505963e485af04061e120b1c00511da05340a2c3c10259040e096814509b2058c00294650205058e09683c100250516002812d07820edc00181c711da16d4377412d800a1f2437c82112fbd04a62ac80f6805b0e9c0164123810230e2019c0330ce9043e0da89d682071d7c0a24101808e0b6207fc1870551008e0118d9e81fb012409640fb8c4a51bc1f9949481e703dc23b845f1176126a066d78101b503061148c80815b134c753409faada1c6c38e801c81030fa4001405b871a0222001c003005f00cc00bc687029a37c4100854302e9000e0028e2f0006016c396872f0d22051c35a80330a861a1c0cd80170232068c09d802f0c1a0b8c78a8172805f00bc02d401780b6157400b805b00061cb43978691028e1ad4017c0330a8604640d180330d0e066c09d860d02e628c4174401780b6000c396872f0d22051c31682e3002e1cac19d819b023a1f8c15c40178e5e18b423581de80075a7c35986a102c6005c02d82bb10b6071401980f700660744112821d01fa03ec081817308ea00cc08c86b50346163c02d884108f2118c2bc802f023a000c19b40178d6a016c2a180330d0e020404f80170232068c07b847908fa074435f858b005e174c08e88db117623c40b992350276523c11787de802f0aec02d836706f2193c038983d003a005c3cf409f806604d2040c6310581016e01982010e6e11d423184792ed2016c013801b014214840e4405b8e6e00cc100847508fa11e4040865d2ed206b4147811b0232068c2aa819700b62f64768807d1342401a040c03304bd016e002805b01025da432e8e2f013e0ae414680690066074204fc05b01025da401981a702120744112821d02020302040c65d1d520ae404c810930ea019c100801d01123cec07f816504a205aa02dc05b0c5a00cc4078a1f025203dc825822b013d016e390862d0cba5994056805b01021082056d769109a1c84b3280ad018300cc23c84750a42028409a40ad8066006c08780f701f607f2040d3ab0d42276202cc083067500b66d2800701b1001602b80051c5e00b201dc4d31f8d001602b80cd00b21b6c51f81770cbe00cc00287d101021cb4279831d007604fc1c582ec8103015c02c80810db628fc0bb865f0fa200cc2b481f512721724a0d817908be12a424f83870d0a368460281fb058605f4144820d0a220d7cbbe8a0c810300cc4cc8a3f0db6020406087d100ae02b418e82650b921c7ca0d84a9168e2f4c0be40ad819a28fc36d81770cbe00cc00287d10f4e04fc1768e5307160212040c4a900b205dc1868301018202b409180bf06c6155404087c72e864014a6980c30736059cb6f80f28133117cac281b706360184317809911321974075860b021211dc109847508e65da40f396571d5e0062075c0d9022e114a022c3d101d607aa021c1c3008a010a000c001088904ee000813a8453000417c422380020a4204fc001013e0a4a0ecc00103b1085604f82f68423027c131420f80020d1a106c001094505d6000817483bf027c0ef411d80020472013c001004d08260009726840b000417d4203813e11320ffc00107e90026000800883fb000410841f98002125a0fac09f0451079e04f834283cb027c17241e380020f0a0eec00113c9044e0008112828b027c0a241db813e0c620ebc0010429074e04f84548247000409141d1800229820e7c00103ad07260008956838f027c0f3404f8002013a0e2c0010e4d06ee000823882e700040b941b98002248a0dbc0010f5506d604f89c6836700042f441ad813e078a0d5c0011ef9069e000897883470004573418d813e15ea0c4c09f10f5060e04f8bc482e30004130416b80022afa0b4c0012c8d059604f8a0882c7027c58d415d800250ea0a6c0012de1007604f801c828f027c42b413f813e262a016c001005904de0008ac0826b0004aea412b80022b2208dc00114e904660008adc822f027c3ec411580024fda088c00123a1042600093b88207027c4a84101813e12da07cc09f07d5024e000809281cb000407240f7800212c207ac00104b503ce0008aaa8117000404540f180022a9a077c0011545039e0008a6881b7000454d40d9813e185206bc001156903560008a7a818f000454b40c380022aa205fc001157502f60008aac8177000455b40b180022aba057c001156502b60008a6a8157000453e40a780022ae2052c00115a1028e0008aca813f000434740978a0e047a01bc03705cd02462a68196811f180c210845281130004a9440878da624ea042c2ff13f5020e00084c480f700a400084ca806f151c01b89fc80f312b4048805d8cca01660198998807719940bc941b0fa25f6a019c6990dbe1b74256868f0d4a20ba017ce9f109e10d45094025839a13fc3ce80ee804324c413688cb007a439a00bc3250519004600082dc801b003482d8fe909f2414a006c22d1e65000e29080790a3d0006008800d00060f0400040118e22000c00680018002005c4fb400d8006129c00184ab004a000cbd7800d095655244758001095a005c01087c9002255bc17a8939058e065c331870f12fe00d40d7829b1f4e4c543e188dd118203c462c8c7518d6320c48c86bd295e0eec20684090966116c63040258a8621bcab7402186920b52008c003002e1cda001c01101b617bc001800d095600441d988eb074e)) (q (ReplayFast.packedGroup 6 0x71c19b8ea52ed20cdc027881d2ada1c6c390967f0385013e02e80f30936087447b804f034604ec08c838f02e5006623a862f035a11cc0e384770c8a002400c833705da3a94054831d031e1f8c1928116801301b4ad3807b2ed23c04028815b001101ee0da8099057101b631798632b4e2e04ad3976900f60144098800980da002203dc62f2b4e15a4c31818500f601b402e407b8c8a03ac112821d045618e4371406d8c5e618c78095a70fa607a437a821b246e014422f82190aea11d423b821d0b5a09640a080290132056c24a806d135205f414785692ed207d434282c300f60d6c0a6407b809e0ccc0d1814d023605cc0958137074e153409d8197064e30a41af807d014501b6780862f03d21bd410e821908be11dc05995a70fa609640fa82d3029901a60c4849a80af01a40a6806900ae006c0a0804d07d260c44b080832fae569c39783e52cf623841cb821b043a01b428985bb0f6a197433180c1031901b60d78003006a12140608ca10356082406687bd1b5101a6717806b000a0b0415c864500d20a34036804f02e603140c18fbd0276051424a81a3071e0462036cf13077e038c17480030d423112034c00500d60ae4036806900f61e2c3da8f13077e038c17480030d422ffa03dc00500d60ae40388069058219142898161009e075c0b986f50206198c08a8119034603ac1c7819b027501ae0028543028201d408e81cf0112042403d8f13009e01ac1cb8331074e0a5c08d8173027601bc09b81a505da05b405a947f032901ae08482eb00d601bea6d8fcd063901ae19982eb05e63c4c0eb810080ab01f40b840318ab200c201cc92700a900c62ad87d3005201ac018801f0f16094c01c9507093a06c2035c13f0f1601bc03581e0827f564c4208646815705fc01a40a58006167c0e840a3814a028c2c480aa808b06943de858f008903962da85b7184d02a61088681027e27fa049d2ef20b24c048b186f326090136026983101ca02a41078081012607b43ea976904d615a434281f481cf039c717811a8287533446d92a511b221b42c79567144e0c5c0a083b3067104b60018f12808b01140a18610808b51c446d92a5049201140a48a26821f049c94485012579021688590e908663f6a014c5af025a00a435a80290ef6004c0b24029821e1f341e286af093a064401486af021e1f3410a855903b500a62608085021e071c0148e53036d06461e081dd0d72227a042c1c7010a1f343c2874f0a7a1f341e282150c9a178c103408583220d3c14081c70109064639083570f9a1e1427b810f0a7a5d440e384c10d5e1f7c0c8410f821e5dfa0edc785099e1f7a020c76b0082135c2fa86e883b3033c0a641d1890a0306227805c80ab015406040f380aa03ca094c055025104ee02a813a82b301540ac41cd80aa0762013c055004d00d602a8034839701540ff400980aa00220e1c05503f106de02a91a6836b01546b2417380aa05ca0d5c0550355068e02a81a2835b015450f419180aa303a0a6c0550299063e02a8648826f015409b413580aa04d2095c0550255046e02a811a8233015408c411580aa04520bec0550ccd05e602a86cc82ef0154665417580aa2cba0b5c05519c1029e02a80a682bb015466040fd80aa339a07bc0551759034602a8cb681930154503407980aa280a02fc05519d5017602a80f680b7040c39b405580ba0012017c4d912ca034452685011229005e074816b02ba00bc00b403788c249fa00bd1bd00060324944801700f204244418e4901ee489c243803721920bb4b43883327064e749f0927f075e1a0c2308493089e0eb4942927d076215140f14037806e1364001928908f61194942927f031e4a2a01bc0032512005c8de805b2516375403c8037034e11ec7d4927d01ee148c94280551f06121c09385f31205016e94590c9237a000c0649289002e0bcc4418e492d0e20cc41b939d27be004402d927f024e118407d9284805f05ac074802f007b12a424e81a707d204d408d83030fa6154c29d837f032d00be0b591bd01d20574254849d022a12a424e941d24fa220c913863d00be1fec14785ab07ba244428c86f50432179413788332706576c92382c50cc60c0c32e943d03b5005e02b8665005e005c944402f805e46f40ba8057056e489c14790c90d0e1894adb8833106e4e6c9ce93df1e86491c4d7927f090a064400881c107d216bc2d583c701fa5b82017d1bd02ea015c14790c9007a49cc0179289019256dc0bb883724fe0b344d7924682ef110434386252b6e06442428833106e07040e5939d27be049c00885ab01f905d614f812708ca49fc23e928908f64a14089848124e505760b580e9250e057494491bd054e210c03d81272b365a120aed1bd000a0aec94382a7108611f423c846321924a1493f84cd039a0574093416b82ce03a207dc76b01f5059e04c800081d303a481786571ffe40fc0b38fcb007a1a1c074902f08e6117c75e8e552065059e0748477205d03ee27f80fa81d303a481e84791ffe40fcb6d903881d33ffcad480e9207213ec81f40e988f60ff47e58fff000a40bc311828f2b6e256c419883b106e4e7444693df207e1ddc27a9039032e11842ee8011206502de32e871d0e71012e2a9987e808b163ca3888db11e24a9446c886d11ca1efc1e692352ace06947d8874510e602dc3ba86ed0b42) (q (ReplayFast.packedGroup 6 0x4cb2018ca5b0c2e14049a4400f8bba01742438d0f002e013c025805f0062061c00784d9121a1e8c973891325bd017e864801124fd013e00b93052512458c874905925ca061c04e84471226157c11892ee805f005c4ad84d9005e287402f8964806f005c4ad84d920ea365c29889152d662932010c025004220dc9ef8833273a00dc02790c908c217743d1927e809f005c0108833273a20dc9ef8025006e18cc02985dd00ba013c02fc13d0df608c46cb8189022e14c4164404f802e1aac0108833273a20dc9ef84610096013c48687a325ce456437992de806f1aac26c85070b56013c8648011006d013e355801708c20174243804b0062003e07f800f024a112496f404b9f9e00448274025802e266c982928922c643a482c8093030e14c409e86fb1b7600946cb80a50b324bf200bc01700960fa40a6404b802e23ec0a6802b92c2012a00bc01701120194264800500ae00ac0b380458112018408481a70092198c3e9830300f227541c897690ad207d402f878b01be1dfc7f585e68057005c044806700c201940e78057000a017426480031e2619743318e2f2ed203ac07a80dd03360b2c1764017802e00ac0004017809e011401581530172365c1f48fc70ae223ec03a895b16323204636835f002d00ee01d8336809f011401581a706760cdc1d3804e80bf16642ef81bf0e65016e19b804fad3e1f4c2b88612808b0114015805a8097011c6f8404591f6011419d8047800e00d4104814d03560c2cc1883a301b606bc439859d09f9011601581b90056000409180032a620bcc1d382ed2f2e00f6ae184850afa00e64758119034605cc1c1813a8063423c00891588057004c004849d00560e640e5402b800a197400987d3034e002419b830309a63f1c01e802b0bba00c4305849d02f214a2018c72d0676069c15b8009028e1a4433d8485008e044c126970080571f4cbb4856908861724b8080388027001419b80030212069c331865d00ba0054045818900c6019c075860b0df60ca416f80132ed209cc06e81cc8027000c004872f312a28840094015856e017419b800300120054023802b0e5e004c30586c908a2074c0f2848505da184c4ac80e50351004e0a3953f002614a2015c0030cc600ac139953f040900ae2b49769066e000c8a996e11d72412cb66822b011d001e01883e9000e00c401580d3008a0cac6634045800e02f40188045164a15340b7804f048201f4b9e402b80be136400380310096331c38f855904ea006c015404b800e02f40358b25048200c4022804a80d7001c2a98b2480bf001c05e804500622c94120855300be1564663804b82de012c027c811009e03b41e4405f800e02f4120800518b201140bb8031005233343de89ef13aa01e48918ba70106127475b857319864fcc0c94045800e2c9402280d30282001c62c803102962f9c5d3404f893a330a022c141000e3164018855b092a1cdc221833700122e5cb8040318062001c02f8c59009e01ac1d3804480d7001c02f814518b1017e04c83a3009f37c40038031009e1d740228c59000a07dc65780bd0f7e2c940b6833b028201f4516404f800e37c462c8145199900c66318007199202641d28df0800f0f640a68031009e00c42e7800300f6017c1ea800700d602fc2c780d4800f00c42e7800300f6017c002809100d6035c0de83a7000e0bcc0ea81470389017e02f8313018d0246018824b00be4fe403d85cf00060f541d388db254a00c402f833b02820c4c05f8f0501a901ee01883d902c60112018c05f062600c203cc7d3016e110c13580d9003a0e9c01682d105e2086423d85e6806301e405d803101ce01ec2ad84950606030c057835f012101ee12180d5000a031c069814b128e0d7c06181f70106474c18b80c5066d00c606385ad13aa31c413a85b101c612741df80d3010602bc4c780b12a0e0e6c205803101ae1614965407987b2058c02f8313017d01ae189805f806a01ac0a2805e80d700d403c80f7077e01e407b80ab01a601e407b80a3006a001403580d10e425994065807a80d70f6401a80a302ea029c1af807d0aa603a400b819707fa01ac2ee8a50814703f43ae8045006a001405181f701a1028e0ba87c1014e05b41af94be80f305d403c80d106be028c0a880fc814705d403c80d106be5a2443e8815014e54bc110855302d60cac069407980f203f40e08175014e091c01a8005092a034c2c8814b03ee03140418f3d154101e63ae8035000a07dc022c0990346028c04180a9008a029c03c80c929a203da022c099010602cc18989eb13de2e9c1ce8045164902ce04c937f01060e3c06a40a9809e028e2e78003040a0266041809901462c4459883e911ee0ee4596823702862bb2051c7cf1621026604c89611c5e319a04cd83107d2088c17e808307d202643ea80a32e12318a051c143073a270c4df8045018d026603c80c901fa00d41dc988501ed020e0ae813b1c5e033203dc2530b625dac0af406d851e0012028c249048a039a027c5cf0259002604c800900330ae40024009803218bc3228009066e013c1bc89390faa1c7cbb480f9062e0144181833b0346046c08c8555032e0efc1d3817307be04ea028c04f06f224e43ea814c809f117c00c804f006a5da4028805d0222126c10e88f680a320740a6404f8012026400c84750c5e06b4239847708be) (ReplayFast.packedGroup 6 0x41f480028003000c6f88397306200343ea8007001259ec4b0800500161d1400795210c1a1884000400f800e039c2aa800880030004003800900a21d142c781a501ce1f0c4e894852a42236446d886d254a0ddca638a270b36026c0a4890a800f001c000c0010069003600081ae801700040784009800203ba002c00101b5000e0a68001800a38bc000800f001a0024001846f00160034237810900f200647d495f280070004007800d00120044001800b85723aa4005400380060bcc006823b08ca5da4013401180060054179400f80020024009800f05720044754800b00ae156c2ac803b039100461df8009092a0c0c0e480c50075003e1d386630cba069c08482b7002e00640448fa9001e007418180110885003e176800f066d00660d3800900c6019c507801108860cbc02283368023002402b855b002204d200bc3a70cba1c844908015064a55b400e806f05d9004e1df83a7028a0e5c000800901ea004c15c8017016a005475487db0016067c08c81a302e6150c0ce4017800600f41764015819e03841c84013874e00040d38109002a004cae18eb91f9a009c02483368027000c176846501c2009cbb480570025005615b8721072222bc00a400180b20e9c16080010372005c1df83a7028a1cdc00182ed2b86150c2428119034604ec0b9857d025d005e160801700ca02240d3805a802f0aec002400b8016400a008c00b015a0cda005c005001611f4008400b8016005c199800b066e00440b4804d03b1005e00583330022038400b82c105721914016800b05c201cc01284650cc65da42b4868501b2110c0c2805d026601a2008c011003200b431680030fa607d433b8443002e0ae432283e900124ecc147826d10664e6c014800b066600cc00f801d13aa006c1e3836d1421004600b82b9002201c400c802d00124ecc147826d10664e7400f800b2b220ccc19b84870a0607cc00d90591f9e4f84230904e8037002c19b801b003e0a3c00b8022802300441f480250032002400b802d00165b0c1ff814d0032002400d8d0f093a005c15c82ed1e2606cc01085df0b5620fa010c019001200b400d801727660a3c136883911de20ec446801f021a10041f1905b0b9a414a008c28f00160ccc01080110299008600c800900160ccc091979705da3c4c1d3803c803f007c00580170055007e016802100325da400187d30ad2172422180170572191404080090332007400f4021802e0b0400482b9004a015c010800b00e64b6a015c07305710086010828f029a0fa401540218042002c1994021802e00b401782b9001601cc1e083bf0766068c0b98021002e02d4147847b006210cc4ad859100fd00c6b30842d25f21dac03f402f804a008417682c3074e570c242857d07820e9c1df83b30282068c0b9813b037630a2016c057004b002c19b402392b6136471f87688017001400580218012006200fc0550341006600b82c0801b015c19d400b800a002c6f8800d002e0ae41608645051a002c19d8057026209ac0a6801f001e0bac04f8002801f04e40168eb8801b002c19d801705720c9412b827f00ae005c160800b0ad25da40a3956d00060534739803e80170cc4007800b003200344ad847b0141006600b800f0032039c0108035000f0c2c0034021801e005c00c83b30235006603a80e920a6062c7f4400f801a003c0a683e900230edc023400f87820ecc1df83a7001e002c23d801109b21f7c1b384d30ece068c0b9859100ee00e2008c00b07820ecc1df83a7016a068c0b9813b026a13f42ad8118801f005c00c400d802e0a9415180e88017002c0068003002e001416082b90c8a15a4bb484430fa60c0c2e48d99041606640408003003a24440bd400d8016003c0368d0f002e010c9b6800510760ae43ff888d002e014c7c3800d01420944116847f02ae10a4230813d062a212c98380951879003e036800b072e343c00b804326da20ec406800f00ea039c7688107021636bc0828085211e37bc86484f9008203fc0a78181024207c2007cd0f002e010c9b6883b0ffe03a47e790591fd2017c829846103160dac43b904e8017002c00183e908f2003c2ad85591c9e0722007c01705820012005c06d001656a400780110852343c71b883b086a089c26c801700a6008400282b90046023409384e9004a45f410f8a4a804b02342748461004a0c54027806b22cd009684a806b2121008e3ff87f7002e010cb5984eb004601ec4258107030e568a011ca6306ce4412010c633005d004626c8017021e00c426985311af65acc011400fab52136400b8053006e41d4002813d0df6047c26982b902521914012400b8022343c71b883b0ffe012c01087f7002e001415c800f090a018442581070016026c72c83e72dc2570a030c061211d003e32280051a1e38dc41b93df10664e7400b80530bba118402e800f027a1bec04b80258312198c0754021a512458c87481871096002c0aa40119a1e38dc025883727be20ec3ff80170582056419f80111f32008448e808d010e4582010c025260100466878e37106e4f7c419939d00421774230930100224b8a025cd0f00be005c82c883727be20cc9ce85dd08c2012a03dc01712b65cec21a8a51157a01ac95d4075a7da5f0a035c6fb012d0186875804121c9017e00b8fcf20b23fa482d80fb20a9013e10b86170a02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36843 : (runProg 6 (evenMask 217) (s36843,get4 s36843 0) p36843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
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
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6665 := (m.poolC false [40, 53] [30] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h76 h82 h87 h88 h90 h92 h100 h102 h104 h122 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,(R Z6754 u82 82),(R u1 Z3 1)⟩,⟨Z723,(R Z4356 u87 87),(R Z7268 u82 82),Z723⟩,⟨(R Z1737 u38 38),(R Z5215 u87 87),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2529 113),Z6079,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u36 Z161 36),Z3619,Z6879,(R u36 Z161 36)⟩,⟨Z952,Z4764,(R Z7646 u92 92),Z952⟩,⟨(R u102 Z1969 102),(R Z5366 u22 22),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2744 113),(R Z6215 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z353,Z3828,Z7023,Z353⟩,⟨(R u24 Z1187 24),(R Z4924 u76 76),Z7766,(R u24 Z1187 24)⟩,⟨Z2156,Z5629,Z2156,Z2156⟩,⟨Z2982,(R Z6472 u92 92),Z2982,Z2982⟩⟩,⟨⟨Z569,(R Z4126 u22 22),Z7161,Z569⟩,⟨Z1480,Z5066,Z1480,Z1480⟩,⟨Z2351,Z5865,Z2351,Z2351⟩,⟨Z3218,(R Z6627 u122 122),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3456,Z6783,(R u65 Z25 65)⟩,⟨(R u79 Z746 79),Z4504,(R (R Z7291 u82 82) u122 122),(R u79 Z746 79)⟩,⟨(R Z1815 u100 100),Z5253,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2546 49),Z6106,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3663,(R (R Z6905 u82 82) u92 92),(R u1 Z213 1)⟩,⟨Z979,(R Z4793 u22 22),(R Z7665 u92 92),Z979⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5408 u22 22),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u102 Z2789 102),Z6250,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3878,(R Z7047 u82 82),(R u1 Z411 1)⟩,⟨(R u90 Z1262 90),(R (R Z4953 u76 76) u87 87),Z7794,(R u90 Z1262 90)⟩,⟨(R Z2188 u122 122),Z5692,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6535,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4191 u22 22),(R Z7182 u82 82),(R u15 Z619 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5087 u22 22),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2380,(R Z5984 u92 92),Z2380,Z2380⟩,⟨(R u127 Z3250 127),Z6684,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,Z6829,(R u1 Z43 1)⟩,⟨(R u15 Z763 15),Z4648,(R Z7394 u122 122),(R u15 Z763 15)⟩,⟨Z1871,Z5297,Z1871,Z1871⟩,⟨(R u113 Z2622 113),Z6148,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3719,Z6941,(R (R Z272 u22 22) u38 38)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4835,Z7692,(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2110,(R Z5451 u87 87),Z2110,Z2110⟩,⟨(R u63 Z2826 63),(R Z6291 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z459,(R Z3990 u87 87),(R Z7109 u92 92),Z459⟩,⟨Z1344,(R Z4999 u76 76),(R Z7836 u122 122),Z1344⟩,⟨Z2241,Z5743,Z2241,Z2241⟩,⟨(R u63 Z3126 63),Z6564,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z671,(R (R Z4254 u22 22) u87 87),(R (R Z7230 u82 82) u92 92),Z671⟩,⟨(R u90 Z1544 90),Z5141,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6016,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),(R Z6710 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3561,Z6851,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4720,(R Z7596 u122 122),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5322 u22 22) u87 87),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2686,(R Z6184 u82 82),Z2686,Z2686⟩⟩,⟨⟨(R u102 Z292 102),Z3762,Z6995,(R u102 Z292 102)⟩,⟨Z1110,Z4897,Z7743,Z1110⟩,⟨Z2140,(R Z5496 u87 87),Z2140,Z2140⟩,⟨(R u104 Z2902 104),Z6412,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4060 u22 22) u76 76),Z7134,(R u90 Z504 90)⟩,⟨Z1402,(R Z5042 u76 76),Z1402,Z1402⟩,⟨Z2300,Z5839,Z2300,Z2300⟩,⟨Z3183,(R Z6598 u122 122),Z3183,Z3183⟩⟩,⟨⟨Z703,(R Z4304 u22 22),(R Z7249 u82 82),Z703⟩,⟨Z1629,Z5184,Z1629,Z1629⟩,⟨(R u104 Z2497 104),Z6043,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3320,Z6733,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3412,(R Z6760 u82 82),(R u1 Z7 1)⟩,⟨(R u15 Z730 15),(R Z4360 u87 87),(R Z7278 u82 82),(R u15 Z730 15)⟩,⟨Z1765,(R Z5221 u87 87),Z1765,Z1765⟩,⟨(R u113 Z2533 113),Z6088,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3635,(R Z6883 u122 122),(R Z188 u76 76)⟩,⟨(R Z966 u87 87),(R Z4769 u87 87),(R Z7650 u92 92),(R Z966 u87 87)⟩,⟨Z1989,(R Z5370 u22 22),Z1989,Z1989⟩,⟨Z2755,(R Z6220 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u24 Z367 24),Z3842,Z7028,(R u24 Z367 24)⟩,⟨(R u24 Z1191 24),(R Z4931 u76 76),(R Z7775 u122 122),(R u24 Z1191 24)⟩,⟨Z2164,Z5643,Z2164,Z2164⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z6486 u92 92),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨Z580,Z4148,(R Z7166 u122 122),Z580⟩,⟨Z1491,Z5070,Z1491,Z1491⟩,⟨Z2358,Z5954,Z2358,Z2358⟩,⟨(R Z3226 u122 122),Z6659,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,Z6813,(R u65 Z30 65)⟩,⟨(R u79 Z750 79),Z4536,(R Z7335 u92 92),(R u79 Z750 79)⟩,⟨(R u36 Z1822 36),Z5261,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2550 49),Z6120,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3670,(R Z6909 u82 82),(R u65 Z227 65)⟩,⟨Z984,(R Z4800 u87 87),(R Z7676 u92 92),Z984⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5414 u22 22),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u102 Z2793 102),Z6262,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3882,(R Z7051 u82 82),(R u1 Z426 1)⟩,⟨(R u90 Z1268 90),(R (R Z4959 u76 76) u87 87),Z7804,(R u90 Z1268 90)⟩,⟨Z2204,Z5727,Z2204,Z2204⟩,⟨(R u127 Z3062 127),Z6540,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4204,(R Z7186 u82 82),(R u15 Z632 15)⟩,⟨(R u90 Z1532 90),(R Z5095 u87 87),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2384,Z5992,Z2384,Z2384⟩,⟨(R u127 Z3254 127),Z6690,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,Z6836,(R u65 Z63 65)⟩,⟨(R u15 Z767 15),Z4664,(R Z7429 u92 92),(R u15 Z767 15)⟩,⟨(R Z1894 u38 38),Z5303,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2633 113),Z6161,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3735,(R Z6972 u92 92),(R u102 Z277 102)⟩,⟨(R Z1044 u22 22),Z4853,Z7700,(R Z1044 u22 22)⟩,⟨Z2119,(R Z5460 u87 87),Z2119,Z2119⟩,⟨(R u127 Z2846 127),Z6310,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z470,Z4006,(R Z7114 u92 92),Z470⟩,⟨Z1356,(R Z5007 u76 76),(R Z7842 u122 122),Z1356⟩,⟨(R u36 Z2247 36),Z5749,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3151 127),Z6570,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z686,(R Z4269 u22 22),(R (R Z7235 u82 82) u92 92),Z686⟩,⟨Z1553,Z5145,Z1553,Z1553⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6024,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z6714 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3582,(R Z6855 u122 122),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4735 u22 22) u76 76),(R Z7622 u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1956 102),(R Z5340 u22 22),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2700,(R Z6194 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z305 15),Z3767,Z6999,(R u15 Z305 15)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4904 u76 76),Z7754,(R (R Z1123 u82 82) u88 88)⟩,⟨Z2144,(R Z5505 u87 87),Z2144,Z2144⟩,⟨(R u49 Z2917 49),Z6438,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4078 u76 76),Z7140,(R u15 Z513 15)⟩,⟨(R Z1419 u60 60),(R Z5047 u76 76),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2319,Z5844,Z2319,Z2319⟩,⟨Z3189,Z6611,Z3189,Z3189⟩⟩,⟨⟨Z709,(R Z4324 u87 87),(R Z7254 u82 82),Z709⟩,⟨(R (R Z1657 u88 88) u92 92),Z5191,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2509 49),(R Z6056 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,Z6738,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3432,(R Z6767 u92 92),(R u1 Z15 1)⟩,⟨(R u15 Z735 15),Z4440,(R Z7283 u82 82),(R u15 Z735 15)⟩,⟨(R u36 Z1773 36),Z5240,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2537 113),Z6095,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3642,Z6892,(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z971 24),Z4780,(R Z7655 u92 92),(R u24 Z971 24)⟩,⟨(R Z2002 u40 40),(R Z5397 u22 22),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6227 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u104 Z386 104),Z3849,Z7032,(R u104 Z386 104)⟩,⟨(R u24 Z1201 24),(R (R (R Z4937 u22 22) u76 76) u87 87),(R Z7786 u122 122),(R u24 Z1201 24)⟩,⟨Z2173,Z5651,Z2173,Z2173⟩,⟨(R u63 Z3030 63),(R (R Z6492 u92 92) u122 122),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z585,Z4170,Z7170,Z585⟩,⟨Z1496,(R Z5076 u22 22),Z1496,Z1496⟩,⟨Z2367,(R Z5962 u82 82),Z2367,Z2367⟩,⟨(R u63 Z3233 63),Z6667,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z35,Z3472,(R Z6820 u92 92),Z35⟩,⟨(R u79 Z754 79),Z4544,(R Z7341 u92 92),(R u79 Z754 79)⟩,⟨(R u36 Z1832 36),Z5267,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2573 113),Z6131,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3686,(R Z6914 u82 82),(R u65 Z239 65)⟩,⟨(R u24 Z988 24),(R Z4806 u87 87),(R Z7680 u92 92),(R u24 Z988 24)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5435 u87 87),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2797,Z6274,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z440 65),Z3930,Z7066,(R u65 Z440 65)⟩,⟨(R u90 Z1320 90),(R (R Z4965 u76 76) u87 87),Z7809,(R u90 Z1320 90)⟩,⟨Z2217,Z5732,Z2217,Z2217⟩,⟨(R u124 (R Z3118 u122 122) 124),Z6551,(R u124 (R Z3118 u122 122) 124),(R u124 (R Z3118 u122 122) 124)⟩⟩,⟨⟨(R u79 Z647 79),Z4228,(R Z7194 u82 82),(R u79 Z647 79)⟩,⟨Z1536,Z5116,Z1536,Z1536⟩,⟨(R u102 Z2389 102),Z5999,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3258 127),Z6696,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,Z6842,(R u65 Z70 65)⟩,⟨(R u79 Z787 79),Z4684,Z7448,(R u79 Z787 79)⟩,⟨(R u102 Z1900 102),Z5309,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2645,(R Z6166 u122 122),Z2645,Z2645⟩⟩,⟨⟨Z284,Z3746,(R Z6977 u92 92),Z284⟩,⟨Z1058,Z4858,(R Z7726 u122 122),Z1058⟩,⟨Z2131,(R Z5483 u87 87),Z2131,Z2131⟩,⟨(R u24 Z2863 24),Z6332,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R Z483 u26 26),Z4028,Z7118,(R Z483 u26 26)⟩,⟨Z1382,(R Z5032 u76 76),(R Z7848 u122 122),Z1382⟩,⟨Z2255,Z5824,Z2255,Z2255⟩,⟨(R u127 Z3162 127),Z6584,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z691,(R Z4288 u22 22),(R Z7240 u82 82),Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5173,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2467,Z6031,Z2467,Z2467⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6722,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,Z6869,(R u65 Z130 65)⟩,⟨(R Z887 u22 22),(R Z4744 u76 76),(R Z7632 u122 122),(R Z887 u22 22)⟩,⟨(R u102 Z1960 102),(R Z5348 u22 22),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2719 49),(R Z6199 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3774,Z7006,(R u15 Z318 15)⟩,⟨(R Z1127 u82 82),(R Z4914 u76 76),(R Z7758 u122 122),(R Z1127 u82 82)⟩,⟨Z2148,Z5594,Z2148,Z2148⟩,⟨(R u49 Z2932 49),(R Z6454 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4096 u76 76),(R Z7144 u122 122),(R u15 Z531 15)⟩,⟨Z1455,(R Z5053 u76 76),Z1455,Z1455⟩,⟨Z2340,Z5851,Z2340,Z2340⟩,⟨Z3197,Z6616,Z3197,Z3197⟩⟩,⟨⟨Z715,(R Z4328 u87 87),(R Z7259 u82 82),Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5197 u22 22),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),Z6062,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,Z6743,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,Z6776,(R u65 Z21 65)⟩,⟨(R u79 Z742 79),Z4460,(R Z7287 u82 82),(R u79 Z742 79)⟩,⟨Z1811,Z5246,Z1811,Z1811⟩,⟨(R u49 Z2542 49),(R Z6100 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3652,Z6897,(R u1 Z199 1)⟩,⟨(R u24 Z975 24),(R Z4786 u22 22),(R (R Z7659 u92 92) u122 122),(R u24 Z975 24)⟩,⟨(R u104 Z2010 104),(R Z5402 u22 22),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u102 Z2782 102),(R (R Z6232 u82 82) u122 122),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u104 Z397 104),Z3868,(R Z7037 u82 82),(R u104 Z397 104)⟩,⟨Z1247,(R (R Z4945 u22 22) u76 76),(R Z7790 u122 122),Z1247⟩,⟨(R Z2183 u122 122),Z5659,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 Z3037 63),Z6519,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z589,Z4180,(R Z7175 u82 82),Z589⟩,⟨Z1503,(R Z5082 u22 22),Z1503,Z1503⟩,⟨(R u102 Z2376 102),Z5972,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3244 63),(R Z6672 u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,(R Z6825 u92 92),(R u1 Z39 1)⟩,⟨(R u15 Z759 15),Z4632,Z7365,(R u15 Z759 15)⟩,⟨(R (R u36 Z1839 36) u40 40),Z5291,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u49 Z2598 49),Z6138,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3703,Z6927,(R Z268 u22 22)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z4810 u87 87),(R Z7685 u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2104,(R Z5442 u87 87),Z2104,Z2104⟩,⟨Z2806,Z6286,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z449 65),Z3982,(R Z7081 u122 122),(R u65 Z449 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R Z4987 u76 76),Z7813,(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨Z2230,Z5738,Z2230,Z2230⟩,⟨(R u124 (R Z3122 u92 92) 124),Z6556,(R u124 (R Z3122 u92 92) 124),(R u124 (R Z3122 u92 92) 124)⟩⟩,⟨⟨(R u79 Z658 79),Z4242,(R (R Z7226 u82 82) u122 122),(R u79 Z658 79)⟩,⟨Z1540,Z5131,Z1540,Z1540⟩,⟨(R u102 Z2394 102),Z6010,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3263 127),Z6702,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3553,Z6846,(R u1 Z92 1)⟩,⟨(R u79 Z794 79),Z4700,(R Z7587 u122 122),(R u79 Z794 79)⟩,⟨(R u102 Z1907 102),(R (R Z5316 u22 22) u87 87),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u124 Z2678 124),(R Z6172 u82 82),(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨(R u102 Z288 102),Z3758,Z6986,(R u102 Z288 102)⟩,⟨(R Z1071 u87 87),Z4886,Z7738,(R Z1071 u87 87)⟩,⟨Z2136,(R Z5491 u87 87),Z2136,Z2136⟩,⟨Z2886,(R Z6347 u122 122),Z2886,Z2886⟩⟩,⟨⟨Z492,Z4048,Z7129,Z492⟩,⟨(R Z1392 u92 92),(R Z5037 u76 76),(R Z7852 u122 122),(R Z1392 u92 92)⟩,⟨(R u124 Z2274 124),Z5832,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3166 127),Z6590,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z695,(R Z4300 u22 22),(R Z7245 u82 82),Z695⟩,⟨Z1606,Z5179,Z1606,Z1606⟩,⟨(R Z2478 u40 40),(R Z6036 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3300 127),Z6728,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3614,Z6875,(R u36 Z156 36)⟩,⟨Z922,(R Z4752 u22 22),(R Z7639 u92 92),Z922⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5358 u22 22),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2733 113),(R Z6204 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3814,Z7012,(R u79 Z335 79)⟩,⟨(R u24 Z1133 24),(R Z4918 u76 76),(R Z7762 u122 122),(R u24 Z1133 24)⟩,⟨Z2152,Z5604,Z2152,Z2152⟩,⟨(R u113 Z2956 113),(R Z6462 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4108 u76 76),(R Z7151 u122 122),(R u79 Z556 79)⟩,⟨Z1471,Z5060,Z1471,Z1471⟩,⟨Z2345,Z5857,Z2345,Z2345⟩,⟨Z3211,Z6623,Z3211,Z3211⟩⟩,⟨⟨Z719,(R Z4348 u87 87),(R Z7263 u82 82),Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5209 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2525 113),Z6067,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,(R Z6747 u122 122),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3395,(R Z6755 u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z726 15),(R Z4357 u87 87),(R Z7269 u82 82),(R u15 Z726 15)⟩,⟨(R u102 Z1755 102),(R Z5216 u87 87),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2530 113),Z6083,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z162,Z3620,(R Z6880 u122 122),Z162⟩,⟨Z963,Z4765,(R Z7647 u92 92),Z963⟩,⟨(R u102 Z1970 102),(R Z5367 u22 22),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2745 113),(R Z6216 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3829,Z7025,(R u24 Z356 24)⟩,⟨(R u24 Z1188 24),(R Z4926 u76 76),(R Z7767 u122 122),(R u24 Z1188 24)⟩,⟨Z2158,Z5635,Z2158,Z2158⟩,⟨(R Z2986 u60 60),(R Z6474 u92 92),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z573,(R Z4128 u22 22),(R Z7162 u122 122),Z573⟩,⟨Z1481,Z5067,Z1481,Z1481⟩,⟨Z2352,Z5867,Z2352,Z2352⟩,⟨Z3219,(R Z6628 u122 122),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3458,Z6785,(R u65 Z26 65)⟩,⟨(R u79 Z747 79),Z4524,(R (R Z7292 u82 82) u122 122),(R u79 Z747 79)⟩,⟨Z1817,Z5255,Z1817,Z1817⟩,⟨(R u49 Z2547 49),Z6108,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3665,(R Z6906 u82 82),(R u65 Z221 65)⟩,⟨(R u24 Z981 24),(R Z4795 u22 22),(R (R Z7666 u92 92) u122 122),(R u24 Z981 24)⟩,⟨(R u104 Z2064 104),(R Z5409 u22 22),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2790,Z6254,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z414 1),Z3879,(R Z7048 u82 82),(R u1 Z414 1)⟩,⟨(R u90 Z1264 90),(R (R Z4954 u76 76) u87 87),(R Z7795 u122 122),(R u90 Z1264 90)⟩,⟨Z2189,Z5702,Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z6536,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4192 u22 22),(R Z7183 u82 82),(R u15 Z620 15)⟩,⟨(R u90 Z1527 90),(R Z5089 u87 87),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2381,Z5986,Z2381,Z2381⟩,⟨(R u127 Z3251 127),(R Z6686 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,Z6830,(R u1 Z44 1)⟩,⟨(R u15 Z764 15),Z4652,(R Z7397 u122 122),(R u15 Z764 15)⟩,⟨Z1891,Z5299,Z1891,Z1891⟩,⟨(R u113 Z2623 113),Z6152,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3722,Z6966,(R (R Z273 u22 22) u38 38)⟩,⟨Z1023,Z4838,Z7693,Z1023⟩,⟨Z2112,(R Z5456 u87 87),Z2112,Z2112⟩,⟨(R u127 Z2834 127),(R Z6292 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z460,(R Z3992 u87 87),(R Z7110 u92 92),Z460⟩,⟨Z1345,(R Z5004 u76 76),Z7838,Z1345⟩,⟨Z2242,Z5744,Z2242,Z2242⟩,⟨(R u63 Z3127 63),(R Z6566 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z676,(R (R Z4255 u22 22) u87 87),(R (R Z7232 u82 82) u92 92),Z676⟩,⟨(R u90 Z1545 90),Z5142,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6018,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),(R Z6711 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,Z6852,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4728,Z7600,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5323 u22 22) u87 87),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u124 Z2688 124),(R (R Z6186 u82 82) u92 92),(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R u102 Z293 102),Z3763,Z6996,(R u102 Z293 102)⟩,⟨Z1111,Z4898,Z7745,Z1111⟩,⟨Z2141,(R Z5498 u87 87),Z2141,Z2141⟩,⟨(R Z2907 u88 88),Z6426,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4062 u76 76) u87 87),Z7135,(R u90 Z505 90)⟩,⟨Z1411,(R Z5043 u76 76),Z1411,Z1411⟩,⟨Z2313,Z5840,Z2313,Z2313⟩,⟨Z3185,(R Z6599 u122 122),Z3185,Z3185⟩⟩,⟨⟨Z704,(R Z4318 u87 87),(R Z7251 u82 82),Z704⟩,⟨(R (R Z1653 u88 88) u92 92),Z5186,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u104 Z2498 104),Z6050,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3321,Z6735,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R Z6761 u82 82),(R u1 Z8 1)⟩,⟨(R u15 Z731 15),(R Z4366 u87 87),(R Z7279 u82 82),(R u15 Z731 15)⟩,⟨(R u36 Z1770 36),Z5235,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2534 113),Z6090,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3637,(R Z6884 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨Z967,Z4771,(R (R Z7651 u92 92) u122 122),Z967⟩,⟨Z1990,(R Z5372 u22 22),Z1990,Z1990⟩,⟨Z2764,(R Z6222 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u24 Z370 24),Z3845,Z7029,(R u24 Z370 24)⟩,⟨(R u24 Z1192 24),(R Z4933 u76 76),Z7782,(R u24 Z1192 24)⟩,⟨Z2166,Z5644,Z2166,Z2166⟩,⟨(R Z2990 u26 26),(R Z6487 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z581,Z4160,Z7167,Z581⟩,⟨Z1492,Z5072,Z1492,Z1492⟩,⟨Z2360,Z5955,Z2360,Z2360⟩,⟨Z3227,Z6660,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R Z6817 u122 122),(R u65 Z31 65)⟩,⟨(R u79 Z751 79),Z4538,(R Z7338 u92 92),(R u79 Z751 79)⟩,⟨(R u36 Z1826 36),Z5262,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2551 49),(R Z6122 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,(R Z6911 u82 82),(R u65 Z232 65)⟩,⟨Z985,(R Z4801 u87 87),(R (R Z7677 u92 92) u122 122),Z985⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5416 u22 22),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2794,Z6263,Z2794,Z2794⟩⟩,⟨⟨Z429,Z3883,(R (R Z7052 u82 82) u122 122),Z429⟩,⟨(R u90 Z1271 90),(R (R Z4960 u76 76) u87 87),Z7806,(R u90 Z1271 90)⟩,⟨Z2211,Z5728,Z2211,Z2211⟩,⟨(R u127 Z3063 127),Z6546,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4210,(R (R Z7187 u82 82) u122 122),(R u15 Z634 15)⟩,⟨(R u90 Z1533 90),(R Z5098 u87 87),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u102 Z2385 102),Z5994,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3255 127),Z6691,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3519,(R Z6838 u122 122),(R u65 Z65 65)⟩,⟨(R u15 Z768 15),Z4672,(R Z7430 u92 92),(R u15 Z768 15)⟩,⟨(R Z1896 u38 38),Z5304,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2634 113),Z6162,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z281,Z3739,(R Z6973 u92 92),Z281⟩,⟨(R Z1046 u22 22),Z4854,Z7701,(R Z1046 u22 22)⟩,⟨Z2121,(R Z5461 u87 87),Z2121,Z2121⟩,⟨(R u127 Z2849 127),Z6312,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z472,Z4008,(R Z7115 u92 92),Z472⟩,⟨Z1364,(R Z5008 u76 76),Z7843,Z1364⟩,⟨Z2249,Z5751,Z2249,Z2249⟩,⟨(R u127 Z3152 127),Z6571,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z688,(R Z4270 u22 22),(R (R Z7236 u82 82) u92 92),Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5147,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6026 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R Z6719 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3585,Z6858,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4736 u76 76) u87 87),(R Z7626 u122 122),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1957 102),(R Z5341 u22 22),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2706 49),(R Z6195 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3769,(R Z7000 u122 122),(R u15 Z308 15)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4905 u22 22) u76 76),Z7755,(R (R Z1124 u82 82) u88 88)⟩,⟨Z2145,(R Z5507 u87 87),Z2145,Z2145⟩,⟨(R u49 Z2920 49),(R Z6446 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4080 u76 76),Z7141,(R u15 Z517 15)⟩,⟨(R (R Z1420 u26 26) u60 60),(R Z5048 u76 76),(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨Z2326,Z5846,Z2326,Z2326⟩,⟨Z3194,Z6612,Z3194,Z3194⟩⟩,⟨⟨Z710,(R Z4325 u87 87),(R Z7255 u82 82),Z710⟩,⟨Z1659,(R (R Z5193 u22 22) u87 87),Z1659,Z1659⟩,⟨(R u49 Z2510 49),Z6058,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,Z6739,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,Z6768,(R u1 Z18 1)⟩,⟨(R u15 Z737 15),Z4444,(R Z7284 u82 82),(R u15 Z737 15)⟩,⟨(R u36 Z1774 36),Z5241,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2539 113),Z6096,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3644,Z6893,(R (R Z193 u76 76) u100 100)⟩,⟨Z972,Z4781,(R Z7656 u92 92),Z972⟩,⟨(R u104 Z2004 104),(R Z5398 u22 22),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6228 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z390,Z3854,(R Z7033 u122 122),Z390⟩,⟨(R u24 Z1202 24),(R (R Z4939 u22 22) u76 76),Z7787,(R u24 Z1202 24)⟩,⟨Z2175,Z5655,Z2175,Z2175⟩,⟨(R u63 Z3031 63),Z6494,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z586,Z4172,(R Z7171 u122 122),Z586⟩,⟨Z1497,(R Z5077 u22 22),Z1497,Z1497⟩,⟨(R Z2369 u38 38),(R Z5963 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3235 63),Z6668,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,(R Z6821 u92 92),(R u1 Z36 1)⟩,⟨(R u79 Z755 79),Z4549,Z7349,(R u79 Z755 79)⟩,⟨(R u36 Z1833 36),Z5285,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2593 u82 82) u122 122),Z6132,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩⟩,⟨⟨Z244,Z3688,(R Z6915 u82 82),Z244⟩,⟨(R u24 Z989 24),(R Z4807 u87 87),(R (R Z7681 u92 92) u122 122),(R u24 Z989 24)⟩,⟨Z2083,(R Z5436 u87 87),Z2083,Z2083⟩,⟨(R u102 Z2798 102),Z6276,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3958,(R Z7067 u122 122),(R u65 Z441 65)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),(R Z4979 u76 76),Z7810,(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122)⟩,⟨Z2218,Z5734,Z2218,Z2218⟩,⟨(R u124 (R (R Z3119 u92 92) u122 122) 124),Z6552,(R u124 (R (R Z3119 u92 92) u122 122) 124),(R u124 (R (R Z3119 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u79 Z648 79),Z4232,(R Z7199 u82 82),(R u79 Z648 79)⟩,⟨(R u90 Z1537 90),Z5123,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨Z2390,Z6000,Z2390,Z2390⟩,⟨(R u127 Z3259 127),(R Z6698 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3536,Z6843,(R Z87 u82 82)⟩,⟨(R u79 Z788 79),Z4692,(R Z7488 u122 122),(R u79 Z788 79)⟩,⟨(R u102 Z1901 102),Z5311,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2647,(R Z6168 u122 122),Z2647,Z2647⟩⟩,⟨⟨Z285,Z3747,(R Z6978 u92 92),Z285⟩,⟨Z1059,Z4879,Z7733,Z1059⟩,⟨Z2133,(R Z5484 u87 87),Z2133,Z2133⟩,⟨(R u24 Z2872 24),Z6334,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z484 u26 26),Z4032,Z7123,(R Z484 u26 26)⟩,⟨(R Z1388 u92 92),(R Z5033 u76 76),Z7849,(R Z1388 u92 92)⟩,⟨(R u36 Z2257 36),Z5828,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u127 Z3163 127),Z6586,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z692,(R Z4293 u22 22),(R Z7242 u82 82),Z692⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5174,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2475 u40 40),Z6032,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6723,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨Z139,Z3596,Z6870,Z139⟩,⟨(R Z888 u26 26),(R Z4747 u76 76),(R Z7633 u92 92),(R Z888 u26 26)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5349 u22 22),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2727 113),(R Z6200 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3794,Z7007,(R u15 Z320 15)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4915 u76 76),Z7759,(R (R Z1128 u82 82) u88 88)⟩,⟨Z2149,Z5595,Z2149,Z2149⟩,⟨(R u113 Z2952 113),(R Z6455 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4098 u76 76),Z7146,(R u79 Z550 79)⟩,⟨Z1468,(R Z5055 u76 76),Z1468,Z1468⟩,⟨Z2342,Z5853,Z2342,Z2342⟩,⟨Z3198,Z6618,Z3198,Z3198⟩⟩,⟨⟨Z716,(R Z4338 u87 87),(R Z7260 u82 82),Z716⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5204 u22 22),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),Z6063,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,Z6744,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,Z6777,(R u65 Z22 65)⟩,⟨(R u79 Z743 79),Z4472,(R Z7288 u82 82),(R u79 Z743 79)⟩,⟨(R Z1812 u100 100),Z5247,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2543 49),(R Z6102 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3654,Z6899,(R u1 Z200 1)⟩,⟨(R u24 Z976 24),(R Z4787 u22 22),(R Z7661 u92 92),(R u24 Z976 24)⟩,⟨Z2029,(R Z5404 u22 22),Z2029,Z2029⟩,⟨Z2783,Z6234,Z2783,Z2783⟩⟩,⟨⟨(R Z400 u88 88),Z3873,(R (R Z7041 u82 82) u92 92),(R Z400 u88 88)⟩,⟨(R Z1257 u26 26),(R (R Z4946 u22 22) u76 76),Z7791,(R Z1257 u26 26)⟩,⟨(R Z2185 u122 122),Z5660,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6522,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z590,Z4188,(R (R Z7176 u82 82) u92 92),Z590⟩,⟨Z1504,(R Z5083 u22 22),Z1504,Z1504⟩,⟨Z2377,Z5978,Z2377,Z2377⟩,⟨(R u63 Z3247 63),Z6675,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R Z6826 u92 92),(R u1 Z40 1)⟩,⟨(R u15 Z760 15),Z4634,Z7374,(R u15 Z760 15)⟩,⟨(R (R u36 Z1840 36) u40 40),Z5292,(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨(R u49 Z2608 49),Z6139,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3704,Z6928,(R Z269 u38 38)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4812 u87 87),(R (R Z7686 u92 92) u122 122),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2105,(R Z5443 u87 87),Z2105,Z2105⟩,⟨(R u63 Z2814 63),Z6287,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3984,Z7101,(R u65 Z450 65)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),(R Z4988 u76 76),(R Z7814 u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122)⟩,⟨Z2236,Z5739,Z2236,Z2236⟩,⟨(R u124 (R (R Z3123 u92 92) u122 122) 124),Z6558,(R u124 (R (R Z3123 u92 92) u122 122) 124),(R u124 (R (R Z3123 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u79 Z659 79),Z4244,(R (R Z7227 u82 82) u92 92),(R u79 Z659 79)⟩,⟨Z1541,Z5134,Z1541,Z1541⟩,⟨Z2397,Z6012,Z2397,Z2397⟩,⟨Z3264,Z6703,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3555,(R Z6847 u122 122),(R u1 Z100 1)⟩,⟨(R Z810 u76 76),Z4708,Z7588,(R Z810 u76 76)⟩,⟨Z1911,(R (R Z5319 u22 22) u87 87),Z1911,Z1911⟩,⟨Z2680,(R Z6174 u82 82),Z2680,Z2680⟩⟩,⟨⟨(R u102 Z289 102),Z3759,Z6987,(R u102 Z289 102)⟩,⟨(R Z1072 u87 87),Z4890,Z7739,(R Z1072 u87 87)⟩,⟨Z2137,(R Z5493 u87 87),Z2137,Z2137⟩,⟨(R u104 Z2891 104),(R Z6348 u122 122),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4052 u76 76),Z7131,(R u90 Z495 90)⟩,⟨Z1393,(R Z5038 u76 76),Z1393,Z1393⟩,⟨(R u124 Z2280 124),Z5834,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3175,Z6594,Z3175,Z3175⟩⟩,⟨⟨Z696,(R Z4301 u22 22),(R Z7246 u82 82),Z696⟩,⟨(R u24 Z1617 24),Z5180,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2479 u40 40),Z6038,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3317,Z6729,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z158,Z3615,Z6876,Z158⟩,⟨Z940,(R Z4753 u87 87),(R (R Z7642 u92 92) u122 122),Z940⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5360 u22 22),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2738 113),(R Z6210 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3816,Z7014,(R u79 Z341 79)⟩,⟨(R u24 Z1135 24),(R Z4920 u76 76),Z7763,(R u24 Z1135 24)⟩,⟨Z2153,Z5605,Z2153,Z2153⟩,⟨(R u113 Z2958 113),(R Z6463 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4110 u76 76),Z7158,(R u79 Z557 79)⟩,⟨Z1473,Z5061,Z1473,Z1473⟩,⟨Z2347,Z5859,Z2347,Z2347⟩,⟨Z3212,Z6624,Z3212,Z3212⟩⟩,⟨⟨Z720,(R Z4350 u87 87),(R (R Z7264 u82 82) u122 122),Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5210 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2526 113),Z6070,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R Z6748 u82 82),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3397,(R Z6756 u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z727 15),(R Z4358 u87 87),(R Z7270 u82 82),(R u15 Z727 15)⟩,⟨(R u102 Z1756 102),(R Z5218 u87 87),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2531 113),Z6086,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z173,Z3632,Z6881,Z173⟩,⟨(R Z964 u87 87),Z4767,(R Z7648 u92 92),(R Z964 u87 87)⟩,⟨(R u102 Z1975 102),(R Z5368 u22 22),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2750,(R Z6218 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u24 Z359 24),Z3830,(R Z7026 u122 122),(R u24 Z359 24)⟩,⟨(R u24 Z1189 24),(R Z4929 u76 76),(R Z7768 u122 122),(R u24 Z1189 24)⟩,⟨Z2159,Z5639,Z2159,Z2159⟩,⟨(R (R Z2987 u26 26) u60 60),(R Z6476 u92 92),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨Z577,(R Z4130 u87 87),Z7163,Z577⟩,⟨Z1482,Z5068,Z1482,Z1482⟩,⟨Z2354,Z5870,Z2354,Z2354⟩,⟨(R Z3224 u122 122),Z6656,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3460,Z6808,(R u65 Z27 65)⟩,⟨(R u79 Z748 79),Z4528,(R Z7331 u122 122),(R u79 Z748 79)⟩,⟨(R u36 Z1820 36),Z5257,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2548 49),Z6110,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3666,(R Z6907 u82 82),(R u65 Z225 65)⟩,⟨(R u24 Z982 24),(R Z4796 u22 22),(R Z7673 u92 92),(R u24 Z982 24)⟩,⟨(R u104 Z2065 104),(R Z5411 u22 22),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u102 Z2791 102),Z6256,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3880,(R Z7049 u82 82),(R u1 Z415 1)⟩,⟨(R u90 Z1265 90),(R (R Z4955 u76 76) u87 87),(R Z7796 u122 122),(R u90 Z1265 90)⟩,⟨Z2191,Z5704,Z2191,Z2191⟩,⟨(R u127 Z3057 127),Z6538,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4194 u87 87),(R Z7184 u82 82),(R u15 Z621 15)⟩,⟨Z1528,(R Z5090 u87 87),Z1528,Z1528⟩,⟨(R u102 Z2382 102),Z5990,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3252 127),(R Z6687 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,Z6834,(R u1 Z45 1)⟩,⟨(R u15 Z765 15),Z4656,(R Z7422 u122 122),(R u15 Z765 15)⟩,⟨(R Z1892 u38 38),Z5300,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2624 113),Z6155,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z275,Z3724,(R Z6970 u122 122),Z275⟩,⟨Z1037,Z4846,Z7694,Z1037⟩,⟨Z2113,(R Z5457 u87 87),Z2113,Z2113⟩,⟨(R u127 Z2837 127),(R Z6302 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z463,Z4000,(R Z7112 u92 92),Z463⟩,⟨Z1349,(R Z5005 u76 76),(R Z7839 u122 122),Z1349⟩,⟨Z2243,Z5746,Z2243,Z2243⟩,⟨(R u63 Z3128 63),(R Z6567 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z678,(R (R Z4256 u22 22) u87 87),(R (R Z7233 u82 82) u92 92),Z678⟩,⟨Z1546,Z5143,Z1546,Z1546⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6022,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R Z6712 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,Z6853,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4733 u76 76),(R Z7604 u122 122),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5324 u22 22) u87 87),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u124 Z2691 124),(R (R Z6188 u82 82) u92 92),(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨Z294,Z3764,Z6997,Z294⟩,⟨Z1112,Z4900,Z7746,Z1112⟩,⟨Z2142,(R Z5499 u87 87),Z2142,Z2142⟩,⟨Z2912,Z6430,Z2912,Z2912⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4064 u76 76) u87 87),(R Z7136 u122 122),(R Z507 u76 76)⟩,⟨(R (R Z1416 u26 26) u60 60),(R Z5044 u76 76),(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨Z2316,Z5842,Z2316,Z2316⟩,⟨Z3187,(R Z6600 u122 122),Z3187,Z3187⟩⟩,⟨⟨Z705,(R Z4320 u87 87),(R Z7252 u82 82),Z705⟩,⟨(R (R Z1654 u88 88) u92 92),Z5187,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u104 Z2500 104),(R Z6054 u92 92),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3322,(R Z6736 u92 92),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R Z6762 u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z732 15),(R Z4368 u87 87),(R Z7281 u82 82),(R u15 Z732 15)⟩,⟨(R u36 Z1771 36),Z5236,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2535 113),Z6091,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3639,(R Z6889 u92 92),(R Z190 u100 100)⟩,⟨(R Z969 u87 87),Z4773,(R Z7652 u92 92),(R Z969 u87 87)⟩,⟨(R Z1998 u40 40),(R Z5393 u22 22),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2775 u22 22),(R Z6223 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z375 u40 40),Z3847,(R Z7030 u122 122),(R Z375 u40 40)⟩,⟨(R u24 Z1199 24),(R Z4934 u76 76),Z7783,(R u24 Z1199 24)⟩,⟨Z2169,Z5647,Z2169,Z2169⟩,⟨(R (R Z2991 u26 26) u60 60),(R Z6488 u92 92),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨Z582,Z4164,Z7168,Z582⟩,⟨Z1494,(R (R Z5073 u22 22) u87 87),Z1494,Z1494⟩,⟨Z2361,Z5958,Z2361,Z2361⟩,⟨(R Z3228 u122 122),Z6662,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R Z6818 u92 92),(R u65 Z32 65)⟩,⟨(R u79 Z752 79),Z4540,(R Z7339 u92 92),(R u79 Z752 79)⟩,⟨(R u36 Z1827 36),Z5264,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2568 113),(R Z6124 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3683,(R Z6912 u82 82),(R u65 Z237 65)⟩,⟨Z986,(R Z4802 u87 87),(R Z7678 u92 92),Z986⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5431 u87 87),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u102 Z2795 102),Z6270,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R Z7056 u92 92),(R u65 Z434 65)⟩,⟨Z1280,(R (R Z4962 u76 76) u87 87),(R Z7807 u122 122),Z1280⟩,⟨Z2212,Z5729,Z2212,Z2212⟩,⟨(R u124 Z3105 124),Z6547,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u79 Z645 79),Z4212,(R (R Z7190 u82 82) u92 92),(R u79 Z645 79)⟩,⟨Z1534,(R Z5099 u87 87),Z1534,Z1534⟩,⟨Z2387,Z5996,Z2387,Z2387⟩,⟨(R u127 Z3256 127),Z6694,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,Z6839,(R u65 Z66 65)⟩,⟨Z784,Z4676,(R (R Z7433 u92 92) u122 122),Z784⟩,⟨Z1897,Z5306,Z1897,Z1897⟩,⟨(R u113 Z2635 113),Z6163,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3742,(R Z6974 u92 92),(R u102 Z282 102)⟩,⟨(R Z1048 u22 22),Z4855,Z7702,(R Z1048 u22 22)⟩,⟨Z2128,(R Z5463 u87 87),Z2128,Z2128⟩,⟨(R Z2855 u87 87),Z6314,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨Z474,Z4020,(R Z7116 u92 92),Z474⟩,⟨Z1366,(R Z5009 u76 76),Z7844,Z1366⟩,⟨(R u36 Z2251 36),Z5817,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3153 127),Z6578,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z689,(R Z4271 u22 22),(R (R (R Z7237 u82 82) u92 92) u122 122),Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5168,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6027 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),Z6720,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,Z6860,(R u65 Z128 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4738 u76 76),(R Z7629 u122 122),(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 Z1958 102),(R Z5345 u22 22),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2707 49),(R Z6196 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3771,Z7004,(R u15 Z309 15)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4906 u76 76) u87 87),Z7756,(R (R Z1125 u82 82) u88 88)⟩,⟨Z2146,Z5587,Z2146,Z2146⟩,⟨(R u49 Z2921 49),(R Z6448 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4092 u76 76),Z7142,(R u15 Z518 15)⟩,⟨Z1447,(R Z5050 u76 76),Z1447,Z1447⟩,⟨Z2338,Z5847,Z2338,Z2338⟩,⟨Z3195,Z6614,Z3195,Z3195⟩⟩,⟨⟨Z711,(R Z4326 u87 87),(R (R Z7256 u82 82) u122 122),Z711⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5195 u22 22),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2511 49),Z6059,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,Z6740,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z6773,(R u65 Z19 65)⟩,⟨(R u15 Z739 15),Z4458,(R Z7285 u82 82),(R u15 Z739 15)⟩,⟨Z1782,Z5243,Z1782,Z1782⟩,⟨(R u113 Z2540 113),(R Z6098 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z194,Z3649,Z6895,Z194⟩,⟨Z973,Z4783,(R Z7657 u92 92),Z973⟩,⟨(R u104 Z2006 104),(R Z5399 u22 22),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6230 u82 82) u122 122),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u104 Z392 104),Z3861,Z7034,(R u104 Z392 104)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R Z4941 u22 22) u76 76),Z7788,(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2177,Z5656,Z2177,Z2177⟩,⟨(R u63 Z3035 63),Z6496,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z587,Z4174,(R Z7172 u122 122),Z587⟩,⟨Z1499,(R Z5080 u22 22),Z1499,Z1499⟩,⟨(R Z2370 u38 38),(R Z5964 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3237 63),(R Z6670 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R Z6823 u92 92),(R u1 Z37 1)⟩,⟨(R u79 Z757 79),Z4551,Z7358,(R u79 Z757 79)⟩,⟨(R u36 Z1834 36),Z5288,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2594,Z6134,Z2594,Z2594⟩⟩,⟨⟨Z247,Z3697,(R (R Z6916 u82 82) u122 122),Z247⟩,⟨Z990,(R Z4808 u87 87),(R Z7683 u92 92),Z990⟩,⟨Z2084,(R Z5439 u87 87),Z2084,Z2084⟩,⟨(R u102 Z2799 102),Z6278,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3976 u76 76),(R Z7070 u92 92),(R u65 Z446 65)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),(R Z4980 u76 76),(R Z7811 u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨Z2219,Z5735,Z2219,Z2219⟩,⟨(R u124 (R (R Z3120 u92 92) u122 122) 124),Z6554,(R u124 (R (R Z3120 u92 92) u122 122) 124),(R u124 (R (R Z3120 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4236,(R Z7217 u82 82),(R u79 Z656 79)⟩,⟨(R u90 Z1538 90),Z5124,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u102 Z2391 102),Z6006,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3260 127),(R Z6699 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z88,Z3540,Z6844,Z88⟩,⟨(R u79 Z792 79),Z4694,(R Z7572 u92 92),(R u79 Z792 79)⟩,⟨(R u102 Z1905 102),(R (R Z5314 u22 22) u87 87),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u36 Z2666 36),(R Z6170 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u102 Z286 102),Z3749,(R Z6980 u92 92),(R u102 Z286 102)⟩,⟨Z1069,Z4883,Z7736,Z1069⟩,⟨Z2134,(R Z5487 u87 87),Z2134,Z2134⟩,⟨(R u24 Z2874 24),Z6338,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R Z485 u26 26),Z4036,(R Z7127 u122 122),(R Z485 u26 26)⟩,⟨(R Z1389 u92 92),(R Z5035 u76 76),(R Z7850 u122 122),(R Z1389 u92 92)⟩,⟨(R u36 Z2260 36),Z5829,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u127 Z3164 127),Z6587,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z693,(R Z4296 u22 22),(R Z7243 u82 82),Z693⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5175,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2476 u40 40),(R Z6034 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z6726,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3601,(R Z6873 u122 122),Z141⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4748 u76 76),(R Z7634 u92 92),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5352 u22 22),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2731 113),(R Z6202 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3810,(R Z7008 u122 122),(R u79 Z328 79)⟩,⟨(R u24 Z1130 24),(R Z4916 u76 76),Z7760,(R u24 Z1130 24)⟩,⟨Z2150,Z5601,Z2150,Z2150⟩,⟨(R u113 Z2953 113),(R Z6456 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4100 u76 76),Z7148,(R u79 Z551 79)⟩,⟨Z1469,(R Z5057 u22 22),Z1469,Z1469⟩,⟨Z2343,Z5854,Z2343,Z2343⟩,⟨Z3200,Z6619,Z3200,Z3200⟩⟩,⟨⟨Z717,(R Z4340 u87 87),(R Z7261 u82 82),Z717⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5205 u22 22),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2518 49),Z6064,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3355,Z6745,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R Z6778 u122 122),(R u65 Z23 65)⟩,⟨(R u79 Z744 79),Z4488,(R (R Z7289 u82 82) u122 122),(R u79 Z744 79)⟩,⟨(R Z1813 u100 100),Z5250,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2544 49),(R Z6103 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3656,(R Z6900 u122 122),(R u1 Z201 1)⟩,⟨(R u24 Z977 24),(R Z4788 u22 22),(R Z7662 u92 92),(R u24 Z977 24)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5405 u22 22),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u102 Z2787 102),Z6242,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z406,Z3874,(R Z7043 u82 82),Z406⟩,⟨(R Z1259 u26 26),(R (R Z4948 u22 22) u76 76),Z7792,(R Z1259 u26 26)⟩,⟨(R Z2186 u122 122),Z5662,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6526,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z591,(R Z4189 u22 22),(R Z7178 u82 82),Z591⟩,⟨Z1510,(R Z5084 u22 22),Z1510,Z1510⟩,⟨Z2378,Z5980,Z2378,Z2378⟩,⟨(R u127 Z3248 127),Z6676,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R Z6827 u92 92),(R u1 Z41 1)⟩,⟨(R u15 Z761 15),Z4636,(R Z7376 u122 122),(R u15 Z761 15)⟩,⟨(R (R u36 Z1843 36) u40 40),Z5294,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u49 Z2610 49),Z6140,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3710,Z6929,(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4827,(R (R Z7687 u92 92) u122 122),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2107,(R Z5447 u87 87),Z2107,Z2107⟩,⟨(R u63 Z2815 63),Z6288,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3986 u22 22),(R Z7106 u122 122),(R u65 Z452 65)⟩,⟨Z1341,(R Z4990 u76 76),(R Z7817 u122 122),Z1341⟩,⟨Z2238,Z5740,Z2238,Z2238⟩,⟨Z3124,Z6562,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),Z4252,(R (R Z7228 u82 82) u92 92),(R u79 Z660 79)⟩,⟨Z1542,Z5135,Z1542,Z1542⟩,⟨Z2401,Z6014,Z2401,Z2401⟩,⟨(R u63 Z3266 63),(R Z6706 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3559,Z6848,(R u1 Z102 1)⟩,⟨Z811,Z4710,Z7591,Z811⟩,⟨Z1923,(R (R Z5320 u22 22) u87 87),Z1923,Z1923⟩,⟨(R u124 Z2682 124),(R Z6176 u82 82),(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨Z290,Z3760,Z6992,Z290⟩,⟨Z1074,Z4891,(R Z7740 u122 122),Z1074⟩,⟨Z2138,(R Z5494 u87 87),Z2138,Z2138⟩,⟨(R u104 Z2897 104),(R Z6404 u92 92),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4056 u76 76),Z7132,(R u90 Z502 90)⟩,⟨Z1399,(R Z5039 u76 76),Z1399,Z1399⟩,⟨(R (R Z2290 u76 76) u100 100),Z5836,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3177,Z6595,Z3177,Z3177⟩⟩,⟨⟨Z697,(R Z4302 u22 22),(R (R Z7247 u82 82) u122 122),Z697⟩,⟨(R u24 Z1623 24),Z5182,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u104 Z2491 104),Z6039,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3318,(R Z6730 u122 122),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3616,(R Z6877 u122 122),(R u36 Z159 36)⟩,⟨Z941,Z4757,(R Z7643 u92 92),Z941⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5362 u22 22),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2739 113),(R Z6212 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3817,(R Z7015 u122 122),(R u79 Z344 79)⟩,⟨(R u24 Z1136 24),(R (R Z4921 u22 22) u76 76),Z7764,(R u24 Z1136 24)⟩,⟨Z2154,Z5607,Z2154,Z2154⟩,⟨(R Z2961 u122 122),(R Z6464 u92 92),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4112 u76 76),Z7159,(R Z562 u76 76)⟩,⟨Z1478,Z5062,Z1478,Z1478⟩,⟨Z2348,Z5861,Z2348,Z2348⟩,⟨Z3213,(R Z6625 u122 122),Z3213,Z3213⟩⟩,⟨⟨Z721,(R Z4352 u87 87),(R Z7266 u82 82),Z721⟩,⟨Z1712,(R Z5211 u87 87),Z1712,Z1712⟩,⟨(R u113 Z2527 113),Z6071,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3376,(R Z6749 u82 82),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3403,(R Z6759 u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z728 15),(R Z4359 u87 87),(R (R Z7271 u82 82) u122 122),(R u15 Z728 15)⟩,⟨(R Z1762 u100 100),(R Z5219 u87 87),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2532 113),Z6087,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z179,Z3633,(R Z6882 u122 122),Z179⟩,⟨(R Z965 u87 87),(R Z4768 u22 22),(R Z7649 u92 92),(R Z965 u87 87)⟩,⟨Z1977,(R Z5369 u22 22),Z1977,Z1977⟩,⟨Z2753,(R Z6219 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u24 Z365 24),Z3831,Z7027,(R u24 Z365 24)⟩,⟨(R u24 Z1190 24),(R Z4930 u76 76),Z7771,(R u24 Z1190 24)⟩,⟨Z2163,Z5640,Z2163,Z2163⟩,⟨(R (R Z2988 u26 26) u60 60),(R Z6478 u92 92),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨Z579,(R Z4132 u87 87),Z7165,Z579⟩,⟨Z1490,Z5069,Z1490,Z1490⟩,⟨Z2355,Z5891,Z2355,Z2355⟩,⟨(R Z3225 u122 122),Z6658,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,Z6809,(R u65 Z28 65)⟩,⟨(R u79 Z749 79),Z4532,(R Z7333 u92 92),(R u79 Z749 79)⟩,⟨(R u36 Z1821 36),Z5260,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2549 49),Z6112,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3668,(R Z6908 u82 82),(R u65 Z226 65)⟩,⟨(R u24 Z983 24),(R Z4798 u22 22),(R Z7674 u92 92),(R u24 Z983 24)⟩,⟨(R u104 Z2066 104),(R Z5412 u22 22),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2792,Z6260,Z2792,Z2792⟩⟩,⟨⟨(R u1 Z424 1),Z3881,(R Z7050 u82 82),(R u1 Z424 1)⟩,⟨(R u90 Z1267 90),(R (R Z4958 u76 76) u87 87),Z7803,(R u90 Z1267 90)⟩,⟨Z2203,Z5706,Z2203,Z2203⟩,⟨(R u127 Z3061 127),Z6539,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4196 u87 87),(R Z7185 u82 82),(R u15 Z622 15)⟩,⟨(R u90 Z1531 90),(R Z5091 u87 87),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u102 Z2383 102),Z5991,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3253 127),(R Z6688 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,Z6835,(R u65 Z62 65)⟩,⟨(R u15 Z766 15),Z4660,(R Z7424 u92 92),(R u15 Z766 15)⟩,⟨(R Z1893 u38 38),Z5302,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2632 113),Z6156,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z276,Z3733,(R Z6971 u92 92),Z276⟩,⟨Z1038,Z4852,(R Z7696 u122 122),Z1038⟩,⟨Z2115,(R Z5458 u87 87),Z2115,Z2115⟩,⟨(R u127 Z2840 127),Z6306,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z466,Z4004,(R Z7113 u92 92),Z466⟩,⟨Z1350,(R Z5006 u76 76),(R Z7841 u122 122),Z1350⟩,⟨(R u36 Z2244 36),Z5747,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3140 63),(R Z6568 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z680,(R Z4264 u22 22),(R (R Z7234 u82 82) u92 92),Z680⟩,⟨Z1550,Z5144,Z1550,Z1550⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6023,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),Z6713,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3581,Z6854,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4734 u76 76),(R Z7611 u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1955 102),(R (R Z5326 u22 22) u87 87),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2696 u100 100),(R Z6190 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z300,Z3765,Z6998,Z300⟩,⟨Z1122,Z4902,(R Z7747 u122 122),Z1122⟩,⟨Z2143,(R Z5503 u87 87),Z2143,Z2143⟩,⟨(R u49 Z2914 49),Z6434,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z512,(R Z4072 u76 76),Z7137,Z512⟩,⟨(R (R Z1418 u26 26) u60 60),(R Z5046 u76 76),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2318,Z5843,Z2318,Z2318⟩,⟨Z3188,Z6607,Z3188,Z3188⟩⟩,⟨⟨Z708,(R Z4322 u87 87),(R Z7253 u82 82),Z708⟩,⟨(R Z1656 u88 88),Z5189,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2503,(R Z6055 u92 92),Z2503,Z2503⟩,⟨Z3323,Z6737,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,(R (R Z6763 u82 82) u122 122),(R u1 Z12 1)⟩,⟨(R u15 Z734 15),Z4428,(R (R Z7282 u82 82) u122 122),(R u15 Z734 15)⟩,⟨(R u36 Z1772 36),Z5239,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2536 113),Z6094,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3641,Z6891,(R (R Z191 u76 76) u100 100)⟩,⟨Z970,Z4777,(R Z7654 u92 92),Z970⟩,⟨(R Z2001 u40 40),(R Z5394 u22 22),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6226 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u104 Z383 104),Z3848,Z7031,(R u104 Z383 104)⟩,⟨(R u24 Z1200 24),(R Z4936 u76 76),Z7785,(R u24 Z1200 24)⟩,⟨Z2171,Z5649,Z2171,Z2171⟩,⟨Z3018,(R (R Z6490 u92 92) u122 122),Z3018,Z3018⟩⟩,⟨⟨Z584,Z4168,(R Z7169 u122 122),Z584⟩,⟨Z1495,(R Z5075 u22 22),Z1495,Z1495⟩,⟨Z2364,Z5960,Z2364,Z2364⟩,⟨(R Z3229 u122 122),Z6665,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R Z6819 u92 92),(R u65 Z34 65)⟩,⟨(R u79 Z753 79),Z4542,(R Z7340 u92 92),(R u79 Z753 79)⟩,⟨(R u36 Z1828 36),Z5265,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2570 113),Z6130,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3684,(R Z6913 u82 82),(R u65 Z238 65)⟩,⟨(R u24 Z987 24),(R Z4805 u87 87),(R Z7679 u92 92),(R u24 Z987 24)⟩,⟨(R u104 Z2076 104),(R Z5432 u87 87),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u102 Z2796 102),Z6272,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3915 u87 87),Z7064,(R u65 Z437 65)⟩,⟨Z1287,(R (R Z4963 u76 76) u87 87),Z7808,Z1287⟩,⟨Z2214,Z5731,Z2214,Z2214⟩,⟨(R u124 Z3114 124),Z6548,(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u79 Z646 79),Z4224,(R Z7192 u82 82),(R u79 Z646 79)⟩,⟨Z1535,(R Z5101 u87 87),Z1535,Z1535⟩,⟨(R u102 Z2388 102),Z5998,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3257 127),Z6695,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3524,Z6840,(R u65 Z68 65)⟩,⟨(R u79 Z786 79),Z4680,Z7439,(R u79 Z786 79)⟩,⟨(R u102 Z1899 102),Z5307,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2636 113),Z6164,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3745,(R Z6976 u92 92),(R u102 Z283 102)⟩,⟨Z1057,Z4856,(R Z7704 u122 122),Z1057⟩,⟨Z2130,(R Z5482 u87 87),Z2130,Z2130⟩,⟨Z2859,Z6318,Z2859,Z2859⟩⟩,⟨⟨(R Z482 u26 26),Z4024,(R (R Z7117 u92 92) u122 122),(R Z482 u26 26)⟩,⟨Z1381,(R Z5011 u76 76),(R Z7845 u122 122),Z1381⟩,⟨(R u36 Z2253 36),Z5819,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3154 127),Z6580,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z690,(R Z4272 u22 22),(R Z7238 u82 82),Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5171,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,(R Z6028 u122 122),Z2454,Z2454⟩,⟨(R u127 Z3294 127),Z6721,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R Z6862 u122 122),(R u65 Z129 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4740 u76 76),(R Z7631 u122 122),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z1959 102),(R Z5346 u22 22),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2713 49),(R Z6198 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3773,Z7005,(R u15 Z315 15)⟩,⟨(R Z1126 u88 88),(R Z4910 u76 76),Z7757,(R Z1126 u88 88)⟩,⟨Z2147,Z5592,Z2147,Z2147⟩,⟨(R u49 Z2929 49),(R Z6450 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4094 u76 76),Z7143,(R u15 Z519 15)⟩,⟨Z1452,(R Z5051 u76 76),Z1452,Z1452⟩,⟨Z2339,Z5849,Z2339,Z2339⟩,⟨Z3196,Z6615,Z3196,Z3196⟩⟩,⟨⟨Z714,(R Z4327 u87 87),(R Z7257 u82 82),Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5196 u22 22),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2512 49),Z6061,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3327,Z6742,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,Z6774,(R u65 Z20 65)⟩,⟨(R u15 Z741 15),Z4459,(R (R Z7286 u82 82) u122 122),(R u15 Z741 15)⟩,⟨Z1791,Z5244,Z1791,Z1791⟩,⟨Z2541,(R Z6099 u122 122),Z2541,Z2541⟩⟩,⟨⟨(R u1 Z195 1),Z3651,Z6896,(R u1 Z195 1)⟩,⟨Z974,(R (R Z4784 u22 22) u87 87),(R Z7658 u92 92),Z974⟩,⟨(R u104 Z2009 104),(R Z5400 u22 22),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2781,(R (R Z6231 u82 82) u122 122),Z2781,Z2781⟩⟩,⟨⟨(R u104 Z394 104),Z3866,(R Z7036 u122 122),(R u104 Z394 104)⟩,⟨Z1235,(R (R Z4944 u22 22) u76 76),Z7789,Z1235⟩,⟨Z2180,Z5657,Z2180,Z2180⟩,⟨(R u63 Z3036 63),Z6512,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z588,Z4176,(R Z7173 u82 82),Z588⟩,⟨Z1500,(R Z5081 u22 22),Z1500,Z1500⟩,⟨(R Z2372 u38 38),Z5966,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3241 63),(R Z6671 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R Z6824 u92 92),(R u1 Z38 1)⟩,⟨Z758,Z4552,Z7359,Z758⟩,⟨(R u36 Z1838 36),Z5289,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2597 49),Z6136,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z249,Z3701,(R Z6920 u92 92),Z249⟩,⟨Z1006,(R Z4809 u87 87),(R (R Z7684 u92 92) u122 122),Z1006⟩,⟨Z2095,(R Z5440 u87 87),Z2095,Z2095⟩,⟨Z2801,Z6280,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z447 65),Z3980,Z7072,(R u65 Z447 65)⟩,⟨(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R Z4984 u76 76),Z7812,(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122)⟩,⟨Z2224,Z5737,Z2224,Z2224⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z6555,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u79 Z657 79),Z4240,(R Z7222 u82 82),(R u79 Z657 79)⟩,⟨(R u90 Z1539 90),Z5127,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u102 Z2392 102),Z6008,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3261 127),(R Z6700 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,Z6845,(R u1 Z91 1)⟩,⟨(R u79 Z793 79),Z4696,(R Z7573 u92 92),(R u79 Z793 79)⟩,⟨(R u102 Z1906 102),(R (R Z5315 u22 22) u87 87),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2669 u60 60),(R Z6171 u82 82),(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨Z287,Z3756,(R (R Z6981 u92 92) u122 122),Z287⟩,⟨(R Z1070 u87 87),Z4885,Z7737,(R Z1070 u87 87)⟩,⟨Z2135,(R Z5490 u87 87),Z2135,Z2135⟩,⟨(R Z2880 u40 40),Z6342,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u90 Z491 90),Z4040,Z7128,(R u90 Z491 90)⟩,⟨(R Z1390 u92 92),(R Z5036 u76 76),(R Z7851 u122 122),(R Z1390 u92 92)⟩,⟨(R u124 Z2271 124),Z5831,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u127 Z3165 127),Z6588,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z694,(R Z4298 u22 22),(R Z7244 u82 82),Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5177,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2477,(R Z6035 u82 82),Z2477,Z2477⟩,⟨(R u127 Z3299 127),Z6727,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3613,Z6874,(R u36 Z150 36)⟩,⟨Z917,Z4751,(R Z7638 u92 92),Z917⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5357 u22 22),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2732 113),(R Z6203 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3813,Z7010,(R u79 Z331 79)⟩,⟨(R u24 Z1132 24),(R Z4917 u76 76),Z7761,(R u24 Z1132 24)⟩,⟨Z2151,Z5602,Z2151,Z2151⟩,⟨(R u113 Z2955 113),(R Z6460 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4106 u76 76),Z7150,(R u79 Z555 79)⟩,⟨Z1470,(R Z5058 u87 87),Z1470,Z1470⟩,⟨Z2344,Z5856,Z2344,Z2344⟩,⟨Z3201,Z6622,Z3201,Z3201⟩⟩,⟨⟨Z718,(R Z4344 u87 87),(R Z7262 u82 82),Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5207 u22 22),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6066,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,Z6746,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R Z6781 u92 92),(R u65 Z24 65)⟩,⟨(R u79 Z745 79),Z4492,(R Z7290 u82 82),(R u79 Z745 79)⟩,⟨(R Z1814 u100 100),Z5252,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2545 49),(R Z6104 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3661,(R Z6901 u82 82),(R u1 Z212 1)⟩,⟨Z978,(R Z4792 u22 22),(R Z7663 u92 92),Z978⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5407 u22 22),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2788,(R Z6246 u92 92),Z2788,Z2788⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R Z7045 u82 82),(R u1 Z408 1)⟩,⟨(R Z1260 u26 26),(R (R Z4949 u22 22) u76 76),(R Z7793 u122 122),(R Z1260 u26 26)⟩,⟨(R Z2187 u122 122),Z5690,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6534,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z618,(R Z4190 u22 22),(R Z7180 u82 82),Z618⟩,⟨Z1516,(R Z5085 u22 22),Z1516,Z1516⟩,⟨(R u102 Z2379 102),(R Z5982 u92 92),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3249 127),Z6683,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R (R Z6828 u92 92) u122 122),(R u1 Z42 1)⟩,⟨(R u15 Z762 15),Z4640,Z7386,(R u15 Z762 15)⟩,⟨(R (R u36 Z1844 36) u40 40),Z5295,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u113 Z2621 113),Z6146,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3716,(R Z6934 u92 92),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4831,Z7688,(R (R Z1021 u88 88) u92 92)⟩,⟨Z2108,(R Z5450 u87 87),Z2108,Z2108⟩,⟨(R u63 Z2824 63),(R Z6290 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z455,(R Z3988 u22 22),(R Z7108 u92 92),Z455⟩,⟨Z1343,(R Z4991 u76 76),Z7833,Z1343⟩,⟨Z2240,Z5742,Z2240,Z2240⟩,⟨(R u63 Z3125 63),Z6563,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z669,(R (R Z4253 u22 22) u87 87),(R (R Z7229 u82 82) u92 92),Z669⟩,⟨(R u90 Z1543 90),Z5140,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6015,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6707 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3560,Z6850,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4712,Z7592,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5321 u22 22) u87 87),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u124 Z2684 124),(R Z6182 u82 82),(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R u102 Z291 102),Z3761,Z6993,(R u102 Z291 102)⟩,⟨(R Z1075 u87 87),Z4894,Z7742,(R Z1075 u87 87)⟩,⟨Z2139,(R Z5495 u87 87),Z2139,Z2139⟩,⟨(R u104 Z2899 104),Z6410,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z503,(R (R Z4058 u22 22) u76 76),Z7133,Z503⟩,⟨Z1400,(R Z5041 u76 76),Z1400,Z1400⟩,⟨Z2295,Z5838,Z2295,Z2295⟩,⟨Z3182,Z6596,Z3182,Z3182⟩⟩,⟨⟨Z702,(R Z4303 u22 22),(R Z7248 u82 82),Z702⟩,⟨(R u24 Z1624 24),Z5183,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u104 Z2495 104),Z6042,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3319,(R Z6731 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3618,Z6878,(R u36 Z160 36)⟩,⟨Z951,Z4763,(R Z7644 u92 92),Z951⟩,⟨(R u102 Z1968 102),(R Z5365 u22 22),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2743 113),(R Z6214 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3823,Z7022,(R Z349 u87 87)⟩,⟨Z1155,(R (R Z4922 u76 76) u87 87),(R Z7765 u122 122),Z1155⟩,⟨Z2155,Z5628,Z2155,Z2155⟩,⟨Z2971,(R Z6470 u92 92),Z2971,Z2971⟩⟩,⟨⟨Z568,Z4124,Z7160,Z568⟩,⟨Z1479,Z5065,Z1479,Z1479⟩,⟨Z2349,Z5863,Z2349,Z2349⟩,⟨Z3217,(R Z6626 u122 122),Z3217,Z3217⟩⟩,⟨⟨Z722,(R Z4354 u87 87),(R Z7267 u82 82),Z722⟩,⟨(R u36 Z1727 36),(R Z5214 u87 87),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2528 113),Z6078,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,(R (R Z6752 u82 82) u92 92),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36843 ok36843)
