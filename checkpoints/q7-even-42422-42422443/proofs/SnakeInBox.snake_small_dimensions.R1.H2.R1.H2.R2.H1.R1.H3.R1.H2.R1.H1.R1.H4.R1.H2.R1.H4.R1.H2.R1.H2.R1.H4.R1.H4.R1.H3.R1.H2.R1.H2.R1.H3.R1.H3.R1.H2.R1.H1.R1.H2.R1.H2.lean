import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s29556 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335320) (lf 57349) (lf 57349)) (node (lf 6509830169) (lf 119857237147676) (lf 6509830169) (lf 6509830169)) (node (lf 14698504331) (lf 1004406082002976804) (lf 14698504331) (lf 14698504331)) (node (lf 114852675792889672658419772) (lf 9002812830075578630164) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 9731907719) (lf 107214061568046) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971431) (lf 12885884992) (lf 131403384971431) (lf 131403384971431)) (node (lf 134154915823764) (lf 1004413779524010034) (lf 134154915823764) (lf 134154915823764)) (node (lf 3326211) (lf 828752497564123172) (lf 3326211) (lf 3326211))) (node (node (lf 114909770817677) (lf 8053981251) (lf 114909770817677) (lf 114909770817677)) (node (lf 135801968418983) (lf 927843785873408058) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555800657) (lf 1098992666073096272) (lf 53332555800657) (lf 53332555800657)) (node (lf 3522871) (lf 828760191729549360) (lf 3522871) (lf 3522871))) (node (node (lf 10537361555) (lf 1008885489422041104) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 1004421473286946824) (lf 516155) (lf 516155)) (node (lf 62129856716849) (lf 6051198665889813790732) (lf 62129856716849) (lf 62129856716849)) (node (lf 3514795) (lf 9002947954557074407474) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 123158389325848) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 8264979100320919928860) (lf 1368227) (lf 1368227)) (node (lf 44535523139655) (lf 1062954526426628132) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153060609204256956) (lf 1098959680724041748) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 11476787339) (lf 963872585778118714) (lf 11476787339) (lf 11476787339)) (node (lf 3959840787) (lf 15033303136) (lf 3959840787) (lf 3959840787)) (node (lf 9076798001593970114710) (lf 1004418177973239864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522833) (lf 1098968476817063972) (lf 3522833) (lf 3522833))) (node (node (lf 14161191059) (lf 6715317483540607893520) (lf 14161191059) (lf 14161191059)) (node (lf 8120639513) (lf 1135012667536048192) (lf 8120639513) (lf 8120639513)) (node (lf 942187) (lf 6936642379230459625480) (lf 942187) (lf 942187)) (node (lf 3227973) (lf 101161244229680) (lf 3227973) (lf 3227973))) (node (node (lf 51129237020685) (lf 12482723864) (lf 51129237020685) (lf 51129237020685)) (node (lf 869299194305118368) (lf 76972189843468) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577880243) (lf 1098955282677366796) (lf 16577880243) (lf 16577880243)) (node (lf 3506545) (lf 101161244327992) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4630814725) (lf 107212853608476) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 1008892086491807772) (lf 12416508069) (lf 12416508069)) (node (lf 1513262256791076880) (lf 1098983323579875366) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2056431) (lf 765702099828031524) (lf 2056431) (lf 2056431))) (node (node (lf 86321394720901) (lf 105564055928896) (lf 86321394720901) (lf 86321394720901)) (node (lf 7852236851) (lf 7896134300734210031662) (lf 7852236851) (lf 7852236851)) (node (lf 51133398212635) (lf 111057050353732) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490079) (lf 891803990382477350) (lf 3490079) (lf 3490079))) (node (node (lf 3691192343) (lf 9664593936) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393267) (lf 981902374564741206) (lf 138001394393267) (lf 138001394393267)) (node (lf 6912794663) (lf 801715503818473480) (lf 6912794663) (lf 6912794663)) (node (lf 3359055) (lf 972886377069330480) (lf 3359055) (lf 3359055))) (node (node (lf 846764701413228692) (lf 1135002771930857496) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1459221259480481796) (lf 1004396185324437524) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 113038991888536552793096246) (lf 1098955282677727244) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 3416479) (lf 1062952873400762428) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134560903) (lf 14631329882) (lf 10134560903) (lf 10134560903)) (node (lf 129204361715851) (lf 119858981978166) (lf 129204361715851) (lf 129204361715851)) (node (lf 12470512453668770955282) (lf 12818350128) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8658034753) (lf 1062939679261065252) (lf 8658034753) (lf 8658034753))) (node (node (lf 13892706439) (lf 1008923977362178134) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 9298167915131978907694) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 1004418178912763974) (lf 68725718605853) (lf 68725718605853)) (node (lf 3309867) (lf 828755793683021866) (lf 3309867) (lf 3309867))) (node (node (lf 48932092846089) (lf 8265006115321614434320) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389107771) (lf 1004393985495842824) (lf 8389107771) (lf 8389107771)) (node (lf 68727060930667) (lf 7674674271766769500168) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178841) (lf 828760194145517618) (lf 3178841) (lf 3178841))) (node (node (lf 1269911) (lf 981902372551442456) (lf 1269911) (lf 1269911)) (node (lf 1777863) (lf 122605479362580) (lf 1777863) (lf 1777863)) (node (lf 16980599027) (lf 6936741465019331723284) (lf 16980599027) (lf 16980599027)) (node (lf 878297594512916496) (lf 972891874627551300) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 90119) (lf 100066497314840) (lf 90119) (lf 90119)) (node (lf 10805813393) (lf 138548935098396) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 891802892548751396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139105067245805) (lf 7453313349478921994260) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1122437) (lf 864791194952532022) (lf 1122437) (lf 1122437)) (node (lf 1071961176664260774) (lf 123159127523406) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106587207) (lf 1004421476105519154) (lf 48934106587207) (lf 48934106587207)) (node (lf 3227913) (lf 7305757420083579682852) (lf 3227913) (lf 3227913))) (node (node (lf 936836693155233932) (lf 702640708586242064) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651925142) (lf 1135009369001230394) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106390194929471084095471648) (lf 129749620613212) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3506491) (lf 909824986230177840) (lf 3506491) (lf 3506491))) (node (node (lf 12550627475) (lf 1134986279257047056) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 1098983321566609416) (lf 1564859) (lf 1564859)) (node (lf 111225898279995991998988336) (lf 738667307924226060) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3309923) (lf 9002983983354093436978) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1597587) (lf 138551552344088) (lf 1597587) (lf 1597587)) (node (lf 1315106069256880132) (lf 864776897878818844) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532717255) (lf 1099000915631702052) (lf 131405532717255) (lf 131405532717255)) (node (lf 1007727) (lf 7969930269934786052116) (lf 1007727) (lf 1007727))) (node (node (lf 13624500363) (lf 102265521045562) (lf 13624500363) (lf 13624500363)) (node (lf 133603213598867) (lf 16912449648) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426882073) (lf 1062972119954849848) (lf 66526426882073) (lf 66526426882073)) (node (lf 3424537) (lf 7969930278730879074340) (lf 3424537) (lf 3424537))) (node (node (lf 14161240211) (lf 8264843985735028801552) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 963883578008715342) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 738665108900970504) (lf 1925283) (lf 1925283)) (node (lf 3162439) (lf 891816085010481200) (lf 3162439) (lf 3162439))) (node (node (lf 85837127537679366701088780) (lf 14630469656) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231119008) (lf 909804096918732812) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9224480056519836713138) (lf 9002812825677532119052) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3252619) (lf 7969903268128231079992) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 11678277678) (lf 10000375941) (lf 10000375941)) (node (lf 1368201) (lf 100067235512366) (lf 1368201) (lf 1368201)) (node (lf 14027448465) (lf 1004403883382341674) (lf 14027448465) (lf 14027448465)) (node (lf 2023647) (lf 7969759141945038684196) (lf 2023647) (lf 2023647))) (node (node (lf 702640716170477700) (lf 963883580894396494) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4094107685) (lf 927837188803641390) (lf 4094107685) (lf 4094107685)) (node (lf 67626072694811) (lf 122609640030276) (lf 67626072694811) (lf 67626072694811)) (node (lf 3227941) (lf 6936777503711955402790) (lf 3227941) (lf 3227941))) (node (node (lf 12282159251) (lf 8043564121643404345360) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 1008926171352268890) (lf 138001260109995) (lf 138001260109995)) (node (lf 7181262891) (lf 891787497708060680) (lf 7181262891) (lf 7181262891)) (node (lf 3490127) (lf 972891874627551280) (lf 3490127) (lf 3490127))) (node (node (lf 270359) (lf 100063611633688) (lf 270359) (lf 270359)) (node (lf 12027736550504854511682) (lf 860288693830090772) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 135805928128694) (lf 6936714443421567451156) (lf 135805928128694) (lf 135805928128694)) (node (lf 3383707) (lf 936852082760745020) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (node (lf 1053937981793255562) (lf 138550679928886) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14430134419) (lf 122609505796144) (lf 14430134419) (lf 14430134419)) (node (lf 17249050849) (lf 801730898189238308) (lf 17249050849) (lf 17249050849))) (node (node (lf 9346855575561) (lf 1008926174237950042) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 837769594302578742) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839492374438441861148) (lf 1062958370959122502) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3178801) (lf 972870983906361386) (lf 3178801) (lf 3178801))) (node (node (lf 84628054252196339615170568) (lf 7896134284241535614992) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311901) (lf 1004400582565707784) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980484331) (lf 846751501300236296) (lf 16980484331) (lf 16980484331)) (node (lf 3391835) (lf 7969840214434912895026) (lf 3391835) (lf 3391835))) (node (node (lf 1237135) (lf 1008926169741606936) (lf 1237135) (lf 1237135)) (node (lf 1777801) (lf 1099000914557960212) (lf 1777801) (lf 1777801)) (node (lf 16846315739) (lf 846758097833033748) (lf 16846315739) (lf 16846315739)) (node (lf 878307490117713936) (lf 972892974139195460) (lf 878307490117713936) (lf 878307490117713936))))) (node (node (node (node (lf 1106053) (lf 105564055535640) (lf 1106053) (lf 1106053)) (node (lf 15100813457) (lf 783712104586002460) (lf 15100813457) (lf 15100813457)) (node (lf 15906513037) (lf 936853736860024868) (lf 15906513037) (lf 15906513037)) (node (lf 141304224719037) (lf 846758098370002964) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5033271307) (lf 1008906383028650038) (lf 5033271307) (lf 5033271307)) (node (lf 35737416622097) (lf 119861129461846) (lf 35737416622097) (lf 35737416622097)) (node (lf 103367511432038939215151126) (lf 1099000916571226162) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178765) (lf 7969840206738331500580) (lf 3178765) (lf 3178765))) (node (node (lf 1543675923) (lf 927820693310210064) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 927847083871420480) (lf 4362543159) (lf 4362543159)) (node (lf 1153045214564909216) (lf 6789032397843495747592) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3408193) (lf 1062947375842476080) (lf 3408193) (lf 3408193))) (node (node (lf 14698373275) (lf 864776894657298456) (lf 14698373275) (lf 14698373275)) (node (lf 35738222010417) (lf 860277698176778252) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852679219) (lf 738667310877016076) (lf 7852679219) (lf 7852679219)) (node (lf 3260781) (lf 7969840217733447778360) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 8043708243428550230044) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8781650092566125297806) (lf 860288695038050342) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 909407) (lf 747687701318516772) (lf 909407) (lf 909407))) (node (node (lf 15944059559941) (lf 107214866939962) (lf 15944059559941) (lf 15944059559941)) (node (lf 1089973376418857106) (lf 8264961095818015064110) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1549304248486510616) (lf 122608163520572) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3391773) (lf 972867685640241188) (lf 3391773) (lf 3391773))) (node (node (lf 1946329107) (lf 95667175669776) (lf 1946329107) (lf 1946329107)) (node (lf 67623924949019) (lf 981897976518230094) (lf 67623924949019) (lf 67623924949019)) (node (lf 7852630117) (lf 7674584199774221926408) (lf 7852630117) (lf 7852630117)) (node (lf 3293511) (lf 1062952873400696880) (lf 3293511) (lf 3293511))) (node (node (lf 86322065875085) (lf 16912449560) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 972854491702034444) (lf 614467) (lf 614467)) (node (lf 13724936103172250681444) (lf 9002839847275296391180) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3424633) (lf 9002947957855609290808) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1105927) (lf 12483584058) (lf 1105927) (lf 1105927)) (node (lf 1515657) (lf 123156980039726) (lf 1515657) (lf 1515657)) (node (lf 1843409) (lf 1004411579963850794) (lf 1843409) (lf 1843409)) (node (lf 9445859000902036996286) (lf 828752495148138532) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5301985295) (lf 113260637323342) (lf 5301985295) (lf 5301985295)) (node (lf 7852204069) (lf 963865985285799982) (lf 7852204069) (lf 7852204069)) (node (lf 120410684874907) (lf 129749620613188) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 846767993974652966) (lf 3162407) (lf 3162407))) (node (node (lf 14429905047) (lf 7084369458605781860368) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 1135030259722092640) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906726059) (lf 1098953083654111240) (lf 15906726059) (lf 15906726059)) (node (lf 3293521) (lf 1098997064119550000) (lf 3293521) (lf 3293521))) (node (node (lf 221199) (lf 963875879145439256) (lf 221199) (lf 221199)) (node (lf 98531217821735768159698950) (lf 81370236354580) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 113643749955258445950812216) (lf 9002749779680795328532) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3506559) (lf 8707836083671761879100) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122313) (lf 1335416) (lf 1122313) (lf 1122313)) (node (lf 26941189349415) (lf 123157785346106) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605092909203) (lf 134155384815664) (lf 133605092909203) (lf 133605092909203)) (node (lf 3162371) (lf 9002812838871671652388) (lf 3162371) (lf 3162371))) (node (node (lf 18143082815497) (lf 1135026965952036954) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 963870383332311094) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 972888576562495562) (lf 778331) (lf 778331)) (node (lf 3375413) (lf 9002812842170206535722) (lf 3375413) (lf 3375413))) (node (node (lf 1946378259) (lf 8043744265628499492880) (lf 1946378259) (lf 1946378259)) (node (lf 139100906021021) (lf 74773166587912) (lf 139100906021021) (lf 139100906021021)) (node (lf 7584211023) (lf 846751502910849032) (lf 7584211023) (lf 7584211023)) (node (lf 3277149) (lf 936846584397201458) (lf 3277149) (lf 3277149))) (node (node (lf 8191210140627507527822) (lf 1135030259721961496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175256455500754599946) (lf 1004396186398179364) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846119099) (lf 972858889278455828) (lf 16846119099) (lf 16846119099)) (node (lf 1008895936393117712) (lf 134148203970628) (lf 1008895936393117712) (lf 1008895936393117712))))) (node (node (node (node (lf 1597573) (lf 117658683621400) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 819740902141902876) (lf 303139) (lf 303139)) (node (lf 129756332376204) (lf 1004421475165995044) (lf 129756332376204) (lf 129756332376204)) (node (lf 9445872513900345131196) (lf 8707709960891962720276) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 9597722763) (lf 107214598504502) (lf 9597722763) (lf 9597722763)) (node (lf 1369129474381430800) (lf 123159932829786) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9076798002144061571270) (lf 1004411580903374904) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326221) (lf 936838887815807012) (lf 3326221) (lf 3326221))) (node (node (lf 5570453523) (lf 79172890460176) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 963875881427320896) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 9002641686692668473352) (lf 876645) (lf 876645)) (node (lf 3522881) (lf 891813885987192880) (lf 3522881) (lf 3522881))) (node (node (lf 51129237069837) (lf 85769960259608) (lf 51129237069837) (lf 51129237069837)) (node (lf 96718788228421268288176160) (lf 122604942131212) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16846332147) (lf 76970377740300) (lf 16846332147) (lf 16846332147)) (node (lf 3375473) (lf 909828284765208632) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2483134469) (lf 927848736091652124) (lf 2483134469) (lf 2483134469)) (node (lf 11745419399) (lf 8043744272225569259548) (lf 11745419399) (lf 11745419399)) (node (lf 62128917192783) (lf 936839988334166054) (lf 62128917192783) (lf 62128917192783)) (node (lf 2105583) (lf 7674593222366639472676) (lf 2105583) (lf 2105583))) (node (node (lf 1206980094170578948) (lf 963875884313002048) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3825623061) (lf 7896071250339426730030) (lf 3825623061) (lf 3825623061)) (node (lf 1843417) (lf 1062952873400983612) (lf 1843417) (lf 1843417)) (node (lf 3522845) (lf 9003074047650059616292) (lf 3522845) (lf 3522845))) (node (node (lf 10537312403) (lf 113259361976336) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 113257751642190) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564517) (lf 9002749773083725561864) (lf 7852564517) (lf 7852564517)) (node (lf 3244363) (lf 118753161936944) (lf 3244363) (lf 3244363))) (node (node (lf 103914654638229) (lf 981880382318559256) (lf 103914654638229) (lf 103914654638229)) (node (lf 1728707) (lf 860277698713649172) (lf 1728707) (lf 1728707)) (node (lf 8121147479) (lf 972854491232108556) (lf 8121147479) (lf 8121147479)) (node (lf 3187075) (lf 1098979471933538360) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 13825761358) (lf 4764803079) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 102266795671606) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 105015708942384) (lf 1728595) (lf 1728595)) (node (lf 8658067553) (lf 909817289648767012) (lf 8658067553) (lf 8658067553))) (node (node (lf 13892722831) (lf 1135020368882270286) (lf 13892722831) (lf 13892722831)) (node (lf 7852236821) (lf 981880383795314734) (lf 7852236821) (lf 7852236821)) (node (lf 1126021967331803290) (lf 134155384815684) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326247) (lf 7674737338654227218470) (lf 3326247) (lf 3326247))) (node (node (lf 31337759285257) (lf 8264979093723850162192) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575931) (lf 1004379691844468744) (lf 4362575931) (lf 4362575931)) (node (lf 16846250155) (lf 9002812823478508863496) (lf 16846250155) (lf 16846250155)) (node (lf 3342675) (lf 6936804531906789441586) (lf 3342675) (lf 3342675))) (node (node (lf 1319063) (lf 963883575726948376) (lf 1319063) (lf 1319063)) (node (lf 963883583311200390) (lf 936830092729516052) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8389615731) (lf 8707610881700160389140) (lf 8389615731) (lf 8389615731)) (node (lf 734172510832263184) (lf 972886377069330500) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 1188959098322862084) (lf 16913031292) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 61026049810471) (lf 113262583201856) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443400341) (lf 105015306387506) (lf 16443400341) (lf 16443400341)) (node (lf 3260675) (lf 7453313358275015016484) (lf 3260675) (lf 3260675))) (node (node (lf 44533509398537) (lf 123158389522528) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669491) (lf 100063612108854) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 945870277333106768) (lf 1827035) (lf 1827035)) (node (lf 3359031) (lf 909820588183814186) (lf 3359031) (lf 3359031))) (node (node (lf 6107127827) (lf 9298122862643030704144) (lf 6107127827) (lf 6107127827)) (node (lf 1135012671898730652) (lf 909801897895477256) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040943791) (lf 972852292208853000) (lf 16040943791) (lf 16040943791)) (node (lf 3408225) (lf 1098976173398458418) (lf 3408225) (lf 3408225))) (node (node (lf 4362346525) (lf 102265050841116) (lf 4362346525) (lf 4362346525)) (node (lf 14698537163) (lf 1004400584444756004) (lf 14698537163) (lf 14698537163)) (node (lf 68727329366109) (lf 6789203541226405904404) (lf 68727329366109) (lf 68727329366109)) (lf 89619862323216))))) (node (node (node (node (node (lf 90117) (lf 548888) (lf 90117) (lf 90117)) (node (lf 4362346513) (lf 123155772080156) (lf 4362346513) (lf 4362346513)) (node (lf 15772246155) (lf 105014366863396) (lf 15772246155) (lf 15772246155)) (node (lf 114852675792889672658288700) (lf 6936804515414115024916) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9731907719) (lf 107214061633582) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971407) (lf 138551351017536) (lf 131403384971407) (lf 131403384971407)) (node (lf 16376283284) (lf 936846585403932722) (lf 16376283284) (lf 16376283284)) (node (lf 3350935) (lf 8707691955289546227748) (lf 3350935) (lf 3350935))) (node (node (lf 720655664502898824) (lf 13087211632) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968320663) (lf 981886981401952314) (lf 135801968320663) (lf 135801968320663)) (node (lf 70925010313297) (lf 1004421478253002834) (lf 70925010313297) (lf 70925010313297)) (node (lf 3359035) (lf 846774590507466800) (lf 3359035) (lf 3359035))) (node (node (lf 10537361547) (lf 9298167898639304491024) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 122604674056200) (lf 516151) (lf 516151)) (node (lf 62129722499121) (lf 666609713886167052) (lf 62129722499121) (lf 62129722499121)) (node (lf 3539297) (lf 7969939293626715226162) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335435) (lf 10939662360) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 837755300114546716) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465358) (lf 1062972118612672548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1056887) (lf 8707754996888236507156) (lf 1056887) (lf 1056887))) (node (node (lf 13624270987) (lf 981886984287633466) (lf 13624270987) (lf 13624270987)) (node (lf 102816619585683) (lf 15033368672) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777753) (lf 972882535221231672) (lf 1777753) (lf 1777753)) (node (lf 3326229) (lf 7674737337554715590692) (lf 3326229) (lf 3326229))) (node (node (lf 12013723795) (lf 6862891436130552741904) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023577) (lf 8043744299713359953998) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 666607516205088776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260741) (lf 1062950674377408560) (lf 3260741) (lf 3260741))) (node (node (lf 51131384569877) (lf 12885426200) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231151800) (lf 122604942295052) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846315731) (lf 6789203536828359393292) (lf 16846315731) (lf 16846315731)) (node (lf 3539313) (lf 1062950674377506872) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9463472261) (lf 85769960316956) (lf 9463472261) (lf 9463472261)) (node (lf 1368229) (lf 9298167905236374257692) (lf 1368229) (lf 1368229)) (node (lf 1513271053890756624) (lf 1098969576328912934) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 2056415) (lf 6789167521225479897124) (lf 2056415) (lf 2056415))) (node (node (lf 9731940485) (lf 107215269527616) (lf 9731940485) (lf 9731940485)) (node (lf 3422855189) (lf 8043708253324154880046) (lf 3422855189) (lf 3422855189)) (node (lf 67626206978075) (lf 114355585286212) (lf 67626206978075) (lf 67626206978075)) (node (lf 3522847) (lf 936839987327270950) (lf 3522847) (lf 3522847))) (node (node (lf 5838675991) (lf 9664659472) (lf 5838675991) (lf 5838675991)) (node (lf 103916399583387) (lf 9298140915524447191126) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925227) (lf 828737101985349640) (lf 1925227) (lf 1925227)) (node (lf 3408207) (lf 1062958370958917680) (lf 3408207) (lf 3408207))) (node (node (lf 846764701413228684) (lf 864791188308672536) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1630279) (lf 105013292957716) (lf 1630279) (lf 1630279)) (node (lf 16577880279) (lf 738671705970737172) (lf 16577880279) (lf 16577880279)) (node (lf 3506557) (lf 1098981670956597308) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11208302727) (lf 15033172003) (lf 11208302727) (lf 11208302727)) (node (lf 129205167022219) (lf 123157516910646) (lf 129205167022219) (lf 129205167022219)) (node (lf 102158438020456222074355730) (lf 6375899184) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8657969249) (lf 1098968476816900132) (lf 8657969249) (lf 8657969249))) (node (node (lf 13892968591) (lf 117658683834454) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 95665565597742) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 972886377539240006) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326251) (lf 846770192460939306) (lf 3326251) (lf 3326251))) (node (node (lf 84626873552489231146975240) (lf 864770300809052176) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570860061) (lf 1004396184519131144) (lf 68723570860061) (lf 68723570860061)) (node (lf 68727060930661) (lf 7969822176946659196936) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211609) (lf 9002839868166017318962) (lf 3211609) (lf 3211609))) (node (node (lf 1269903) (lf 1008923970718318616) (lf 1269903) (lf 1269903)) (node (lf 1630345) (lf 1062930883168428052) (lf 1630345) (lf 1630345)) (node (lf 16980599019) (lf 9002776801278559600660) (lf 16980599019) (lf 16980599019)) (node (lf 819744752043212816) (lf 114355383959620) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 155655) (lf 107214597963800) (lf 155655) (lf 155655)) (node (lf 12953329821) (lf 7084333436405832597532) (lf 12953329821) (lf 12953329821)) (node (lf 15906513099) (lf 1004411579561197604) (lf 15906513099) (lf 15906513099)) (node (lf 139105067245757) (lf 7674674278363839266836) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1187977) (lf 878307492667850806) (lf 1187977) (lf 1187977)) (node (lf 1071961176664260750) (lf 13825343566) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254343) (lf 1062972119552196658) (lf 65426915254343) (lf 65426915254343)) (node (lf 3260681) (lf 7453331372673524531236) (lf 3260681) (lf 3260681))) (node (node (lf 936836693155233928) (lf 9663873040) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653869361651826838) (lf 7896134310629814681664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106390194929471083827036192) (lf 5460866824533992112136) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3522875) (lf 936846584397054000) (lf 3522875) (lf 3522875))) (node (node (lf 14698111123) (lf 10469212184) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 1098953083654496264) (lf 1564855) (lf 1564855)) (node (lf 13577380161132323012656) (lf 6789140486433576091660) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3342691) (lf 1098976173398655026) (lf 3342691) (lf 3342691)))) (node (node (node (lf 7158066364012550996100) (lf 10469269532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11074289796) (lf 864776898415689756) (lf 11074289796) (lf 11074289796)) (node (lf 113813078204559) (lf 122606686961702) (lf 113813078204559) (lf 113813078204559)) (node (lf 1007711) (lf 9002947938064399990804) (lf 1007711) (lf 1007711))) (node (node (lf 7453250302387237781643) (lf 102262634922019) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 837769598262853778) (lf 16912449656) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769369) (lf 1098983324787834936) (lf 66526963769369) (lf 66526963769369)) (node (lf 3490073) (lf 936838888621211684) (lf 3490073) (lf 3490073))) (node (node (lf 14161436819) (lf 702640714223419408) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 9298122896727891165262) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 6789140484234552836104) (lf 1990851) (lf 1990851)) (node (lf 3211591) (lf 909830483788398640) (lf 3211591) (lf 3211591))) (node (node (lf 85837127663781805736280084) (lf 15033171992) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1597507) (lf 936825694683004940) (lf 1597507) (lf 1597507)) (node (lf 2007157) (lf 828739301813977100) (lf 2007157) (lf 2007157)) (node (lf 3309943) (lf 7969930289725995352120) (lf 3309943) (lf 3309943)))) (node (node (node (lf 11074117765) (lf 13087653934) (lf 11074117765) (lf 11074117765)) (node (lf 12416491657) (lf 102266258800686) (lf 12416491657) (lf 12416491657)) (node (lf 15101206735) (lf 105014769516586) (lf 15101206735) (lf 15101206735)) (node (lf 2023615) (lf 765702102780821540) (lf 2023615) (lf 2023615))) (node (node (lf 1171471) (lf 981897979403911246) (lf 1171471) (lf 1171471)) (node (lf 4094107669) (lf 9298086850338686091310) (lf 4094107669) (lf 4094107669)) (node (lf 67626072629275) (lf 122610042732612) (lf 67626072629275) (lf 67626072629275)) (node (lf 3260709) (lf 7674647266661679644710) (lf 3260709) (lf 3260709))) (node (node (lf 14429642899) (lf 8264925050528321617936) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 119854821408858) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040960235) (lf 936823494652854280) (lf 16040960235) (lf 16040960235)) (node (lf 3539279) (lf 1062963868517138480) (lf 3539279) (lf 3539279))) (node (node (lf 270351) (lf 1135007169977434136) (lf 270351) (lf 270351)) (node (lf 12027664488512300269574) (lf 1004403881905946644) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528305946681) (lf 738671707312914452) (lf 66528305946681) (lf 66528305946681)) (node (lf 3408255) (lf 9002947960054632546364) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13355901063) (lf 1335408) (lf 13355901063) (lf 13355901063)) (node (lf 1053944578863022218) (lf 105565599039546) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16309248211) (lf 6376095792) (lf 16309248211) (lf 16309248211)) (node (lf 17249050817) (lf 7674647265562168016932) (lf 17249050817) (lf 17249050817))) (node (node (lf 26939175854093) (lf 1008926176385433690) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424633159703) (lf 8265006136212335362102) (lf 65424633159703) (lf 65424633159703)) (node (lf 1567320846287716380) (lf 1099000917913403462) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3244337) (lf 1098971775351783466) (lf 3244337) (lf 3244337))) (node (node (lf 84628054252200188107210760) (lf 8043708236831480463376) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107741) (lf 860288693024784392) (lf 8389107741) (lf 8389107741)) (node (lf 16913375466) (lf 7305757404690416893960) (lf 16913375466) (lf 16913375466)) (node (lf 3490139) (lf 846774592655032370) (lf 3490139) (lf 3490139))) (node (node (lf 1826967) (lf 1135026961187029016) (lf 1826967) (lf 1826967)) (node (lf 118761216065672) (lf 860278799299035172) (lf 118761216065672) (lf 118761216065672)) (node (lf 16846315707) (lf 81368424251412) (lf 16846315707) (lf 16846315707)) (node (lf 927831143100301328) (lf 118753430536260) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 1138821) (lf 107215269134360) (lf 1138821) (lf 1138821)) (node (lf 15101075617) (lf 783712105122873372) (lf 15101075617) (lf 15101075617)) (node (lf 15839396042) (lf 936838888822538276) (lf 15839396042) (lf 15839396042)) (node (lf 141304224653501) (lf 7453331363877431509012) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2885902347) (lf 1008913531129298998) (lf 2885902347) (lf 2885902347)) (node (lf 62126769446959) (lf 123159664394326) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215052822) (lf 1004406083345154104) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3195149) (lf 846766896073637924) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 963849490866044944) (lf 1812111379) (lf 1812111379)) (node (lf 3825655833) (lf 8043744292016778559552) (lf 3825655833) (lf 3825655833)) (node (lf 1153045214564843680) (lf 6936606350433440595976) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3440961) (lf 1098976173398310960) (lf 3440961) (lf 3440961))) (node (node (lf 8043618171440365453450) (lf 963856087935844376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96716463925156082222497824) (lf 738667311078342668) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7986896979) (lf 801717702841729036) (lf 7986896979) (lf 7986896979)) (node (lf 3309933) (lf 846777891189915704) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2483101701) (lf 878301993364799516) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 8265069172313467502620) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8781650092566125265038) (lf 1004403883113906214) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 115457138689183988937637950) (lf 6789149506826970382372) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9887580933094851559428) (lf 1135014320964337722) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929061901273685835922) (lf 8264979110216524578862) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101272279) (lf 1004411581171810364) (lf 15101272279) (lf 15101272279)) (node (lf 3440925) (lf 8707836070477622345764) (lf 3440925) (lf 3440925))) (node (node (lf 1946361877) (lf 100065222246416) (lf 1946361877) (lf 1946361877)) (node (lf 67623924883483) (lf 9298140911126400680014) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315693637) (lf 7969732104954111623176) (lf 7315693637) (lf 7315693637)) (node (lf 3342663) (lf 1098981670956531760) (lf 3342663) (lf 3342663))) (node (node (lf 103914386186389) (lf 864786790262095896) (lf 103914386186389) (lf 103914386186389)) (node (lf 680003) (lf 1004421473555382284) (lf 680003) (lf 680003)) (node (lf 16980549875) (lf 846753700323491852) (lf 16980549875) (lf 16980549875)) (node (lf 3449251) (lf 972878680756518968) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 13087752250) (lf 1006706695) (lf 1006706695)) (node (lf 101166211170440) (lf 11677859886) (lf 101166211170440) (lf 101166211170440)) (node (lf 1712273) (lf 936842187357421610) (lf 1712273) (lf 1712273)) (node (lf 2105473) (lf 846766893926055972) (lf 2105473) (lf 2105473))) (node (node (lf 9731956875) (lf 113260637388878) (lf 9731956875) (lf 9731956875)) (node (lf 7852204053) (lf 963865985822670894) (lf 7852204053) (lf 7852204053)) (node (lf 1126021967331868874) (lf 129757338239044) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211559) (lf 9002857875967457067046) (lf 3211559) (lf 3211559))) (node (node (lf 963870385950048390) (lf 8264961079325340647440) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150619963546) (lf 1135030259722158176) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040943819) (lf 6789203534629336137736) (lf 16040943819) (lf 16040943819)) (node (lf 3162451) (lf 129749620588592) (lf 3162451) (lf 3162451))) (node (node (lf 778267) (lf 1008911876090232856) (lf 778267) (lf 778267)) (node (lf 14430101703) (lf 122605479165972) (lf 14430101703) (lf 14430101703)) (node (lf 13872496543863466033208) (lf 747678905225494548) (lf 13872496543863466033208) (lf 13872496543863466033208)) (node (lf 3539327) (lf 9002983988851651575868) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13745036271623) (lf 983107) (lf 13745036271623) (lf 13745036271623)) (node (lf 61026184060971) (lf 12483166266) (lf 61026184060971) (lf 61026184060971)) (node (lf 8929206034056095482002) (lf 860288695843356722) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3187075) (lf 6936804524210208047140) (lf 3187075) (lf 3187075))) (node (node (lf 26939175837705) (lf 123156241973344) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 963870383869182006) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 1004421477716131914) (lf 778327) (lf 778327)) (node (lf 3391797) (lf 828755794488393770) (lf 3391797) (lf 3391797))) (node (node (lf 3959660571) (lf 8265105194513416765456) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472861) (lf 122604673859592) (lf 139101174472861) (lf 139101174472861)) (node (lf 7584210991) (lf 8707709954294892953608) (lf 7584210991) (lf 7584210991)) (node (lf 3342685) (lf 972875381953036338) (lf 3342685) (lf 3342685))) (node (node (lf 1318945) (lf 8053981208) (lf 1318945) (lf 1318945)) (node (lf 12175328513094792527882) (lf 105014366699556) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2072701) (lf 81370034864148) (lf 2072701) (lf 2072701)) (node (lf 1008913528579162128) (lf 1099008059235991620) (lf 1008913528579162128) (lf 1008913528579162128))))) (node (node (node (node (lf 1138823) (lf 117660831105048) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 9297978754052024352796) (lf 319523) (lf 319523)) (node (lf 15839346828) (lf 105014367060004) (lf 15839346828) (lf 15839346828)) (node (lf 1153060609606975676) (lf 9002857866071852417044) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10403029131) (lf 1135014320695902262) (lf 10403029131) (lf 10403029131)) (node (lf 1369155862660497424) (lf 14630649946) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 8191327264458147414166) (lf 1004413779926663224) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3375377) (lf 972867685371641892) (lf 3375377) (lf 3375377))) (node (node (lf 10134659219) (lf 1134986279256260624) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 1008911877164236864) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 6051198663690790535176) (lf 942181) (lf 942181)) (node (lf 3547567) (lf 909828284765110320) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 1134992876326060056) (lf 18143888187405) (lf 18143888187405)) (node (lf 96718788228421268019740704) (lf 801717705861644300) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443662547) (lf 972854491231944716) (lf 16443662547) (lf 16443662547)) (node (lf 3441009) (lf 936849882932084792) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4630618117) (lf 963859940924637212) (lf 4630618117) (lf 4630618117)) (node (lf 12282290311) (lf 963856090218020892) (lf 12282290311) (lf 12282290311)) (node (lf 53331750412305) (lf 1004418176765280294) (lf 53331750412305) (lf 53331750412305)) (node (lf 2105567) (lf 7969741127546529169444) (lf 2105567) (lf 2105567))) (node (node (lf 86321394720907) (lf 981891934036115520) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852204083) (lf 864786793483468846) (lf 7852204083) (lf 7852204083)) (node (lf 51133398278219) (lf 1099000917242314812) (lf 51133398278219) (lf 51133398278219)) (node (lf 3359007) (lf 801731996492890150) (lf 3359007) (lf 3359007))) (node (node (lf 10537312389) (lf 117657408552976) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 1135020364117442638) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6778560549) (lf 6789149491433807593480) (lf 6778560549) (lf 6778560549)) (node (lf 3260747) (lf 6174572592) (lf 3260747) (lf 3260747))) (node (node (lf 103914654638221) (lf 1008901980485435416) (lf 103914654638221) (lf 103914654638221)) (node (lf 178127595151426) (lf 1004392886789505044) (lf 178127595151426) (lf 178127595151426)) (node (lf 8121147447) (lf 1098955282677530636) (lf 8121147447) (lf 8121147447)) (node (lf 3219847) (lf 936852081955340348) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 13826023502) (lf 2617434119) (lf 2617434119)) (node (lf 10994736881380117200906) (lf 105565330604086) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512453668972421186) (lf 122607894986800) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8658067521) (lf 936838887815643172) (lf 8658067521) (lf 8658067521))) (node (node (lf 11745222795) (lf 981902377450422358) (lf 11745222795) (lf 11745222795)) (node (lf 7852040213) (lf 981880384332185646) (lf 7852040213) (lf 7852040213)) (node (lf 9224371956382669815962) (lf 909835982755938374) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162411) (lf 909818390368567334) (lf 3162411) (lf 3162411))) (node (node (lf 48929945329673) (lf 837748703581650960) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738222026781) (lf 1004384089891045384) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772246187) (lf 6936804508817045258248) (lf 15772246187) (lf 15772246187)) (node (lf 3359063) (lf 828760192534904882) (lf 3359063) (lf 3359063))) (node (node (lf 1319055) (lf 981897974504865816) (lf 1319055) (lf 1319055)) (node (lf 14564335815) (lf 972858889748545556) (lf 14564335815) (lf 14564335815)) (node (lf 8389615707) (lf 9002758786880050085908) (lf 8389615707) (lf 8389615707)) (node (lf 878287698908119056) (lf 1098987168514752580) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 1188963496369373188) (lf 878307492130979886) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 91277957943850287122169870) (lf 117660629778496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443449493) (lf 97862910771250) (lf 16443449493) (lf 16443449493)) (node (lf 3285391) (lf 7674674287159932289060) (lf 3285391) (lf 3285391))) (node (node (lf 82209907429036952849072140) (lf 1135030264486920288) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101717107859607) (lf 864793390553235514) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 972891875097378896) (lf 1827031) (lf 1827031)) (node (lf 3408183) (lf 936842186350690346) (lf 3408183) (lf 3408183))) (node (node (lf 3959644171) (lf 8265123208911926280208) (lf 3959644171) (lf 3959644171)) (node (lf 138551150198940) (lf 1004413776705437704) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040714415) (lf 1062924286098440200) (lf 16040714415) (lf 16040714415)) (node (lf 3440993) (lf 7969903264829696196658) (lf 3440993) (lf 3440993))) (node (node (lf 6509830173) (lf 105563585773596) (lf 6509830173) (lf 6509830173)) (node (lf 15772278987) (lf 860288694903832612) (lf 15772278987) (lf 15772278987)) (node (lf 68727329366077) (lf 6936777493816350752788) (lf 68727329366077) (lf 68727329366077)) (lf 107212048367632))))) (node (node (node (node (node (lf 155653) (lf 1597464) (lf 155653) (lf 155653)) (node (lf 6509830161) (lf 10469900316) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 122606552907812) (lf 129207314800843) (lf 129207314800843)) (node (lf 114852675792889672121417788) (lf 828743699860488212) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1122439) (lf 837769597188259894) (lf 1122439) (lf 1122439)) (node (lf 131403384938639) (lf 117661569302606) (lf 131403384938639) (lf 131403384938639)) (node (lf 16376332436) (lf 1004418177570586674) (lf 16376332436) (lf 16376332436)) (node (lf 3178761) (lf 9002839860469435924516) (lf 3178761) (lf 3178761))) (node (node (lf 7674566190327676371080) (lf 138551552344176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7010591510958326464662) (lf 9298167921729048674362) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106390194929471084095537232) (lf 1062972121699680338) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3391803) (lf 97861098684464) (lf 3391803) (lf 3391803))) (node (node (lf 12550643867) (lf 79172891181072) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 1062924286098661384) (lf 516143) (lf 516143)) (node (lf 13577380161132323242064) (lf 6789068428839538032652) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3162467) (lf 972875382221635634) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1597579) (lf 10939727896) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 837755300651417628) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929432590) (lf 1098983323445657636) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1056863) (lf 9002902902068126203924) (lf 1056863) (lf 1056863))) (node (node (lf 11476885643) (lf 1008908582051905594) (lf 11476885643) (lf 11476885643)) (node (lf 133603213631667) (lf 138553498501216) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769431) (lf 1004421476508172344) (lf 66526963769431) (lf 66526963769431)) (node (lf 3375385) (lf 7969885242734605287460) (lf 3375385) (lf 3375385))) (node (node (lf 14161207443) (lf 7084252365015470014480) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 8265105228598277226574) (lf 12953526455) (lf 12953526455)) (node (lf 1990891) (lf 666607517815701512) (lf 1990891) (lf 1990891)) (node (lf 3293509) (lf 1098979471933243440) (lf 3293509) (lf 3293509))) (node (node (lf 51131384569869) (lf 13825064984) (lf 51131384569869) (lf 51131384569869)) (node (lf 9445602264933595545760) (lf 891789698409218060) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846315699) (lf 801717704049704972) (lf 16846315699) (lf 16846315699)) (node (lf 3277173) (lf 1098979471933341752) (lf 3277173) (lf 3277173)))) (node (node (node (lf 10000343173) (lf 89620667629596) (lf 10000343173) (lf 10000343173)) (node (lf 12416508041) (lf 85769960947740) (lf 12416508041) (lf 12416508041)) (node (lf 1712335) (lf 1099000915765919782) (lf 1712335) (lf 1712335)) (node (lf 2056383) (lf 6936741473815424745508) (lf 2056383) (lf 2056383))) (node (node (lf 10537279629) (lf 105564055994432) (lf 10537279629) (lf 10537279629)) (node (lf 7852154917) (lf 8265069182209072152622) (lf 7852154917) (lf 7852154917)) (node (lf 67626072694859) (lf 122609505796164) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178789) (lf 1062940778772693030) (lf 3178789) (lf 3178789))) (node (node (lf 3691175943) (lf 138548129792016) (lf 3691175943) (lf 3691175943)) (node (lf 138001394393259) (lf 1008923971792142422) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315742795) (lf 846751500763267080) (lf 7315742795) (lf 7315742795)) (node (lf 3440975) (lf 1098987168514752560) (lf 3440975) (lf 3440975))) (node (node (lf 846763051944411276) (lf 1008906378532012056) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630687948871) (lf 860285395295158292) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577880247) (lf 6567779561946705330196) (lf 16577880247) (lf 16577880247)) (node (lf 3539325) (lf 9002920938456868274236) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11208351879) (lf 15033720928) (lf 11208351879) (lf 11208351879)) (node (lf 837765199679471754) (lf 12214730806) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698602707) (lf 14965833776) (lf 14698602707) (lf 14698602707)) (node (lf 8657969217) (lf 6789203550022498926628) (lf 8657969217) (lf 8657969217))) (node (node (lf 7600842263877932630150) (lf 117660831318102) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424767508519) (lf 1135002771931398190) (lf 65424767508519) (lf 65424767508519)) (node (lf 1567320846489067610) (lf 108858027245638) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3359023) (lf 93463052156970) (lf 3359023) (lf 3359023))) (node (node (lf 84628054144109948558278664) (lf 864770301345923088) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4362575901) (lf 122604673695752) (lf 4362575901) (lf 4362575901)) (node (lf 1639371844329750628) (lf 8707691939896383438856) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3277145) (lf 846774591044419634) (lf 3277145) (lf 3277145))) (node (node (lf 1564827) (lf 117655261069336) (lf 1564827) (lf 1564827)) (node (lf 1777873) (lf 1062972117538930708) (lf 1777873) (lf 1777873)) (node (lf 16980599003) (lf 801722100888240148) (lf 16980599003) (lf 16980599003)) (node (lf 837759150552727568) (lf 1062963868517138500) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 155659) (lf 102265520603160) (lf 155659) (lf 155659)) (node (lf 15100813469) (lf 7600842270470639566876) (lf 15100813469) (lf 15100813469)) (node (lf 14027415693) (lf 909832139095752740) (lf 14027415693) (lf 14027415693)) (node (lf 139105067180221) (lf 8707691946493453205524) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1138699) (lf 927841589735833654) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 13825409102) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106488855) (lf 1098983324385181746) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 7674692301558441803812) (lf 3293449) (lf 3293449))) (node (node (lf 936836693155217544) (lf 819734300642705424) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653868811560468630) (lf 8043708263219759530048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564909264) (lf 6051162634893771505672) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3350935) (lf 972875381952888880) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 783712100156669976) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 1099000913752653832) (lf 1564847) (lf 1564847)) (node (lf 1990771) (lf 7674584201973245181964) (lf 1990771) (lf 1990771)) (node (lf 3178861) (lf 846777889579302968) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1089541) (lf 10940022812) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 9298023790048298139676) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297862) (lf 860285396503117862) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974959) (lf 9002983966861419020308) (lf 974959) (lf 974959))) (node (node (lf 1155085) (lf 102265521111098) (lf 1155085) (lf 1155085)) (node (lf 1089973376620322978) (lf 7084369475098456277038) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1549304248956297302) (lf 1099000916973879352) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3244315) (lf 9002947946860493013028) (lf 3244315) (lf 3244315))) (node (node (lf 7748434236364146507923) (lf 702640714760290320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 8265123242996786741326) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 6936714436824497684488) (lf 1990819) (lf 1990819)) (node (lf 3227975) (lf 936852081955274800) (lf 3227975) (lf 3227975))) (node (node (lf 85837127663781805736280076) (lf 917528) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 945832893937762316) (lf 565315) (lf 565315)) (node (lf 8389566579) (lf 7674674273965792755724) (lf 8389566579) (lf 8389566579)) (node (lf 3375481) (lf 936849883737489464) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074183301) (lf 12215148598) (lf 11074183301) (lf 11074183301)) (node (lf 1515685) (lf 105564793733166) (lf 1515685) (lf 1515685)) (node (lf 14027448465) (lf 122606955561002) (lf 14027448465) (lf 14027448465)) (node (lf 1958111) (lf 9002776810074652622884) (lf 1958111) (lf 1958111))) (node (node (lf 3154255887) (lf 1008919577168183374) (lf 3154255887) (lf 3154255887)) (node (lf 7852236857) (lf 8043744282121173909550) (lf 7852236857) (lf 7852236857)) (node (lf 104576584825608357357961242) (lf 6376095812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309861) (lf 9002812839971183280166) (lf 3309861) (lf 3309861))) (node (node (lf 12282159239) (lf 783705508053106704) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 1135026961187274842) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16846266603) (lf 972852292208689160) (lf 16846266603) (lf 16846266603)) (node (lf 3211601) (lf 1098992666072973360) (lf 3211601) (lf 3211601))) (node (node (lf 778273) (lf 102262634922008) (lf 778273) (lf 778273)) (node (lf 12027736546106338197510) (lf 1004406080929234964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13872528070710259515480) (lf 7674584206371291693076) (lf 13872528070710259515480) (lf 13872528070710259515480)) (node (lf 3441023) (lf 9002956967253887303740) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13356032135) (lf 1597552) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 117660227125306) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698569875) (lf 134153237332016) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 7969795170742057713700) (lf 17248821441) (lf 17248821441))) (node (node (lf 26939175854089) (lf 119857707090010) (lf 26939175854089) (lf 26939175854089)) (node (lf 93694038668630720082395158) (lf 864791191529979958) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826911) (lf 936859779543466058) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 6936777505910978658346) (lf 3309873) (lf 3309873))) (node (node (lf 84628054252200188107194376) (lf 927820696129224720) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106115557187741) (lf 1004403881100640264) (lf 106115557187741) (lf 106115557187741)) (node (lf 1957999) (lf 7674692286165279014920) (lf 1957999) (lf 1957999)) (node (lf 3178845) (lf 9002857882564526833714) (lf 3178845) (lf 3178845))) (node (node (lf 1564815) (lf 123152819290136) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 1004393987374891044) (lf 1663051) (lf 1663051)) (node (lf 16846250203) (lf 891794094777827348) (lf 16846250203) (lf 16846250203)) (node (lf 927848735286345744) (lf 1062968266563715140) (lf 927848735286345744) (lf 927848735286345744))))) (node (node (node (node (lf 1204357) (lf 113260637044760) (lf 1204357) (lf 1204357)) (node (lf 1008911880453062800) (lf 9297942725255005323292) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13960298636) (lf 1004417077119418404) (lf 13960298636) (lf 13960298636)) (node (lf 139104664527037) (lf 7674692292762348781588) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5033385995) (lf 100066497790006) (lf 5033385995) (lf 5033385995)) (node (lf 62125695688721) (lf 14362214486) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116164807) (lf 105015709040696) (lf 135804116164807) (lf 135804116164807)) (node (lf 3244301) (lf 8707709969688055742500) (lf 3244301) (lf 3244301))) (node (node (lf 5570207763) (lf 1008885487810838544) (lf 5570207763) (lf 5570207763)) (node (lf 8120639543) (lf 8265105220901695832128) (lf 8120639543) (lf 8120639543)) (node (lf 9445746397715736690848) (lf 630578719186059272) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3473729) (lf 846777889042399280) (lf 3473729) (lf 3473729))) (node (node (lf 1286173) (lf 981870486713761816) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241712) (lf 1004392886252634124) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7718199347) (lf 828739301008605196) (lf 7718199347) (lf 7718199347)) (node (lf 3342701) (lf 9002857885863061717048) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4630585349) (lf 878307490923020316) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 927827292662120476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8781650092016033906830) (lf 122606687125542) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105595) (lf 6936723459416915230756) (lf 2105595) (lf 2105595))) (node (node (lf 9887580933094851559428) (lf 927847087293972544) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4094107699) (lf 837765196256067630) (lf 4094107699) (lf 4094107699)) (node (lf 1777879) (lf 936852082962071612) (lf 1777879) (lf 1777879)) (node (lf 3473693) (lf 9002983975657512042532) (lf 3473693) (lf 3473693))) (node (node (lf 1677893637) (lf 102264245534736) (lf 1677893637) (lf 1677893637)) (node (lf 94902964506261946789871642) (lf 1008919574282502222) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315693605) (lf 738665111853760520) (lf 7315693605) (lf 7315693605)) (node (lf 3162443) (lf 108856349327408) (lf 3162443) (lf 3162443))) (node (node (lf 103914386186381) (lf 927837185984806936) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 76972190040076) (lf 1630403) (lf 1630403)) (node (lf 16913441010) (lf 7674692288364302270476) (lf 16913441010) (lf 16913441010)) (node (lf 3506553) (lf 8707836081472738623544) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1543577607) (lf 12886237248) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 11677925422) (lf 1400875) (lf 1400875)) (node (lf 15101206673) (lf 105015306240048) (lf 15101206673) (lf 15101206673)) (node (lf 8658067577) (lf 90164517273636) (lf 8658067577) (lf 8658067577))) (node (node (lf 9731956871) (lf 113262784872526) (lf 9731956871) (lf 9731956871)) (node (lf 4093943829) (lf 9298122879135705120814) (lf 4093943829) (lf 4093943829)) (node (lf 999919527894007962) (lf 134153237332036) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227943) (lf 936839987327434790) (lf 3227943) (lf 3227943))) (node (node (lf 13745439023113) (lf 819734305072136208) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 138546787582064) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040943787) (lf 801715505026449416) (lf 16040943787) (lf 16040943787)) (node (lf 3227987) (lf 134148203970608) (lf 3227987) (lf 3227987))) (node (node (lf 86441664369572614215221262) (lf 105560632983576) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893165191) (lf 891794096455729172) (lf 13893165191) (lf 13893165191)) (node (lf 13872528070710259286072) (lf 6789149498030877360148) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 1335363) (lf 1098981670956793916) (lf 1335363) (lf 1335363)))) (node (node (node (lf 13745036271621) (lf 1597560) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941189316623) (lf 12483231802) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443449555) (lf 1004403883919212594) (lf 16443449555) (lf 16443449555)) (node (lf 3219847) (lf 828752495953510436) (lf 3219847) (lf 3219847))) (node (node (lf 44531361882121) (lf 123158389456992) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957927) (lf 1008906379606097974) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 111057050501194) (lf 778319) (lf 778319)) (node (lf 3424565) (lf 7969822195638356869162) (lf 3424565) (lf 3424565))) (node (node (lf 6107144219) (lf 963849492611383312) (lf 6107144219) (lf 6107144219)) (node (lf 105565801365660) (lf 891787499385962504) (lf 105565801365660) (lf 105565801365660)) (node (lf 7449731119) (lf 9002857859474782650376) (lf 7449731119) (lf 7449731119)) (node (lf 3318163) (lf 97862709444658) (lf 3318163) (lf 3318163))) (node (node (lf 2214830105) (lf 95667980976156) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519691862294538) (lf 122606552743972) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727732084797) (lf 1062930883168043028) (lf 68727732084797) (lf 68727732084797)) (node (lf 89619862257680) (lf 8707836094666878156880) (lf 89619862257680) (lf 89619862257680))))) (node (node (node (node (lf 1204359) (lf 119859854393368) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 7084387479601361141788) (lf 352291) (lf 352291)) (node (lf 15839395980) (lf 90166329573412) (lf 15839395980) (lf 15839395980)) (node (lf 1153060609606910140) (lf 936830091722784788) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 11476770955) (lf 864793393975787578) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 14630715482) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 936849882932043832) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3457297) (lf 90166128050212) (lf 3457297) (lf 3457297))) (node (node (lf 10403094675) (lf 85771570872336) (lf 10403094675) (lf 10403094675)) (node (lf 4362543129) (lf 1008911877701107776) (lf 4362543129) (lf 4362543129)) (node (lf 876647) (lf 666607514862911496) (lf 876647) (lf 876647)) (node (lf 3178821) (lf 936849882931986480) (lf 3178821) (lf 3178821))) (node (node (lf 51129505521677) (lf 11677319192) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557171361) (lf 828739303625916428) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443662515) (lf 76971988353036) (lf 16443662515) (lf 16443662515)) (node (lf 3457393) (lf 945857082321043512) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483200005) (lf 1008913529384468508) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360903) (lf 981870488727535644) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843434513) (lf 1004421475300212774) (lf 62127843434513) (lf 62127843434513)) (node (lf 2105535) (lf 747687704271306788) (lf 2105535) (lf 2105535))) (node (node (lf 9731940491) (lf 1008911880586788928) (lf 9731940491) (lf 9731940491)) (node (lf 4094058533) (lf 864786794020339758) (lf 4094058533) (lf 4094058533)) (node (lf 67626206978131) (lf 108858027065412) (lf 67626206978131) (lf 67626206978131)) (node (lf 3408159) (lf 828753594659766310) (lf 3408159) (lf 3408159))) (node (node (lf 85771907383428) (lf 119856431841296) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399648939) (lf 8265123247394833252438) (lf 103916399648939) (lf 103916399648939)) (node (lf 7986798663) (lf 6936723444023752441864) (lf 7986798663) (lf 7986798663)) (node (lf 3293515) (lf 129749620391984) (lf 3293515) (lf 3293515))) (node (node (lf 103914386137229) (lf 95665028186136) (lf 103914386137229) (lf 103914386137229)) (node (lf 178125514752004) (lf 860278798225293332) (lf 178125514752004) (lf 178125514752004)) (node (lf 7986798647) (lf 8707800028486463782924) (lf 7986798647) (lf 7986798647)) (node (lf 3375485) (lf 972880879511175228) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4765048839) (lf 14362894422) (lf 4765048839) (lf 4765048839)) (node (lf 102816082649227) (lf 113261912113206) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470404365078690807826) (lf 103360468844592) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8658034801) (lf 972867685371478052) (lf 8658034801) (lf 8658034801))) (node (node (lf 13892706443) (lf 981902379597906006) (lf 13892706443) (lf 13892706443)) (node (lf 11363716799950966112292) (lf 1008901981559586862) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 68725987057755) (lf 936857580520210502) (lf 68725987057755) (lf 68725987057755)) (node (lf 3195179) (lf 7969930279830390702118) (lf 3195179) (lf 3195179))) (node (node (lf 48932092846101) (lf 7600923328666862616592) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723839311931) (lf 860277697908342792) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224444023324234301610) (lf 828737102790721544) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424599) (lf 7674674294856513683506) (lf 3424599) (lf 3424599))) (node (node (lf 1564833) (lf 1008919572671741976) (lf 1564833) (lf 1564833)) (node (lf 1712327) (lf 1004421474092253204) (lf 1712327) (lf 1712327)) (node (lf 8389615675) (lf 765693303735009300) (lf 8389615675) (lf 8389615675)) (node (lf 10939924496) (lf 972888576092618820) (lf 10939924496) (lf 10939924496)))) (node (node (node (lf 1188963496839159814) (lf 927848737299611694) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 91277957943850287122137102) (lf 123158187999296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16376332498) (lf 122607492431922) (lf 16376332498) (lf 16376332498)) (node (lf 3293443) (lf 7748461263454904713252) (lf 3293443) (lf 3293443))) (node (node (lf 82209907429036952849072136) (lf 8053981219) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802102669463) (lf 864793391090106426) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827023) (lf 114355585384528) (lf 1827023) (lf 1827023)) (node (lf 3424567) (lf 972870983906525226) (lf 3424567) (lf 3424567))) (node (node (lf 6107389979) (lf 981863891657768976) (lf 6107389979) (lf 6107389979)) (node (lf 138551351550108) (lf 936823495659749384) (lf 138551351550108) (lf 138551351550108)) (node (lf 131407344681134) (lf 1098953083654275080) (lf 131407344681134) (lf 131407344681134)) (node (lf 3473761) (lf 9002920932959310135346) (lf 3473761) (lf 3473761))) (node (node (lf 2214797329) (lf 113260167282716) (lf 2214797329) (lf 2214797329)) (node (lf 13893197963) (lf 1004403882979688484) (lf 13893197963) (lf 13893197963)) (node (lf 68727329235005) (lf 801722102096216084) (lf 68727329235005) (lf 68727329235005)) (lf 1134996725959720976))))) (node (node (node (node (node (lf 286725) (lf 107214061027352) (lf 286725) (lf 286725)) (node (lf 6510092321) (lf 10469965852) (lf 6510092321) (lf 6510092321)) (node (lf 120410416439435) (lf 891817740586237988) (lf 120410416439435) (lf 120410416439435)) (node (lf 114852675792886373586534460) (lf 7305739396888977145876) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 9731907717) (lf 878304194132918326) (lf 9731907717) (lf 9731907717)) (node (lf 855780147877691534) (lf 119860592590926) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 972882534818578482) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 846766894463025188) (lf 3211529) (lf 3211529))) (node (node (lf 936828446616682632) (lf 138551552344184) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925158) (lf 102262635364410) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095537184) (lf 1062968266563772504) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3440955) (lf 891810587452260400) (lf 3440955) (lf 3440955))) (node (node (lf 14698127515) (lf 1134986279256981520) (lf 14698127515) (lf 14698127515)) (node (lf 1581247) (lf 1062972116733624328) (lf 1581247) (lf 1581247)) (node (lf 13577380161132323242032) (lf 6936642381429482881036) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3228003) (lf 8707836078174203740210) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1335443) (lf 13087211544) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 9297996768450533867548) (lf 1351717) (lf 1351717)) (node (lf 114912858300615) (lf 1098968476817285156) (lf 114912858300615) (lf 114912858300615)) (node (lf 1007735) (lf 9002920916466635718676) (lf 1007735) (lf 1007735))) (node (node (lf 13624369291) (lf 1008913531397734458) (lf 13624369291) (lf 13624369291)) (node (lf 133602945163411) (lf 983152) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332287348761) (lf 122607895281720) (lf 53332287348761) (lf 53332287348761)) (node (lf 3408153) (lf 7969903257133114802212) (lf 3408153) (lf 3408153))) (node (node (lf 12013756563) (lf 7600761199080276983824) (lf 12013756563) (lf 12013756563)) (node (lf 12886417590) (lf 963883577471844430) (lf 12886417590) (lf 12886417590)) (node (lf 1925315) (lf 9002677715489687502856) (lf 1925315) (lf 1925315)) (node (lf 3342661) (lf 103358656905264) (lf 3342661) (lf 3342661))) (node (node (lf 85835946946058649289785356) (lf 14362001432) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231151776) (lf 1004411577950584844) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16309182643) (lf 801717705660317708) (lf 16309182643) (lf 16309182643)) (node (lf 3309941) (lf 7969885253729721565240) (lf 3309941) (lf 3309941)))) (node (node (node (lf 11074084997) (lf 85769960579100) (lf 11074084997) (lf 11074084997)) (node (lf 1515687) (lf 1134992876326813724) (lf 1515687) (lf 1515687)) (node (lf 15101206735) (lf 1004400584847409194) (lf 15101206735) (lf 15101206735)) (node (lf 2023663) (lf 7674611236765148987428) (lf 2023663) (lf 2023663))) (node (node (lf 10537246853) (lf 107215269593152) (lf 10537246853) (lf 10537246853)) (node (lf 7852154901) (lf 927837188266770478) (lf 7852154901) (lf 7852154901)) (node (lf 50033349713947) (lf 115455096930372) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195173) (lf 1098969576328527910) (lf 3195173) (lf 3195173))) (node (node (lf 5838921751) (lf 7895990169053459496976) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 117655798153302) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315742763) (lf 74771354484744) (lf 7315742763) (lf 7315742763)) (node (lf 3457359) (lf 1098989367538040880) (lf 3457359) (lf 3457359))) (node (node (lf 846764701413179532) (lf 100063074762776) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 47834057990151) (lf 1004400583371014164) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577650871) (lf 6789140490831622602772) (lf 16577650871) (lf 16577650871)) (node (lf 3359103) (lf 7969930291925018607676) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064422562) (lf 12214796342) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16309215443) (lf 122609103093808) (lf 16309215443) (lf 16309215443)) (node (lf 8657838145) (lf 6936777502612443775012) (lf 8657838145) (lf 8657838145))) (node (node (lf 1187857) (lf 117658683899990) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 1135002771931463726) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567305453124927516) (lf 122608834805830) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3522863) (lf 936842186350526506) (lf 3522863) (lf 3522863))) (node (node (lf 84628054252200188107210772) (lf 9298023783451228373008) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389140541) (lf 860285394489851912) (lf 8389140541) (lf 8389140541)) (node (lf 1639378441399517284) (lf 9002839845076273135624) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359067) (lf 7674692309255023198258) (lf 3359067) (lf 3359067))) (node (node (lf 1826971) (lf 1135024762163740696) (lf 1826971) (lf 1826971)) (node (lf 1712265) (lf 1098983322371915796) (lf 1712265) (lf 1712265)) (node (lf 16980598971) (lf 828743699055116308) (lf 16980598971) (lf 16980598971)) (node (lf 864780748316999696) (lf 1098992666072973380) (lf 864780748316999696) (lf 864780748316999696))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214866432024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 7895990175650529263644) (lf 12953329809) (lf 12953329809)) (node (lf 15906463885) (lf 1004413778584485924) (lf 15906463885) (lf 15906463885)) (node (lf 141304224719085) (lf 9002839851673342902292) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2885787659) (lf 963870386754863158) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 138552290541646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003799) (lf 1098976173398679602) (lf 65426781003799) (lf 65426781003799)) (node (lf 3326217) (lf 7748479277853414228004) (lf 3326217) (lf 3326217))) (node (node (lf 1204243) (lf 864770297587499024) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 8265069192104676802624) (lf 1515577) (lf 1515577)) (node (lf 1013431976446263456) (lf 6567671468958578475016) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375425) (lf 97862709297200) (lf 3375425) (lf 3375425))) (node (node (lf 14698111115) (lf 837755296490422296) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 666609717040283660) (lf 1581121) (lf 1581121)) (node (lf 7852679251) (lf 7969732107153134878732) (lf 7852679251) (lf 7852679251)) (node (lf 3244397) (lf 7674692312553558081592) (lf 3244397) (lf 3244397)))) (node (node (node (lf 872488965) (lf 10469531676) (lf 872488965) (lf 872488965)) (node (lf 30239724199943) (lf 7896134290838605381660) (lf 30239724199943) (lf 30239724199943)) (node (lf 8191291231262545068174) (lf 1004400584578973734) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974943) (lf 9003074038853966594068) (lf 974943) (lf 974943))) (node (node (lf 15944059559947) (lf 102262634995770) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089971177395601554) (lf 7896026214343152943150) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1549291054346977304) (lf 105015977476156) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3375389) (lf 7969939285930133831716) (lf 3375389) (lf 3375389))) (node (node (lf 1220629) (lf 9297861653864642740240) (lf 1220629) (lf 1220629)) (node (lf 67623924949035) (lf 981897975981359182) (lf 67623924949035) (lf 67623924949035)) (node (lf 133056612024482) (lf 738665110243147784) (lf 133056612024482) (lf 133056612024482)) (node (lf 3260743) (lf 103360267518000) (lf 3260743) (lf 3260743))) (node (node (lf 85837127663781805736230924) (lf 983064) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 1004418175020449804) (lf 581699) (lf 581699)) (node (lf 8389599349) (lf 7969822179145682452492) (lf 8389599349) (lf 8389599349)) (node (lf 3408249) (lf 8707800052675719594040) (lf 3408249) (lf 3408249)))) (node (node (node (lf 738671712145571973) (lf 13087719478) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1351817) (lf 117659421818926) (lf 1351817) (lf 1351817)) (node (lf 123709085573265) (lf 891806191083634730) (lf 123709085573265) (lf 123709085573265)) (node (lf 1958079) (lf 801730896981262372) (lf 1958079) (lf 1958079))) (node (node (lf 5301739535) (lf 1008919579315667022) (lf 5301739535) (lf 5301739535)) (node (lf 3825508373) (lf 8265105211006091182126) (lf 3825508373) (lf 3825508373)) (node (lf 104576584825608357357895706) (lf 14966030404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326245) (lf 7969822193439333613606) (lf 3326245) (lf 3326245))) (node (node (lf 14429642887) (lf 9297942718657935556624) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 123153356292192) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906726091) (lf 1062924286098276360) (lf 15906726091) (lf 15906726091)) (node (lf 3244369) (lf 1062968266563715120) (lf 3244369) (lf 3244369))) (node (node (lf 221207) (lf 1135009369000722456) (lf 221207) (lf 221207)) (node (lf 12027736550504384708614) (lf 105013293121556) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13872528070710259515448) (lf 7969732111551181389844) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 3473791) (lf 972880879779774524) (lf 3473791) (lf 3473791)))) (node (node (node (lf 7305658333200028598407) (lf 983075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (node (lf 16309182611) (lf 134148203995184) (lf 16309182611) (lf 16309182611)) (node (lf 141304157438144) (lf 801730899799851044) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 44533509398543) (lf 119859854639194) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730989123407855654) (lf 864791192066850870) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794719) (lf 1004418179181199434) (lf 794719) (lf 794719)) (node (lf 3326257) (lf 7674647268860702900266) (lf 3326257) (lf 3326257))) (node (node (lf 1269787) (lf 9298086833846011674640) (lf 1269787) (lf 1269787)) (node (lf 139101174472891) (lf 105012487815176) (lf 139101174472891) (lf 139101174472891)) (node (lf 7584211047) (lf 7969840191345168711688) (lf 7584211047) (lf 7584211047)) (node (lf 3244381) (lf 891810587452407858) (lf 3244381) (lf 3244381))) (node (node (lf 1826959) (lf 123153356161048) (lf 1826959) (lf 1826959)) (node (lf 12175328519692063694914) (lf 860280998322323492) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250171) (lf 936830091722620948) (lf 16846250171) (lf 16846250171)) (node (lf 963877532305375248) (lf 1098997064119550020) (lf 963877532305375248) (lf 963877532305375248))))) (node (node (node (node (lf 1335429) (lf 113262784528408) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 6863008536317934354460) (lf 1335331) (lf 1335331)) (node (lf 129756332376204) (lf 1004418176631062564) (lf 129756332376204) (lf 129756332376204)) (node (lf 1153060609606975724) (lf 7969840197942238478356) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5033517067) (lf 100066497855542) (lf 5033517067) (lf 5033517067)) (node (lf 62126769446929) (lf 14362280022) (lf 62126769446929) (lf 62126769446929)) (node (lf 118211661586583) (lf 122607895085112) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293453) (lf 9002857874867945439268) (lf 3293453) (lf 3293453))) (node (node (lf 5570256915) (lf 79172353589264) (lf 5570256915) (lf 5570256915)) (node (lf 35737953558553) (lf 963875880890449984) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 630578720796672008) (lf 843877) (lf 843877)) (node (lf 3506497) (lf 101159633616944) (lf 3506497) (lf 3506497))) (node (node (lf 15944730714125) (lf 1008892084880637976) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788228421268288241696) (lf 747674510333100044) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577896691) (lf 846753699786522636) (lf 16577896691) (lf 16577896691)) (node (lf 3285391) (lf 891813885987291192) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 927831143905607708) (lf 1409392645) (lf 1409392645)) (node (lf 12282355879) (lf 927827293198991388) (lf 12282355879) (lf 12282355879)) (node (lf 1712209) (lf 1004413778718703654) (lf 1712209) (lf 1712209)) (node (lf 2105591) (lf 7453232293481722200100) (lf 2105591) (lf 2105591))) (node (node (lf 1206973497100812292) (lf 927848738507571264) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3825623077) (lf 7600923345159537033262) (lf 3825623077) (lf 3825623077)) (node (lf 15101272279) (lf 103360267542588) (lf 15101272279) (lf 15101272279)) (node (lf 3490077) (lf 1098968476817260580) (lf 3490077) (lf 3490077))) (node (node (lf 10182728842672787832836) (lf 105562780467216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550665770) (lf 9298167932724164952142) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852564549) (lf 8707601867903835865096) (lf 7852564549) (lf 7852564549)) (node (lf 3195211) (lf 114354578554928) (lf 3195211) (lf 3195211))) (node (node (lf 88521223348365) (lf 963865983540641816) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 1062926485121916940) (lf 1663171) (lf 1663171)) (node (lf 2023543) (lf 936825693676273676) (lf 2023543) (lf 2023543)) (node (lf 3539321) (lf 9002983986652628320312) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2617319431) (lf 13087801408) (lf 2617319431) (lf 2617319431)) (node (lf 32438747488267) (lf 138550143057966) (lf 32438747488267) (lf 32438747488267)) (node (lf 15101206673) (lf 122607492284464) (lf 15101206673) (lf 15101206673)) (node (lf 8658067569) (lf 891802890870849572) (lf 8658067569) (lf 8658067569))) (node (node (lf 11745239183) (lf 1135020366734786638) (lf 11745239183) (lf 11745239183)) (node (lf 7852236837) (lf 8265123225404600696878) (lf 7852236837) (lf 7852236837)) (node (lf 1126021967331868826) (lf 134148203995204) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3309863) (lf 972868784883269670) (lf 3309863) (lf 3309863))) (node (node (lf 48929945346057) (lf 7084387473004291375120) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548349) (lf 630578720997998600) (lf 1548349) (lf 1548349)) (node (lf 16846250187) (lf 7674647250169005228040) (lf 16846250187) (lf 16846250187)) (node (lf 3277139) (lf 1099008059235991600) (lf 3277139) (lf 3277139))) (node (node (lf 1319067) (lf 105561169854488) (lf 1319067) (lf 1319067)) (node (lf 14430036103) (lf 1004411578487455764) (lf 14430036103) (lf 14430036103)) (node (lf 13872528070710125068344) (lf 6936723450620822208532) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 89619861536784) (lf 9003074060844199149628) (lf 89619861536784) (lf 89619861536784)))) (node (node (node (lf 9739988966106397196292) (lf 16912769148) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 25841409253391) (lf 138550948364346) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564352149) (lf 1004406082942500914) (lf 14564352149) (lf 14564352149)) (node (lf 3227907) (lf 7305739405685070168100) (lf 3227907) (lf 3227907))) (node (node (lf 44533509398541) (lf 123156242038880) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107957911) (lf 1008906380142968886) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843423) (lf 1062960569982378058) (lf 1843423) (lf 1843423)) (node (lf 3506485) (lf 9002857878166480322602) (lf 3506485) (lf 3506485))) (node (node (lf 3959644179) (lf 963849493148254224) (lf 3959644179) (lf 3959644179)) (node (lf 138551351550138) (lf 1004411577682149384) (lf 138551351550138) (lf 138551351550138)) (node (lf 16040943823) (lf 936823494653018120) (lf 16040943823) (lf 16040943823)) (node (lf 3375457) (lf 1062947375842623538) (lf 3375457) (lf 3375457))) (node (node (lf 2214830097) (lf 100066027552796) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 860285396368900132) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727732019293) (lf 1098959680723877908) (lf 68727732019293) (lf 68727732019293)) (node (lf 107212048302096) (lf 9003074071839315427408) (lf 107212048302096) (lf 107212048302096))))) (node (node (node (node (lf 1597575) (lf 123156241842200) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 8043618171436002656284) (lf 1351843) (lf 1351843)) (node (lf 1695823) (lf 122606553104420) (lf 1695823) (lf 1695823)) (node (lf 1139548161054703804) (lf 972858889278619668) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 13624254603) (lf 927843788759089210) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 138553095848026) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 1004417078461595704) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3490065) (lf 1062939679261229092) (lf 3490065) (lf 3490065))) (node (node (lf 12013707411) (lf 6420169578360718196752) (lf 12013707411) (lf 12013707411)) (node (lf 8120705081) (lf 105561170247744) (lf 8120705081) (lf 8120705081)) (node (lf 942183) (lf 6789068426640514777096) (lf 942183) (lf 942183)) (node (lf 3195205) (lf 972878680487821360) (lf 3195205) (lf 3195205))) (node (node (lf 33537050976269) (lf 12214255640) (lf 33537050976269) (lf 33537050976269)) (node (lf 141300197728441) (lf 1004403881369075724) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577880275) (lf 1062926485121531916) (lf 16577880275) (lf 16577880275)) (node (lf 3482023) (lf 972878680487919672) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 89620667564060) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 1008892085954936860) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62128917192721) (lf 122606687322150) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056439) (lf 9002758795676143108132) (lf 2056439) (lf 2056439))) (node (node (lf 10537246859) (lf 1008913531800387648) (lf 10537246859) (lf 10537246859)) (node (lf 4094058517) (lf 9298023799943902789678) (lf 4094058517) (lf 4094058517)) (node (lf 67626206978123) (lf 122608834625604) (lf 67626206978123) (lf 67626206978123)) (node (lf 3440927) (lf 846767993437683750) (lf 3440927) (lf 3440927))) (node (node (lf 1237015) (lf 123154966773776) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 981902374027870294) (lf 103916399648923) (lf 103916399648923)) (node (lf 7986798631) (lf 6789167505832317108232) (lf 7986798631) (lf 7986798631)) (node (lf 3342667) (lf 134148203774000) (lf 3342667) (lf 3342667))) (node (node (lf 720662262378037388) (lf 95665565057048) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1459221259480481796) (lf 1004393986301149204) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986667575) (lf 9002947933666353479692) (lf 7986667575) (lf 7986667575)) (node (lf 3391869) (lf 103360267583548) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9597689991) (lf 14631067738) (lf 9597689991) (lf 9597689991)) (node (lf 129205167055019) (lf 117659958689846) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512451469747699730) (lf 122608163455024) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8658034785) (lf 90166127886372) (lf 8658034785) (lf 8658034785))) (node (node (lf 11745222791) (lf 1008923975214694486) (lf 11745222791) (lf 11745222791)) (node (lf 11363716799950966112276) (lf 1008901982096457774) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 53332555816989) (lf 945864779774967878) (lf 53332555816989) (lf 53332555816989)) (node (lf 3244331) (lf 801734195516145706) (lf 3244331) (lf 3244331))) (node (node (lf 48930482233353) (lf 7896071233846752313360) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094124061) (lf 1004392885984198664) (lf 4094124061) (lf 4094124061)) (node (lf 1941613) (lf 7305739390291907379208) (lf 1941613) (lf 1941613)) (node (lf 3490135) (lf 7969822200036403380274) (lf 3490135) (lf 3490135))) (node (node (lf 1826977) (lf 113257214492696) (lf 1826977) (lf 1826977)) (node (lf 14027382921) (lf 81370236551188) (lf 14027382921) (lf 14027382921)) (node (lf 8255135803) (lf 6789167512429386874900) (lf 8255135803) (lf 8255135803)) (node (lf 13087408144) (lf 1098989367538040900) (lf 13087408144) (lf 13087408144)))) (node (node (node (lf 1188963496839159812) (lf 1008913530592428078) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 96218744414351) (lf 12885819456) (lf 96218744414351) (lf 96218744414351)) (node (lf 14497235092) (lf 1004411580500721714) (lf 14497235092) (lf 14497235092)) (node (lf 3318163) (lf 7969822192339821985828) (lf 3318163) (lf 3318163))) (node (node (lf 114908697059469) (lf 10939727984) (lf 114908697059469) (lf 114908697059469)) (node (lf 100617327796375) (lf 9298023806540972556346) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 1062963868517261392) (lf 1843297) (lf 1843297)) (node (lf 3506487) (lf 1098971775351947306) (lf 3506487) (lf 3506487))) (node (node (lf 85232590957988797898440714) (lf 1008885488885170192) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 532543) (lf 1004418174752014344) (lf 532543) (lf 532543)) (node (lf 62129856946225) (lf 9002947931467330224136) (lf 62129856946225) (lf 62129856946225)) (node (lf 3490145) (lf 7969930286427460468786) (lf 3490145) (lf 3490145))) (node (node (lf 4362346521) (lf 117658213859356) (lf 4362346521) (lf 4362346521)) (node (lf 15772377291) (lf 860290893927120932) (lf 15772377291) (lf 15772377291)) (node (lf 68726792364093) (lf 7674647256766074994708) (lf 68726792364093) (lf 68726792364093)) (lf 286744))))))
set_option maxRecDepth 524288 in
private def p29556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe34147443589fa10d2132c22304c909a6111826884cf088c13344d389f2134a204c3b70811021e1128086885f13f4217442d89fa10b2219c4fd08650c1e1c5830686170e2c185430d87160c321aac38906a90d3e1c4834e869b0e241a6423f844208fa135c22304d50aae11282aa855f08941574473877211ca250c4fb0941127e27d849e893b13ec24e430587160c12184c38b0611270e1c489c28567089415942ad844a0ab2158c225056109b6111826c87b30ed41ec449989f6126224dc4fb09350e8e1c383a2874b0e1c1d243a1870e0e8226dc4f909b5135e27c84d689ab13e426a44d989f21362287c4f70a1d143627b850c8a2713dc28950db876a436a862c2232189426e105909aa06f13ec81b505b844a416a820c38b2081439e0b390e58ef61aa63d986a8a1c7398c2fc8e5ea1c3114c08346bd8d7a075286fc03f07811d7e3c0875e8dfb1ecc37e47a78e4a1e9a86ec20b074d436e03683d89be7037c06d802a9b3b13bc33385068a2312e4288419f9be63cbc0cf8d9ca1b310e45464d7183f61e0c0d586b98e361ae2692c5e7069d142e277850a9a2f1dec3d8c7b30f61342e6b88d17034606946854d179a4a067c68b4d719a42344c0d08d70a1af18dc31f8616a1ab0edc2ad852e86a30e241a846e38e1a1b8a869c6390a961872868c5e706a1433e33583a48d1b1dd434650cd819a09f2865c20906e2431a1a9c38906a543261c485e706a5431e0c281c2a18b156c054826aa18719542d78602851b0e3414650c1870e082c1d050bf851242f62bc852ea1770874047825a875319b41d450b9a172350c07a8d94a17303dc07c8d10a16f379c6a1815b1e3d42d6026813ca167195c30143bf80760efa858c3890b3216741a750af843a025c12d422b843e08aa856c59b08fd19ce2998547075a0874047803b0ce51c963ba87248457012c11550ab8c2a16d2854c7270d471c3435150a78cda115428950a58cd61872851c77d21431e7c3ce858aa13f19b410983a6a13b15cc1c28295019a09ea84dc373213319ac1d350978cb60e5a84ac4ef0cc610fc2845093875a0efe29983bea12335dc2c18d46a11f0ed427e84fb07b1423610890768a2b19b428a410d812e0962083c10d03b6041a28ac4f70426145274fce9f0a7214d47f94e9f9d3e14c47504ff7a11a3f9429b8ff6a11b14c42998fe6a11704ac23942f187060bc2844c6870e3d41961bf9064a10f00d41df5085805605241538308a10713ec0a7802b030207c2372c7c90dc942060ee81ed020941fe3bc907d8f821ac283dc4ab2051404e2c590130e8117862f185e10a5d41e6107907781ae042a83ac5530af941ce1c383a8a0e3179430e506f82ea133a218c4fd01c610c2836c5e908d6135a835c4ef040e419428490698e2e1dfe3c0877ea0cf083c0855065840e0e6a831c049203200aa830c5df02fa0ce282fc4f70a21417627c83890be2194282dc5a702560aba0e3c0d7041e040a0e2c1c503ae071a825c5232096159a82cc54100ba0f3a82bd00100f21b1e36386878f761a1a82ac4572041414e22c847ca0a31e3c364504f8bf2159a826c7290e390eee1d683baa0971e343dc8784a09315142b243c1875a0f02823c5470ac9411606481b1036e07c2821c3bf0ace40fe390878f8f521e3a36dd03f0db519ce12d86db0ce61c741e050418b8e054418447358e6a40fe3dc871ca07b358c0798f1e845300ec10e853b045140ee29b803f078140e62d285f1056140de2e38151093940d60fd81d50a0e1aec3e48776a06702e439a87b90d2140c60a185b902d640be2ea902d8d561e043da502b83b607641468647061540a61c181410b760bcc2ea90278df21f243d650258bca135a811c09d0191408627b8514a03f406409e501d8bde0d3a80dc52f0afa16643285019823a046c0f844318af610c2145c38d0515405e27e857b086918860d881b7017e405a30fc61f0c6a1882806c2252019405e0a781f08db313f421846838d061b62398c7750e614056319858b0f8e404e3e48798a0231ee439a47298ce61ca277cc7b90db51d5e33a8736800f001c001854704b11d562a385451df11cae25d8489164519ee33d87568ceb19d4395473d8e721ea43aa46dd8ace159432b858a850f0e34143467f8cfe1cf2369c6d30f761b72368c7b90da11b7e3d486de95df087c11549c98efa1a763cf869c829f052c0a7802a829305340a4802a874f0e1c1d349c386da082c1d3439986fe0e62043c11f055d0206040808700550c4618889c906420c544e149c986222bbc18989d686230c7c188831d1391403e22283d8a01b047c2ce82aea01707640f081c2a013076c0f181c29f733ee416b8e80a0070bd41935001843208a27ffc221054a08fa3fbcffd0fee3ffa7c7cf8f20020ad41648e6aa0033d9c15b8e8c8fef1fdc74b82b71ed93ff680182cd056a0b247384881a0020b341648e6290f718f431a818506a11fde15d82d11ccd1fa63fb88c30fd20a5443d47f79ffa220414887f6a00f394c1628f029fff400c7ff5005823e00ac29582b0a007400c16082d71cc9400e74282bd1ec5400672882d71e493ffe7398f59058a3e527c7cf5d1cf60af47c74ffd85260a5c3f04ffb80ca01a40f843bd875a0ef26c0cffb1ffa00bc0198d809ffb3fec68d80391a153fee0188037007a34327fcc207072d) (ReplayFast.packedGroup 6 0x46ee2b9858a80bf011402f802aa373078c08551b78d521c4c1cd51298bca44a28dac3f90972143c28681d70c6a13628d9c66d0a25440e1039102a27f09a4132855b227d011e0238aeea3631adc38b51af819e03ea89bc669226d46b60ed83a6a3571d6c3bb850aa35308f4151802aa1070304841517f82e645fa8d3c181030600aa8bfc36322fd42661079098a34b061c0e151a385fe0aba8d0c7690e85467e0c290c8a33b060409c81c0a337142c872816ca297452c26c51998c6e18fc30e51978d321e528cac5c30ca1464e2ba84228b43168432851918aea09ea8c7c20b218d46360268aeea3171c5c8c4c77f0a15461e23284d70c7e1272835c0cd0ae641aa8c2c4e30cb214228c1d02520b643428c0c64106a545fe2ee833aa2fb1544133517b818a44ea8bcc7a50e2145de3a48788a2eb031489e51738cd2448a8b8c20d0cda14428b7c20d2255446606581d1223145b60c39128a2d7114c89d50f3a1e616228b4c733079d459e28590e502d5459631a863909b2135c862846d1be60a2a8b1c0c7027606fa853c663214e42528b0c3ed0845445e3329116a2bf19a487c515d850e0a342bc826aa2671794899515b8ae2162a88ec6692239446e334911aa2b31b3c3935157872e43dc0b5515581a210928a9c66922a3114488e514f8be2136a8a6c08b20f105c60b881aa8f73084c3dc514b87da43fe2b890fea29311443e251478732443c07d42a98bd60aa28a2c0d502150aa60c482a906a9450e82d8354a22f445c3d18588a2831f141be513f832213623e2c4b90a291af683e86bc8d731ae43e2513d886e44ee04581068d6b06b435a80faa273429c2845137841a144a89ac18709b144ce23284d2a26315c4211512f8abe1072896c1e3020944ae25c850ea2530fe426c5127a0a2159a883d1070845444e0628209222544961fc8430a247083428851218f42162a88fc1910be2136288ec4b90a19446e1098510a2330cec12a828aa22f07e488ac6650731444e06c8108a223114c084510f8d3e1c5a886c0d70515442e3338398a21302b4883c3ed0835441683f81aca207199c1cc9101a0d2142287fc0cf084543f6879858aa1f7179426c47a38e321e8a353d07d0d4d43e61088510a1e743cc28550f78d561c5a87ac50921e71dfc3d050f18af60a2a877c57504f91a86350858a8d6b1a7435a50ed8cf61c8a875c5db099943360678680a17f141c853c605212f1e943bc5087a12a272407e43a9870e0ea2842c7250d7d1b8e37186c0a0f73c8c7708f170ce63652030c20b20e5017e02f806103e141be0ea8788a0d703ec2c486a18d421e8a82bc3d3093d413e09582b0a08b395429b8e62a08719642718506a06b04ac2d382b0a06310dc815c0ad020d40a630185310c09188627d8620a01f01248225005871642127fcc4ef20691f4e1d690428fa30e3485f47cf8066415a3e6c4a920611f2e18d90288f9314c482747c786fe41aa3e0c31b20f51efe11290048a2313dc28847bb870a43323dcc4f7214d1ece11085e08f530dfc84b479f875a421a086c54902191e06278906e8eeb0774815439b86fe0e6a13dc38504f5096e10e825a84b3087412c43f787620fda284c4ef0a110f261d783c8879f0ebc1e742f387060bca119c21b046508c610d8230846b086c11a427d870a09f21f9c3b107e50bbe1c182ee85db0e0c176433787020cda3b5c37f1ff10e5e1bf8396872b0dfc1ca439386fe0e4a38dc3b5201d117e01f83bc87670ecc22f43cb875e0f2a1e6c3af07990f461d783d088b70ecc22d44638766118a22ec3b308b9133e27884ce884713d421146bb8e361aea38cc71b0e311c2e38d870a8e031c6c38046e78e361b9a350c71b0d4107563c081d48d6f1e0435b47498f021d22386c7810ed51a7e3c0869e8d571e04355400f8e1a003a377c70d0ddd1b3e38686ce8d331c3434c468f8e1a1a3a33ec7750cf91d463ba87508d2f1dd434b479d8f3e1e723a3c79f0e8d1bd63d986f48ebb1ecc3ae47a58f821efa3b4c7c10ed11c163e087048de71f0437947858f921e12340c7c90d011d9e3e487668eb71f243ad47418f921d02381c7c90e051be63e486f88f2f1e5c3d247718f2e1dc23b2c7970ec905fe3d4817e8edf1ea43b7474f8f521d3a39cc7a90e711bae3d486ea8d2b1ea434a47638f761d8a3a6c7bb0e991b0e3dc86c28ce31ee433847538f721d4a319c7cf0c651eae3e986328f171f2c31947898fa218ca3c3c7cd0c651e163e386328b831eac2e045238f0e148a361c7850a451b063c585228d7f1e2429141d58d82075235dc6c303a91ab635f81d48d031aec0ea417f8d5a05fa007c681001d19f633e800e8cf319e400746778cee003a338c671001d1ac60fd84ef0a121de43e086b102e606ac3df85dd0c061ddc3e48703058e0ce219ac38106690ce61c0833886770e0419d44cd89e21332248c4f30921124e2798492884b13d421243f187620fc21fac3b107e90fbe1d883ee88c30ecc230450789de141a282c4ef0a0936761038d9c9a4b0e24692502589f24092867c387219d0ea610983a8a1a7190486950d584464352868c38921a1432e06290caa12b081484a50658cce4192857c549215d422e2d3908aa0770eb481d50e9841a417a81cc225207141861c09060a0b30ebc82c506d89f241b280ec38920390a261c68288851f)) (q (ReplayFast.packedGroup 6 0x6140e04629861e42543bd86fd06da29d4310832514cd18860a0829f0c520bc2266c8af212a1ddc4d7843f040a13bc1c384cd074e32dc7e78fc90c6e129c43a8871152e0c94222862114ce2a340b781412199133645790950eee26bc18787790f4a1d9c3bd86fd0cae0db453a85dd0c06133454e818722c60c9453a887110ea299c8e28141053e3e1417884a70b6e22ac54b44cd8b5605f482984cc915f42543bc87a50eee1d04381843f040a13bc32b83a120e60db431b863914ea17743018901153a05f483082bb053e3c845338295115e446452a490190e221d431a818722da13648b19165151a0fb452a80cf232523f62df82f09157119426a849d0802053a423c431218a42ca310c1c322c6070405f814f0272188424f8067005512c6228851481df03bc2588b1d10871144895471b88021c360c784d88d63007409e467987f219e2258c4b108a22a8a353c6a7034d1a7635b81aa8cf318d431c85d989b215fe0f186d884e70c9413944b1a3662a8a0e8c6b70e1103be503894301de074455384e3212a1df43ce843f0cb212c426791bb14a9133e14a8a548963138c84a87770e8210fc2678a9d0be212c2267c4e3212a1de40fd907d02ea2ad40d544b1832244948a58a8c85cb0124811417780920322077c1d10cb203bc4b28b1f15fa28ac21f814589c61ac2077c6590be603bc522892d144a10fc2ee814509ba28f42588a13052a05dc1928a19053e471478541778ae60a540668a25028a137451e85dd0702081421f865909de41cc78e86370c6a05dc37287850f7608b426782e51431133e457816f20da135c827830682ef0a5421f884710861a6c0bb44b1840a10fc5129125146e033c2b884cf061e0c9450c829f0962073c0b7871b20da142c2518999094e28ec232856f8b6a11f2258c38109de0ce438487050efe1e2c28585b7094612c2267d125146e15c40678a250702081421f84ef20e618dc31a827314320a7c2bf87770a16128c258816f09ae136423283ed1476108c2df917689630e0419c87090e920754212813f028e0f0c24f8a3a84e741cc12bc6390c6e47220a2c5dd040a10fc4238843212a095c85387790efa158c2b087a50f3a17648ad856f1426033434e40ef8cb207ec27180ef130a256c1c081730bba1ac421c896d028a25342b9827303f613bc48c813303561abc83e87850ef216dc28384a3094e25dc0a8905684e7255414f83390e121adc0d581331231051621890b307da0fe412a897d067609cc26740ef89c607ec32c84ef1156240447e8b07070205cc2ee86b108762ce4077870d15c603344e6832515f20a7c19c87090efe1adc0ea8507026206b40a28141028e02bc05884b10eca19e24e6cb070bba05cc27181fb0cb213bc8398637139a1ddc35787bd0a0e06ac30184a3025e16ac16982c7090240d478049cd8e0622bc19c829f15f122be1c087030d020ce409f829d06111c360b9843121660fb41fc825516960cec3c082738e1a1c22077c173070203dc07781ad0d5e1c0c3408339067604fc14e829f04aa2be48598ae304e61e1419285b7061122ae2718659087e1ac453a41d183a2281a38dc77b0eee1bf4381857f05da0cdc320822d04aa0a222dec1e309b115fe38187410672108c0b7852387da136212bc5dd0702081414a88471086196427785090afe429c3bb87790f0a158c2b087030f4a176438d832514320a7c2de83370a461b7c12b83388e3716dc5098847108641cc8de863906720cdc8e4817b04b2286436f85bd0a4507464a18aa721e2074454046c1846e0a241438647238d0746271857f052a07ec21b91850ef241f40e8877b0d5222ac52a86c1061e0c944d788af14cd1b0636090728c5316fc25a8a968aff18a42bf90a68d8318dc31c91c914ce18d421b81fb230a1ddc3a086c10bb62a740c8871b09b2458454646c1870621cc43784e303f646143bc87a50bb241f409887770cb213bc85390290f0a15842de85bf0d822a5c4e681af156b04cc4d749cd870602bc058800f028a1a040b78175153a119426b48ab886e07ec8c2877920fa1dec354865909c61ac4455830f064a273457488af826605040d780f302c522ae21b865909c61ac414a8ab503f646143bc907d03a21df43ce87770e8241cc31b863923922ba488380ad115618a42ed8b031602157c2c248ab870610dc32c84e30d620a5455a88ab115e07ec8c287790f4a176483e81d102621ddc27790a72052157c2bf85610f0a16f43608383115622bc3a081fb09de02b405780b1001e0514340817516062c0638d8b0083a3074407581ac8e3718e431a80e307f20a3421a84d304721c6a883c1af02662732580c437220e2c028e4c237051a471e0f4830aa1e343c450351c5855a0aac093906ca387119481b471b88ca1c6a8dec29d053e286411b830684af05ec12c41778ae603342ee820501fa03ec01791bd0f321b94381909d04fa1b7412b80570d2219c41508177067146f632c91baa2b7081432c85090efa1e743bc87a50eee1c0c42388430bba429c81485610ade1a7406791190af628da34ec77d0d3a1ddc38180fd01f600bc36ec0b902f6023c19d456f8d221a5c36187930ade1b72878c4370cb207ec8c2877d0f3a2a9c8ad91bca167038c87845d98b5a176485951c1816e46fe34c872682e31c9c1e04131826205c28dec4451519) (ReplayFast.packedGroup 6 0xf04393868f00f2039c9228b89837a05da5b3cb5d17e6300c29b924907821c9c3478079248a03e460d8c1084db09b45de838b048e090c6018c9519aa403415b8c7884db2ef41c58247049209b46038b6b1712403415b8b66980f09b429d838b177a0e341218249249208fc028824707821c9c347807b245a301c920847b02c20adc6434c0799560adc646426d87162ef41c682430492492411f805116ba3094136924517df479c03c426d87162ef41c68243201a2fdc11f801d002209b45ff8957837a04f2136cbbd0492090c5ae921f180e091c5fd8bf324920e2432781ed03ba0e1c1c88c1b0866304408580f912ae2574195842117de09b46064c1b881a10446068c1b1842151429985ff0fa54926020803516b92f1615b922d1789491e15c922d17ed49165f980f31721490e01a83c1211201e2920c24704862fec8fbc0410a7647da371c5490dc642ba91fc68f00f548f618d832314b5486e1c4838b071a486c13246ad8dfa1ab291dc143238e48e68168166a46f016403d523581e601e2919c5250b6948c68df9210a45f0b1463c522d87120e2c1c682ab003a08fa915c08f016d09b61c4838d0ab602a41365189a3121bfa914c4ab1679489e33d872ea44b12a4255897292ef25dc48c84a713011b1e3639000a44713d406881d4a443243418c890ea43f0e2c1c6921d80da08fa90dc01b047d48660b0807aa42f025c2a483f4a41f1bfc3558166a4070e241c5812b0b4e0aca58fcb1f06362bb2620c389071a481a618ca81062e299a616c389071a45f25f5c1bd06e92ef69078bbd24062fac616824d186130b61c4838b05720b4c6208c2d242b167415652138c2e0dda908c08f0171483e901918d17d548362a390baa4171a543645203a40630b415b8c3124130e2c1c38326a40f027413252058b2a04641d9520387120e2c1568a3b0b3a2ef416d8c40a40318541bb4b4b8ae62d2a8ebc4a923ad47fe1b387a8a3fb0e042ee8784a3f71be438751478cca080c14b9146a3f301048fbc3bb22b3456480051f58446088414451f388e212822d0c5a50b410bbe2dd829f062a0bba8f8ce0b1f620b6c73d51ef8b6642f28f6c1db0db1464e0689192943313742ed865903f646141b58a18960308140678b010a1547ae0628209038547a602b803500f6479e84483bca3cb16e40a1865f040240be8178166a3c706442f884d69457196451551e181a60354015510fa21e0e6a8efc1730bba0ce28eec65909ba142282ac21120a946be102843b235d476e2df814705e54766146915d0c72270a8ebc1430b7212428eac6fd0e0d1e2e382878aa12f10e44d24607a12e181a8e9c7010f05418e04e822320c5474604591b2a20b07ec0ba84df220a141a0e8c1fb03a146ee18d91ba953f0c6c0a085bb05e528065008a9f09be2822500c4dd09c628028e7c1510941459e1009166a39b13744cd44cd8bb613328e5c20102d5471e2dc85d0a37b05040a18a5ea37705048dd4125825204940f851bb8cbe08042559166a367114c83c51a383fe0d9c32d831d072d467e1c4818503e145de0c28352a2e3061c8b6c3ff09b14596063841c92fb2cc421d897ca2b73ffc8d15137a2c62ba40155113846e0a3a59ad11316692ce60628106966b10dc89b917b12db25b45a7898508762ce24b6c96d087e10f459a496d930210e44b65113886e44dc8899118a29715ec0718432a22710dc8895119a2322a9a3d3c53707821e9c2d848fd828e23f280cc1b9203144e651d87f6a25702748835119954610fc4a1510b8116042a883c55104d143c61b8919ea19b081c88550a7830a434219dc203213a1994372870f073507460b985df09be0cec0e881ac939317941fc84d3082611ac2b4852e8d67272407d40ed88ca1272075c173070207dc07681a701d603cc35686a902c503b635986af0d521a040768162a0a7015c119504f88da11fa457c57b115d3f3e14381e906193f262ac826a996f04cc0fa81aa8c0b176c3024b4b852a1622583c6ab0dfd2c0e0e881aa82f70b146a840ef81de05ec5404b0188462bf63a3877c95d3060409c81be956b0a7c83049cd828e273251dc11f055528de0a8849e9457141c50cd0970c0505ee8b8817a939b13cc1c085bf053e0bc44ccc7010f5518a6239848282f705ec4a144cd8cb244e20bdcaa7099a18a40bd8aa2915737cc146417b89ba05ea36ec8ab08ca18fc26b42fb87720edc26a417b870e05ec1b681851386431c43d81c122c618d405f822502720d4c43a8a9d227e41b417d808682f7195c0ca8a9d14ea061c2ee899902f50bee6f982fa8d37061c09c846d037e103426a42fb89f207c40a482fb0e361904146417b94ea0e0421f820509de0c944d78a67238a0a7c0a08f0b088a3c1454680cf0ae205ec6c980fb081a1a6c26a878508ca16fc54b417b870200ec1de87270d321b7405c870902f607524ccc18722c621c443a8387052a295419291c5133204e423684d509ae04b4862864103d20a2a4ccc4f91be607c44cc86410af21c6c015826b00d20a1a4ccc28b051a431411c84d508ca054a480c29f1e0518a62668629154522be071828c8c5341cc1d0836d0cae10fc26e887510e22a740c3890122c645943a08a550f32188614a91ba899b2a8c10290950ef61aa437e88af061e26bc26684a30c520c9453381410c42059c53a812f12b7))) (q (q (ReplayFast.packedGroup 6 0xdbc1585353896a2a529a8ca0506da29ca9a7c4ab23154d36327864d037a407a9a5c0f3248503be997857b01dd4d2606b931f02164b4c19e81d913e14d1e6ce90690ed5462e333918b0ed54d161079072a6870164921534195024cfe14b8942a67b04cc8f2532f899e250a077c38f06ae250c4d78a67151a03bc0a084f506e60dbc503932f14e94cee52b8295128903be0778aaaa67311240855337837a04f401080c8a66b4cd414a8293126d4cd6526829712614cce062837ca6630a5c4a2532f826603aa996c0d9020549be937850aa6570544994c23706154c9e2dd85d4a64b41343cf532388762a2a990cd170a154c7e06b82868b0b1df43ce8584a63b0d9c554531b8522294a98cc2810af929de98c836706b229da98cca6b06c22a0a98bc0d7262b0824085531393ea0a4c4fd531183ae078c081530f8412040a371c3b10dc548ee254923aa33708048cd51a9844a46a2835c29520d540162959004a5ff170c97f528f8a624a3a266c4dd09992c0621d8b00a2b701a48ad414586c2051296bc20525ad46ae25291aaa61b00e4800530b80760f02911c38524450cee14b833a8f83197c3e052e9829a4ba240dc5c710351bae02086eaa3e7170c8f951df86c6477a8c2c1fb23094c263348510877f0eb41df410d843a04323b5c6670ed546d622391b4a60f075c0f18108a60b0ddc1be818506a94c0e047854704b14c0629b83c0a5ff14b4295814f00560f5c24f52fd87fa03742174a378b8e28da97dc5bb05e14be604e809905152bf62848afd08494bde23292f5830e135a979c20d0a1d4bc60f081d9037d4bbe2a98408a5db152c29752eb80ce07c2974c23b06154b9e10480d503e14b9697282c305b63e02972ce2b058a37fa7edcfdb058a3dba971c5a105614b8627e80d903e1473e0ff81669037473c0a88475093d206640c881b0a5d4b7e0fc820303fe2422962c4a525894b7647384a711ed4b6e14f82dea5b315dc29752d7852a033421f86b321291f1e33387c6a5ab033c21e857108494b4e04e826aa5a318e43208616a59f082c1d252cd8ae2493a965c1fb03554b260fd81aca58f0a5c49f49ef86320c5c4f752c58cbe471a961c7830e3241928d5c65f040246ac8eb52c185b60b1c5fc52bf89124812172c1bd05c94af62cd8472a57716742da475b8eb61eb295cc4bb09d54ade8558615256b14942b551058cbe4412959cc1f03463002958d2b117f20b5463b52b185860afc60052af8042005406452ad80020f02955c4bb13c14aa693186430c76079c27c84fd0c3a0d4c2a782b100421022953c54308114a0e27d84fd25054a961b8861aa5471b4434252a1813a09a294fc4f909fa027c204529d8a02110a94dc72920b14a6625d8c9aa52f0c7494ac167252743dc1cb529182c247a2947c5f90b61421684283be8f270eb43c987c8a51b015c3e7528b8e4e1a649155289823e04f2943c42107994a162a8826aa5072fb486d8c0a96cf081c333839b20d2367239ac4590905067639a83c0816b06740788b670169339e27d84f9249530fe61f90db19cd05c601d80b90d3205c2940c5510ad549fe2298104a4fb12ec230527b823e0ac2904c59d241146fe90891bf212549e63d88786a4ef19ec92e43cd80ba15041e6527589f213f421084bb146149ce19085b0a4e3197c283926f9a2e1752914c4f709f613e42549228a4db1cd4849526b8a660eea819d03307e949a62928472a4cf17cc2da52658a661f4a3c9c7930e4a0efa931c4f909fa4986054855b0811497e08f859d0561497639183bca4a7006c0645179852e494a300d1790c01496e11581bea4b30cf41bb525789f613e48455255867a0dd24f8c30d064d27ae1d38326932b26544f889e909c627aa4f8c4df09c227c28c8c0d1232142a685481368ec712bc3b1871ea4a719942b88203087a4946850839aa49f198c21f90a321291e2e2ef878b15690e563328394a143428438a46c78d8e01fa926c2710461492e0908472a493047c85a508b8772422a923c54f0829491633490e8a44b17c40c88352a39b151460dc5331835265e68b85d0932b26548e68996a25b075c8964977a44a25da920c05d04611c163828338a45b0cf4862521f8bca134a904c33d0561480e17a82ae9a2b171c8e746eb807200cc68a46d58dd61b52876d0ed07810ad68fb82b4979f0ad48fb8bcea40319841cb8c2597ee17425e7c2b5184a31e41618bcea2b30e241c3920088c3046423050518a76010480044618b2a11823c4d2230f1132ae0ad807a991b14ec639c04107812ffe3308bfb8ba20e6c5fbc7190f6d0ad661282b524122fea3c8c7970f212fae38c839a977319841cd4b9180ae321a2b3c5470acd0ad65fb8c7317222ee41c48387056a2fac5ff4c878782422403d4c7385722fda612d20307120e2c51d82ad0b3a120a610c6d10461306e1e0903f0ac9304602b9242981b0e241c59214980f015c0ac80768f93151c3e44bc980420aca5e2d0510ac92ef6019900096d7114c0854b678d261a1c03c4b5d8eae0fca136cbbd0486091c1368b5d17f6491c5dc4b5d84da2ef4123922d16ba2f241618c7296bb0b3c5e2426d977a091c124826d16ba2d9c1688b6a96cf2d7413682d116ba00cc1368539177a091c64a91590f3d2d761368bbd07160e3411f801b00a209241218b6717fe300c5ae85372492) (ReplayFast.packedGroup 6 0x3bc2bd914d04e618e49bb82010a161dec3d89189074641cc0eb820b277e0d5c100850b0ef241f4320856d14ba297c49989f723562c0422c83ed09b6298425d84c7026606aa8c4c273061e4e2c33182010a161dec3d8942514bd09ce1928273066308dc3ba40ef8662191ca1786392312119c25a849d03b241cc1d3830f23a203ba198c57b0662453621b9437151210f48a6893ea86f10dc21c843f229a24e2198c647285e15eca1b943913562a2453193f906621d168e8893e866316ec0a0838309ea1974320856d019e07f496a87450e961d1c37e87b10d7618cc97d816f06620a74538835106de4fc42e75439a86e4624323942f0af64744277865d0ada191c23384b5093a04fc0f09439134a267c48583830b76081406792d515fa1d2c3a386bb0c6641b426189a8a87312ac32e82010a161dec3bb87b10e824efc49992d514b950de1e19189286b191ca0c51898c8e50bc24385790af609bc43494310cc621d4a198439231208049f694030eee1d0496a91d1283550ce40088050a5d21d643888750a5d50c642c885b0a5d21a643288690a5d4626a1890bd109a46244005431900a4624427542f864a4caaa16c319264d188e2df81470c82191c3ae86fd0c4550ae1528350a8530b6475a5423a832119c1ee83e328461272a13d4030ef61ec425594258b721752a11c1d9021550861dc83b510d21264253885ca83f088c110931e950b08043318439151a1f345425417896a505aa0ec14f093d188e24888fd08b20a742d445d78ef61ec499345d38bae188c2e9541b8fbe1f742975419896a119c24c541788ce40daa0ac94305222952282c0e503e1072e2d7865f0a09072632f85bb0ba21ed43d6877f0e921be428581cb0392109492082f2a8271be497d45058a0a189e3bd87790f621e942e88627218550460508268a81f2c1c178540d8266281c9c589f6a817176c0ba86030d7206aa8abc14322ad4d3e191934ea8130c7c19089a2a80f267414889a2a47348e42e854058b7647f20d7c133035d500e25594018cbe142a9fec6f927f94ffe00e80e4a7fb1c0c1768271066d4b2e0a8830c82cb04cc1b5918509c61dec3bc86a920fa05940e792ca835f0dac0d746078cbe16bc271918506d6181a9fdd35b22b94fe6551831b14c54e5e9cb8aa715424e2c532499993324bea8cdc2010a161de483e813321ce466c0e780f3034d1e2e1c1878a9ae335c428453f5887e4fd29fbd32312814fd621c8938a5cb4b947568dcd058e39aa9c3caa714ca28140a0938703ea4fce0998166a7e316bc55253ef927e0a5452853ed8e6249029f5c1410cba472c9f4c6ab0f6a4c9a9f3c1d709ad4f9625a849e95f30c8c18b8af8a7c72aa450293e189c60da49a353df825e120a9eec14122cd4f6e0a092faa203199c880876aa7b3197c8c446a7828204cc35353d78b72124a8c4c20123114f56331850aa7a705040b346a783ea1a9c0b353d1846e0c9a9e7c35914b14f361b289f6a7970d948c55189953e12ac8c453c9a66a250498dd31b14fd4cf69e4829313ea4cf452753c993f64cf453d53c79346267414989aca78b19dc0f8534d80924d329e1c0c302914f06327864d0c8e0c341a381f0a77f16ec18d85d4a757142c3bd87770dfa1d0421293ab15191b1e01986c6a77b28dc9ddc3d30af94a4e0ff813306ca4a4c0b453b994fa4ede1498a5087a315041e853b585460dea9d9c4ab0cbe4ec60b5902d0ba14ebe047851d04b14eb60a8830aa7572a7c52e4c2198421b129d4ca79052e24e23cac29f12691e361388930800f151c2b2878d0f2a3be43678007200149062a09240a74f076424f53a5853a0e5c1ab8350a747296c14b8932a6ef4ddc9ba538f824e4e3a3d4c1f906d21ea29d0c45308394e7e9c884d8a73b18e487c423d8c9e19340a4919f03e245740c0823d005505b62d791851a2e173a0b4c16d039205a29cdc1cf035541fe25984b0835f138c8c2907f035d4e663d685ce828b19640a24b47969e27cc2538b4681030624040490da7320c8418a890ca73325541898918a72f4e5c1908315138d4e5e57c831313e5455e0ff9156a72b06441aa535b81b64d6a8fdc66103fe47ea588cb1108762c6a9c9c39717ee17524cbc5af132e142a9afc5af238d19de0f1935f050d044e2d78655019e13d40fe85d10f6a1eb4355874903aa47f43c2816702d6108c08980950bb604cc09a807302ff05fc33b53918322061c1bd538f867e0ac29c5c201095616ec0a0865f27154e36232847ca717142c3bd93898d521bf43d892fb02ce0b1c2e850e9828218e42b6938702d6472c0fa8aa1140a0dcc1b690e9155229cc25986550bba273454a53878b761a9435586f90f6a0bc414f8a7306de2aa49c2c6550b5e17429c1c4ab15414e062dd814120dd36366c680f31a614dfe32f82010956142a929c01124a54df6997832126d94dee4d59379894a269a9bbc4ab09522a4a9bac9af1546129c54b53738d1a1b8299bc049266d4dc614f8a70a6df1b4c11847318dae1cc482c46d584621b5414c518b840e462a9b6c90b26d70a544ce536994920a54499536793460a4c4ce5365a6c62a028fdca9f23f60e5a9b1c29314a94d8607c92429a5f00c4697535f868602948ae535d868609aa9a7c1ff269d2e4601a8b90a6b7027414353598266439e873850aa6af268c14b890aa6ab)) (q (ReplayFast.packedGroup 6 0xdac8a651898c72130c0e4516783ea141c3bd87790d5241f49cd8166a29b138c846c5af0c4f189c2834d9d896a4ef2618ca4f052629ea581ca830526295a49cd1df06c605cc5814623a2ea07222fac29313e9130e19293448393014c9b6856d265e197449c93ef039213bc10084ab1b3a30c42dc81430bea4da41c1831b0dd2188c3c3843f0ef61f2c99389310a0e1ed413a81d502de130c836893c8beb014c31c933526da36746188143265e16e449c93ef0956080432e832520e6082c2fa937d026640ba6cec053265e24e40e485250afa191c542c3d3283124e6029863926da24e461884a9150a448c2fa4c31949e0a5449d4a85a66a0ea409981f5064a4da42dd8141061e084c32e81670d561ed42e885af26124cea49cd33504261096259905e8393014c997865d0c724cd49b693ef095610943749369064a072483983a304160d5c2fa937d0402466c099893b0286439a374c31b2715109621c843f084a24e20e4c053266a4fbc3238325275a08840e4854b266a0c949b6932f095612d451b937d1f6a160c1ee8faa8beb27d414a891c884b15dca0d41c9a83614bc14a884a80a709bc029842501ce0a6c37486d10c72072487c8aa0839326b4553865f10d621b485e8641095608040e48a95150a299418d86230ef6500c21b808b0bea41e453f4a8582860804255865f01ae09cc5428a7f281210dc11e8a0501164c520e4caa701ae21ac43690bd0af62a2c137941714ca0c6c0a08467040212ac32f856d0c8e022c25a849d03b2042c21b90e7039204bc2d58480884b014c4d684250e8a2a82212c57b27ee25040fe886b10da42f4553865f0956500c3bd8425152a2a14532831b0c452a160a194030ef61ec435484ab04e629fca04934f02ce0b6496244258af62a2c9fb8941019e15b40fe8aa728061ddc3a08425078621ac43694352179297618e823c92b70dac4fd476ba05a473a22bc4570116423211ec1ff0479014e3a280528c471ec431185ab238d1d1631c91508dab0504100831326b1124e1dc83b510ba3454427423d82660d9494a4053847a26ac029823d14fa1994963849315464ddc53e808b01ae15e443486410c8e114c085810703b21b5453185f58116035c08581d7020e02f42fa46d5846e0c3498f82a525a517d62dd8141064607fc3e5942d045a1eb43db915d0df21c649d282f0892708f40298a7d258e022c06b857910d2191c25a8493021607642ebc4670939124e11e805314fa114c963423d8926014c11e85f50bae4de44d745f58af6425a2ebc9a3040e4f543bd87b10cc626bc4d385b9281217544d7423d8926014c2bc823d26ae035ca1984a30c8e508a11ec4930af6425c029849326ae191c33189a3135e081c9ea877b0eee1ec411e830f06324cac4cf423d86fe26bc27786410c7215b48c58357047a267c2dd87850ba216ac2fa861b136108f63238237275a08f41b2898a89970ee41da84988927080433180530af6124c37684cb237a4ddc2eb843708722a1453c93a9151a297403880d7264e042c3da87b704121dfc355871913fa36740b381a30ed5175e2659377092646f402986ed0402198c87385d715024d0436a918a8baf132c9bb820127aa1dec3d884930cc6014c37693270402509c52f44cb8926014c2bc857b0c8e132c06b941f0bae128ca1094230a5d175e2bd80530926132c06b86ed0af2191c2eb8439286212d4a1146eda47a30c22ebc2010af6014c24984cb0cc6175c5408a672316050487386d5825e0d5c1ac940d14ea08244ad45d784024f543bd87b10af6014c24984cb0116198c2eb934f285a0d5ca0f80d70c82193442793cd279e08248cf917704ba040c060814e89974d049d1831b0995175e331932714b5132e100866326824ea49d184ab0872175c9ea4493846e014c32384930d824eb43ba828326ee132c04582530456040a265d3412812132a249c23700a615e42bd86410c8e0c3c24993770996035c045931f0daa10dc21c810b020e50c40eb92d3269250aa36ac30f0402198c9ea877b0f621b5411ec237263e022ca0f80d70af21904104810b0206027496980c12782061411e83e505ee0d449a683b908fd1b5610086d50286439c09989fb140e462c16c91c68dab29ec9e589fe89970804331857b26824ea421c84cb052e509c49d44cb84024f543bd87b10cc629ec263c1432356471c87384590b564f7a249c2370af2191c0a8830d01de124681b83e11a290f16115810681df08941dc85a70a5d014e077857b229a09cc02989ab1512298c551937727f246f43a289ab0ada07f432e85bb0706218c4338113154a426c501829982664fa40b3405381de15ec8a682730c720e3c137856d09de198c0298a97135e2a349ba8a67028608041c185bf0a161dec3bb875d0dfa1e14248849308b20f1c1e2829912861b549a2830f23b50a6627786410ada033c580868107da132c0b784db1539014e33180ef0af645341398639071e15e4137856d098e039c9a28299061e1ba437686d10d1a014c4d2899f2866269c25281c90b5616bc31189b10ef6426c9ea81fb1315014e9bb8201237a459c873803100f2014c02c80572755131e33180ef0af6453413984c709de19042b689a5133e242c4d38383028e16ec10280cf094a142c580877b0eee0fb43ae87850d021244265816f08b2136c4d444c78cc6) (ReplayFast.packedGroup 6 0x1ef454d4a9782da2a8452c940902d22a5c52c816d041221ac4368a7f15520d9c9a7843714552a5e2558a5902da4f8c53f4a8f831a09a252cc16d135a05b452c8aa694df196409984e322cd29660b68a59154129b60f4810a94b318e40b4820f074e4d140b68a59061e2994536843710da21ac255820f14564e1a536c30f2715296631c84c302d128ae062810702124c1c57481bf008a47824ccc6410c8e0a94227c44f06191ef63208a6e8f170804a01877b0f6212ac99346d58646468c2d78c24898f501c4854335a82a2a020b4c16d128205a4029816d263505a60b68169154d0bb61af80ea82d305a40b68aa082d305a40b689ad02da18e483981f303ae082c1d18357064212ac32f8941140a466c8a680f727ee2aa48829129153505a60b4863921ba0d5c4e1909b061e197c27786410ada0bb44d889a1064a17744cf89cd0b76269c3c592f713510bb631c90dd06ae270c84d830f0cbe1904255832505da05b44a08a6501f243a2177c18720d905a60b481a884eb075c1d341a982da26b20b4c16d140a12ac100830f0cbe05b4099914d04ea0c940b4938705dd05a610085070ef61de4354907d02d2059c0e78141035203cc49942ef8c720e9c0eb816d09be4e5c54d912927ed09d60b68aa883931954263416d80a609d49b381c90c7243e40e482750c724d1410783a706ae0c3c320856d02da426c4e184c31356267c4d789b1134213bc33185bb0bba1e2c4e689a925ee269a0b6c053039209d431c9345041e0e9c1ab830f0ada191c26189ab133e26744c589af09de198c2dd81fb02da26c41b789a102e61e2c4d482ef066a142c25184a5134e181623280ed03c2409219ac805100210dc21c89c913490bbe14f877b0eee1bf438182ee82db07ec331914d094612944d3845301160fac1e989a5087205b2177c2ef04e20cd2263c1fb2299113e0f0835484eb072402982750a4a15f406c84c70422113c88544c780a6131c13a85250afa07249dc86050c4708243de460580a6131c9b2940900a6131c9b2862323561812263c05304ea14942be81c9041e1ef4263863903924d1402984c314ce083c1d38357061e09d4292857d01b2191c50386d5089e1bc6128810a8dab2a8c37886d502de05d48368a9c898f072402982750a4a15f410784c70f7b036406284490211131e0e484c722be18e40e4820f074e131c1b78357268a0c3c02982750a4a15f4320864723121bc432e87bd028226645018a7103ea04cc14f8167160e4bea4ccc0d927d601c499c47bd94c627dc099916709be298437bc46b07f2134a263c1c90c7243e402982750a4a15f432384c70de32a149bb44c7839218e49a2820f0986131c2dd8141061e19745478a0327e207d40999238898f0c3c1078a8f14c509d6029827526ca131c376860500a6188c9dc939d0391188e02982992626188c9c54299895608040a0865d05311816524829314b509d631c81c921f218e40e4820f074e0d5c9a2830f098e014c320856d04ea426c4e185b5055a1bc452a8aa314ce2aac53a8663040205042ee829f139a4ff454b87770f7a4bdc54e84dd0c0a160c8ee46f18c7207244e1909b268a0c3c029856d0cba266432e86390392083c1d389c321360d5c9a2830f0c8245d4176c4ab0402142c9c5877b14d20bb43d885af25ee4b1452f42ed94d2296453085af0bba137451542758c72072410783a706ae4d1418784c700a629b452a8aa3140e299c1c284ef040205040998d9d06de29d40b9829f0daa128c9bb808b191e16ac96d86f70de2075437c827505d91b5633186d50d4e10dc056913a9b3b281c0998aa30cc60d5c55584e322ce128c9bb808b0402114c1f5810707a602b45468439035d29b631c81c9041e0e9c1ab9345061e131c0298a6d14a2280c53181f5028204cc6ce836f14e205cc14f92fb0dfe1adc3559223034e058c54480ad00e24cb26cec4c70c7207249a28a6d140604cc53185bb028207d432e830f0b6a4fc491d8a932472128c0458c8f88a611f4242810708d230c6024813c9607152c2b54a6d8c7207241079345061e30c454786390392083c1d3836f0956080432e8357268a0c3c02986410266459c26f8b030b5648ec53681731b3a298452f8a6f88ca134c1fc907494db1974255813322ce137c52c8a6f14da3674232816f09ad2c0e31c81c9268a0c3c10783a706ae1974255813322ce137c1b786410c2e2c0c0b98d9d191e479452f4d9d895619749f586d50d4e01c48184c8f94c212d49c64b0390a2214c9764a8f986212ac32e8b0314d24fac36a8071086e10e408580d9151d30c625589f727d64e2c03884370872042c06c89fc960712ac100865d229926665288a7114c62a949f88385053e17740a085bb191e2662263c639262a448c029918927720804029918926ca12ac32e93150c46142c3bd87b128122c0c6ce84c71861367610084ab0cba142c3bb874100a615b46ce90d325a20d5c40d934f07860f4c526915514f12c0e029936516064c9e2d785d2a62b072431c90f900a646249b291ab27714b1e1108225060d3676029854b1b39477e2aa92a0a357014c98981f50cba0724a048133235616ac91d8c311b3a152c8ef52959a2e174a8efc4531b3a154c20950d380a6434c6ce51ab80a6197498981f5095650248a68b0325a2152c6ce933ca33f190431c861aa29b)))) (q (q (q (ReplayFast.packedGroup 6 0x509c16d82c51bf936466c882c51b4d0d161a28fc8a84f372c1638e68a84b168415645a38b46167c32854238b32165c3285343840619849a1839a8def17a437b54218bce0d52a0ec5ef0ab60d4a877c139027637ca652c0d121dd328e6528ca303e1222e33382070736222c389541b8ae210f42c4510f8406443aa0cc5b909521752a0ac3d320ae07a4219510fa21e03f2a06c29727394f5e0a184a927ad43de87b939ca807198ca01540787a6452a316c65d087e500c3bd877d0f621e742e6862d0b15500e102843f0a153d7e191906480ff3d7c7db82c51cfd01f603f800100f94a4e18e9292a7fb153c20453f984420a3a9fbc3b708354af624292bd08fd4fc61018398a417482c90853eb8ad6106a9f4d10f01f54f7e10693dea7c7149404353df88a2143a8a3c43d228d4f6e2a6856a86731c4c38786fd0e060ce417853cf834206946f453cb80620f02603c031180d456e091915aa633155498c4af78abe2bda492c1fd1249175e2e185d69637197458d53c586364f6a9d6c5c3283145562ba9154a60300d4980530d8a6a4c329bdc5e522694dde2e393aca3e7052c8f951718bda45c2853c371214d02d601780b4a3cb12948f246dd85f61b724e4c44513914dd69ba937726f54f0e32f8506a07f40fc1dd53c18422144a945c03b25160f0240cc81925ba209240cc819103e12a446f48198956129440c513da27a40da9dec3d3146d4ee68628414a76705ac87b8392a757078426b53a989ca1dbe3b787208327029c2688192a5374a6c38e4b15962a2c7287ac66321ea16229cdd39b2739161633185850a1143f610390fca7371e8c9cd53a7940a10e44fe5045a08a14e429d8f3ea6d3373c0ac8e7e9db314dc9214ec180b2015c7604d23807a348a57bc5331d3d27be02c80571db11ef618d87bc938b19849b4839a918f27bc57b83231389204e40988c6a74b14dc60853a38a7630429cec66507352c5658a84a913a54c9e79c91f71cb9204e993832310254e6e3328588a1e7198c87945878cca161a9cbc6650b0e1e8c88a4bfb8cc216ec4f78bfaa72702f49e14a8f9a4a2a3c868538983b207a4082538786b626829bec4d908e54de61da83ea890304ac240536d824216a257bc9ef15ed231e4638826a6431bd496d4db19ace03cc6d849978cbe265a3d5c65f094a4c84962470b9cfe0b0c7af4701870216ec18a829f0f561c043858ae5a5f60ce60e78338957f2b9414b8abea6d32fdc2e9536797ee4e126d6cdad01e63582089c321095216e40a181128467017411950c7841a431a11ec4a90479470e25991c2a6cb0c842558a6e8e0b04cc0a0831b053e05cc17693db0c561c1437d535987a612829a6c4b520ad4d2632086390c3928b61af836114591ae61b586b8960b0dac582534397ee471a9a0c4b70a1924960ff81f512492b9655f829115c93d667018f59058639ca58bc2070a15259e58b8966a4df197c2dc84a524dd25969a089650642243a9a0c31d063e2462590d3a720412afe5908295157d48862dd8319163d0f4602e83d092ab09c49f6495192aa4884191831b12a125564b28919062e255299ec7f505261f9a58bc94f0526261a4bac1f92679257e4ba895f128d25d64ba829505222c5a4bacab9052e2b424afc95f052625d299ec365163d2a163238a8525b12b4e2538ad2a67712ac2548acea673048423e532fa06a497c23f46d384b21b4c920532d827a1212995c3d500dd4c9e40983191015231e4638317113102060c68080a63708049d94fcb8cc20e5a7c0cf81057a3ab25a3ce8d1ece0b147e54b45968e2d1498d89ec968b12ac2548b44a63712944f24afb8b3a0aba514c0d9085d288e5118afb06be28a258dc65f0cc22c6a58fc6612725035606a806e93ab14cc60849c7938e0c644ea4af995f22c7a98ac53326852bd658d91fb15e93fbe7f782c51ee54c4e15f8f62a60f3e5470182c71eb140169749004a593132ca0e4a2786b20d941b38a2694db0764536423d828608f28a1c59d228546c62999242834f07e41b2816d2362069a612c6410c8e14ac6124a2386ca0d64511437986aa0de204dc09b013207c2327c64f0c9a0a0414193c4a3730a7c47e4ff9814a07c20a3c4a5028e3fe28d5c1d72371466e23f84850b3616d28c4c47d229b048409e514381de1202579c14115e544f60a880ef061944a60f183548497092c1e251238b56174a874c13303ea19542d787bca1a704fc18650cb81b2022c99c46b98bb613840ba86b88c4f16bc32f8626a06306448364ff989be05d47fc502fa3c644fc8a14fcf8ebe1c5a6cec5b9028640ba576c31b06462bb2647c04b204530962d4846f00552c1e0fd85090ef61de437e907d05e6073c9644a97828216ec9c4488b8f625092409c8130636222a52cc45307d510961118221044a3f3a0d4c29f134105b60fc8365072d05a6110821f04a5014e0d4805302da2a9a029c1690c72448c02942138a4a15f2029c169042605b40298639263643e44a0421382d2084c984816907520c3c109816d0c72281455481f50caa16bc099923b084a2a5235cc1ab0d72430a3dec1410b7648e20b4c16d135a05b4553816d154205a452c8a970f7a2c1c0b680c5219629cc1ac913d269d2c1e0b68a7e8f7b2964a0484ab0cbe05b402987bd14fd2ba61b2835913f11ef65028365047a4d1c0a184df152a) (ReplayFast.packedGroup 6 0x1daca0c462b81e602da159c96b18c20acc64a862b07160a4c5328317135918ae136838907160e341c38a4d14b62374171826704ca31e42928bc885670e24630862b188225ac4ec8291071a099c292838b04ca00841598c7903da07741288103126a0a7c49949d9870e18ac1c58a5b071229ac1c682670a4a099401082b313b525ae1c6862b071629241c482670a4a099401082b318f20a7c525462b8c56318462588dd12d632bc1c5838d14920e2452589d913b70a7c63c49d98c8a0e2431e8387181a484a4b5c38d0712292c1c38a4d0c8a18f41ab835d0656295c63c8c0d0c3118ae6308389071a0e1c3158c2d11ba29341ac8a4a91d30084009813c8c573184136896b16de015c6578c2d11ba312c8ac8cd513b2300c01988e90c562f3a4ecc38903ba07941c3918d24b60dd24b5cc61185a23741c5838d070e29345248251192a0c5c4ce48e987120e2c51d922e91bb09b41388c4a91b707fc101891491934f3c6c181a31b2d1c1e01d83bc8def087404786708cdb333c37b8c1f049e2e0c01a83bd0e4e1a3c37b8c1f049e2e0c8c68be10cda1bdc60f824d00f6056465346f7a3ee333a33cd1c10f3d19b627d84fd00ae016461f462b811e18ac28c851726de0962315d0010c561b1428e8ef904b118ae61090008c4b0c5414f85bb0bba19542d793990df21c0c5724601a6421c1a276d40320d25032202cd0f1a320b1468641d3841e442a0e6d4350cf213d420284f1086e19b428a8b0d03a616ac31581cd0c4a143c979850d0422276c518866912d62cc45978b33052e0c8c1b4839b09da180233cc4370cda074c33c85990b364f9c2874679886e19b420284f509e619e437b846511911bde21b866d0cf20ee428781d70bd245b429746798a1e075c26b86350a19063e0c78c6a8087010ca18466d880a13d42778a8888571dbc27344058856101421b86788c5f083c1d0442b880a13c427984ef086e10ac59e84b5088110ae25c866d09e613c446d88dd080a10ac31c8437289647b2276c1d30b5618bc0e686250b0613b2336c405086e12dc22045d98422143a215c4050dee19b4334842b0bb213cc2788b4116262d0c0e985ab0c5e18944f089d90b9e1edc38c91a28bb310140e9859b0c7218dc21b85d88def10ac0e9859b080a18e431b84f109e613bc21b8b3d0bb30f4c2ec442b83a6166c20286390c6a10dc1fc842d08561b622ecd4470865101620283d3080a4eb451785d909e213bc37b88e911d6512a37bca2f09de13c42ec88e911d610140e984370dee5124216859b25b11bde1e984048bb3101421b85bd87f20f4c2de457f87f21762202ca2f09de13cc46f88e109e22cf421b86f707f24b642bf85e90a5e101426c4a2f886e4d0421b850d236a50da4ecc4f109e62c4c19189e092d30fe4209469d8b32166c97a4631832217c41a844ed87362fdc2e74407876e512a0e9c437286a101c28681d3080e1a74a1a84370c6e03b40ec850e888318e431b941483a7101c34e84f509e6074c8da8b2883a710dca1a84070a2a110431884f503a6073431284f309da2c2c7e592f30a1e2cac4ec8a2f04220c8c593836912d20e5c14b8717272e1adc2fc81ab150b04bc24244ed880e46d434e4407880e50d423e4407950a1a74a1a84ed09e613bc21b83b920ae0fac23288df08da11ac96c842d0866101c26881db03da017c242505787722a1434e84f309de10dc1e988df0bd211ac96c852f080a1762635c18b00552cfe27784f509e64e345924a8589ea13bc2798b250d3a50d49c64a3987fe15a4209497187fe134a26dc3f90db110ae0f1842b09b51a76a1a847d286a13c42798437150a1a744b88fcb168525c621b9435150a145427984f10d3a2c4c2208631039a2cfc8b78a3906d231ac2fc850f272e084414b897098d713cc34e84f1150a10dca1a8b3f0a2a2c4c287821112e20a5c635469d886e50d4542905707a613d4278869d16663f2e334850c8d3b13d421b8441286a2a1482b83d309e2210c4ed821112d645bc5188515161a18c40e981cd06d212145988b2f025e0c8c14b8fcb272e1c5c2fc869ca0af210c0ec849f0c6e4542542c4ef09e223a427a8b2d09e62cf41dc9435086e50ec542843303d2415c32385c3085a512e1fd852ea89310b42178647288f07a425045bd885a10bc32085bca29f06448a75435896a12e4a1a84f509e213cc277843711c22cf459288df288e190496c846b07c2136c0f1842ea88f13cc27784b909ea2c94a1a843707c210b22f4c5e90bda14baa1ad44707f213cc25a84f52869511e25a9436a88b036421954438d9e4c32a20c5c30a5d50fe02580c8800713d42788002a0470654811419d80760674637543d89ea13c404b854907ed50ee27a84f109e613bc59e83d316591db6a16876d285d50e61e983eaa86f13c427984ef09722cf2a1ac4ef09722c92001c72d0e521ce438e83f100060f02637c4f509e231baa17c4f109de50baa18c09f005550be2fc84e4a85b13d4278854507dd335e3b284ae98df02441f84c4389e213cc08a845c8edb40443b644418882335a613c12100552e2e02c83ca888311048fb8c268e9f1d3c3644441849e2e2c01a8c6f088201e402b82431885110627a84ef0d121d3c2204c6f81f231baa15c66b074544061039100a84f083c86551eda3da143a7fdc63908653f267fd823e9b4f)) (q (ReplayFast.packedGroup 6 0x176c32d860284b702442a4825b0db632323f0c1e70ca11f7e020853b21da49f233fc6d10465118e0c2834c86e70dcc00c8aee878f13cc278846287570b5c16a8e2c86e70f1c1ab83ab0a5600a429383b7077243442b7924506e20dcc9bd82b110d2218442b867f056e462c21b84130c2a11f23cdcf9f056e3dca1e3c3ab078e47dc7de46e1a072134a1e3c3c707560af416a91f700323dcc9448e1e8cff0edc1dc8f851f0612ec7bd43c787560edc33f83c723ee3f7233fc3b923ee3fa21e3c3ab05f60f1c25d8860878f47dc7f543ab804a149c1db83b91d4e3abc1d58e4904d6453c3cd886087570ed475283b91d5e0edc7538e9b0a5600a41d5821d012e152433f86e1215e0ca41588e6d06563a443ef8119077a1c7480887530ce20fcc1e392048fbf3a6c0148019007600fc6c789571b9d19fe1db8ea70a92025c1dc8eaf0cfe0fd43cdc4bb1d6118b60198535178a40022e6c86d26f21144414844508a610dc3ef85cd0c5a007c3f0887d106a21fa316c3b50fbe3d046a680591e724de42288829088a114c21b879b0c5a1fb43f991b10ae2081c879479b91aa23e42b890fc8c5b0ed43ef8f411a9a016479c9379088a11443cd8203006a13b431683230a6e321a3cdc8cf22f20c8c41045cd876a1f7c7a08d4d00b23ce49bc84511052114c21b85730b161e6c3d8884b0ff6490c3f785370b99212e2958527146221a23efd37908a2114c45b87df0fe60a5443f47df8fbe28c442547ef8b6e16e426587ee916f007c14b87de906b500c2b890a28c9f12ec90b42338a8208ca13ac3b5076e09d22c2c205087e43d213ac4491451007e47882750b0a215c10782730c9e443445b80d7071a20d41d08343003d20d606b864f16160a3200fc029041e007c83986370c7622ec0f8464f81ae083c31c83a7106a193c3238029003e09cc45dc15309960f940e9483581ae0a1c1078639268a035c41a48b7841e0094293837b04d642b41d3458584ea161484c836f004a035c8ae866b268a083c41ac24516d5161645d88f1106a241445f84df03f6240c9c188b70abe230c2b884390b0924168af8274920709d41db88fd88a6104a478c2750412035c65348d986da4cfa459cbe1179d21ee25588d48d7b05041c186bd196d09d613a87de894304cc8f2427590ae09d484d84a0905320a447c8663120520a632e865f11e912869c182fb04e6082c46c856f077214ac2da8483116600a415783a710f620a431c88f1061e009429383b5077209ac14581e909422184429884f11fa2172459c527076e22ca478c52b096a17222b7c52b077215ba46cc20b074214ac29383b7077216d424188b3837a4faa44dc20b06e6433a414c9051166236447889071052226c2b8865d070205f427a80cf0bbe07f49c0427590ae09d401280190191239647a89030f562392868c02900320ee49cb4dc18c6a0e9a6c8cd911b81216e7878f55058a397a13ac273270609d2176c29f0d5909d629580290a4e4fdc2b582af04ea0064014813d109e216c402883110a613d4189814102660bb49e742758cd60dbc13a90d0a79f0064577880502664e666e191f71bd54686338868500f51e0689891a10f014e5e09e847e9d573f8c8fb8eaa917722ec1db83b9243d4e0e2bd83b5076e038c21a536f83c207640e042fb830e0bea9a0c4530829405e0719016a67f21ec86e532385ae39b2610c4b318411d6e2dc832323ae1d6c2e853219d423e941678e209faf386474a82db1fad4b2e96582d7179d4b2e9658dd105823712965c2bf05b239c2951ca7115ca298a92dc1fb09be35c26d3c0a7081127666d389d88a97152c2a68650a39712ac0a0831b2395141604d8504a45f0dac9b24d0f9a1e0e9a89ec5c7227947068e09036a4270b441648fd2a3db076c8b151d5a17a14bc2a8828aa38303bc26a51b78c6a16a28cac94126462a828b6c1db0c720a2a8b0c3211359051621f8144a2b34e0c4d6514787f61572888ca81267e2a9a885c9a3150212ac53e4aff86d62bfa856c6392219415e0de8c30a0ab0efc01d91c0999f09c46674ff980763fe266ac55119a93fe607b922a9a330ed4a0b852e9a1f076c1464d0d9d9e09c477a4471876a052c24e84710a5d3356942826701420a32667c03b011e02dc34886991df21c9c12c85190781277e21d89de995f035c1464ca7818a444264ac66920a931e6108884298d715449694c61840a5002625c5c72595310678982c31bed27664ec8ea0987f0f4c613c44d288923f61b0829f156a475447e4c218cd2417a60fc161246d300e02b921897ef335c3974be1858a0b5c16d8dfa979f2f3c16182d51ed92f3e70d82bd1c012f2611b828c8d5b050435693c4970719ac1b9861c96df42b42da40078a6a09c42c18006943b289c5168a1c88331c5c3a4843d0ae2033c8b080cf087a1c5c38a869f0f3a03eca0d80ad0abe10625a1c4fb232919f623291e28b8319f42e044d582a2171c11b830c8317062c23684d4968308240e04b3395f227ca598c0590a8201e49519052965f01146134b2b8706050435d4b2983c20d42593c0cf228d051e32f81469627179c8524b0d858e398a585c24523652b961b08624949709940508ff894630a542b98663280610fc8514a2f83fe46da4edc41527fa10724ecc2271b4e3de41618e2092d7088c9fc48dd8c820d423b5c6610286) (ReplayFast.packedGroup 6 0x223a407d37f0ef61ec425592c502860b1c13a46d3844a08841118eef1d96025c2a486d28f5b2124356832b23ea191c21287ad064e1fc6110821f04a601c440891bb11891eb611291f50c82088c110828703c60d540ed863920e60c3c11287f10f5a22b23f8c225271620343d6c29f00a63c2a380d1f50c8e10941118221050e076c31c87ad116a2234839830f102a4e2c469432b8d5a081427788490f5a088411186670e0221ac14b832b219a1fc48fa82870c8e15b40658425101e2232195c70110d60a5c11282231e160cac773470190921ab438082250442088c8fa82870c8244a445448138f5a2342380c667040a1eb411282970e02440c86687f1113e173446584df09ba20dc85388d68fe30a5c20c470186ae1f3442846ad8a2221243d688cd11e615c427a82250442088ca0f91f5050e1fc440286470c72190406581e303b610941aa8891114a0e0c40788bd074e0d5c40f88f703fa1974380829f1dde0ccc356480f870608941108223052e19941018f0b1dce3b0c19682e9865e0b9c174906e901750841ba48078b6e0c32402c51110921eb440285878b0e1fc2402c51110921eb43f9c43f087a23323f7c7dd087e21923d1ce6b1cf60ae46e6458788721faa1cac5870f460e523f4c35d10a11f6e416835b10a11f361128223069a0d3c0f1864112d51eb6071857b12d5144642491f50442088c14381db0c7214423c4c4511f951dd67ea8e93058a3daa106c20d1085180e27086028ed70d340eb8dc1069d1d6e112821f179e3a5a2e6c1910b99189e25586268df70db491246db85460d5236ac351069a1564950468b8ae2149a32dc03f21520f020cfc8c9033d173611282230be20d522b7c1f903ee1f9a295c15902ba3532293c66524a1132e0ff90f7239d131621f906a897b0a546a142f18cce0bc21dcc6590a0d0ede1b692ce876b00d464343978b760c642e8437f8c7e186a1b9c4f50add0bee19181ff2819006600c852b0a4e21d2178d2c3162d09d610090e680330ed41dc80191a2a12d4265849b0c6e191c0ec81e905e217341288249011641cc14687e910263c7a00cc01910b904d625c847c805343949e1401f8cd64d1200cc83505e20dcc00c885703fe1984190801f05e204d421b84bd00520e5c8c58713152e12e444940298cc20c8411e81ff028616e41788359005209d48e792390d4a0b04a09427582860c8416c82bf238e409c97d4135826a006442b8661064208f40ff85b9003e0bc425c83b70ed62c7ca0c87cd025e0d5c1ac82d9057e1eb44e286f9278a00a417d80f906fe09d48d58b41108220f421c883886ff1fa411b877506fe1f6a014c52b00520abc41990a7110d0ede00c885703fe19840a183210b720bc403893b10b56131209ac01910ae198419081ff028616e41788327098a16ac3ad91c724764ec43da87b7026a1d7c38c93d707360e5c16a805905c21984190823d003e17cc1db82fb01f2091c126807916621a2c71e8e370ee24ae2262c0190772120c42b832105e204bc3b544bd8032215c21b82fa86ff07040c2885285f70b843308321047a07fc1bf81430b7213cc243801f05e20edc25c86d50db608dc32d875b238e48ec9d887ab0f6a1eb43db8135107a1fcc3af87850e320bec9eb940d11d62cc426284bd1db5196e178852b0a4e21a40ff86610642196a36dc661064207fc0a186fb0b5607fc17883b909061b6c0978357252d1bee33082f1238e1eac3db880717d51b6e0ff82f10772120c30f812f0abe439c40387f327351b560ff866106420bc447a88e50cb7439c16c934e8033007c84d8143064216e40148019027a196c36a86db03ea12e441e46db8642050c00c8029027a0bc41dc81670d561ed489184828dab0bc41dc865f040248e42d584828cb704cc418401f803e21e2249c36d08c5007e00f88570cb60bc42958527100a21d424986d4803f14ac2da802900320ee400f813d0905007e37d801f04160bec29382f10a560ea483986530db6201443a886104021374190908c8df7149c29586fb06da21d44298ae5064a213a37dc2fb003e14ac2da8527076e0ee443a88610b5e3f347e284bb1fa9009601d91be803f0d9c42b80250a4e007c134835706d60d84418885322ee18d44e1457581ae2f22249c5b90b76124a2b7c5750f110bc601480190772128c23f812f027a128c2b784a310520ed41dc8d150a5600a4157847d214e16ac178830f11360c42178c82109460ed41dc882909360764265863720be191c1db81e9086a205c31f84d3027e16dc68a87ef104e226447788b1040205f414f82f10dfe1bec91186f311064b6c1ac801e8fdf208425183b5077220a424d81d9099618dc82f8647076e07a421a881709ea18fc269813f0b6e3454255865f1016207440783830bbe0a7c97d86fb0dfa1bcc3c392db0aea0d643f7482189460ed41dc882909360764265863720be04fc68a80290032208447c8893063611f423f85ab025e403442588fb027a429c453829f25f61bec37992db06b2426c42b484b8772128c23e852b24cd20a6251884b1052238443684a321a120a625190d1094620a4436d2450add212e42e84a7106b14ac29394329053208425488f8902f233c43d8816900f21fc14988f48ff739448fb8f168fe715c42b988cf270621fa3f7c01f100d1fb634c80b88db714ac29388688c07))) (q (q (ReplayFast.packedGroup 6 0x47ba424c01923c1211600c913690830064831483f803242f241ec019139120e600c91a880bf006402f47d180321f423d9c0190f65178600c85e0906f006480d4149803205220a7c019029d00ae00c802a8a5f006429748358b064732395c4f9250630646078c15182e10843954819961a393a3e4c52d0a5220623c8c7c90f224a3a419c1ff276520c626b89da8fc307943f0460386d2180a414c3572595209e2f2861689db081c276423d8cc208f21adc52d06b51b6e0c486da9047199c58b48218a6e4c2a40fc20711b5207604e8344902f07345ec4815839a330a409c1cd16f920360e68cfc9013073461c4807839a320a402c1cd18a51fe60e68c128feb07345d547f1839a33fa3f4c1cd19d91f6e0e68cf88f9b073468047bb839a33723d6c1cd19f51d6e00c826f065637ca382caed15e91b8e0fd8d708d4f0d7c38246258a5a3092311c4e128150a6619082988a270c5454b416583f60592249c3130d4d08f6191823c874b0c7c4ba435b8b8a401219cc31521d10cbe1b58a6e835f07d40d7432d843a1b8a18cc35914590ba6070932a85cf0c5c8fd42798a5a16d20f9c27903e603140f9827904124694173827903e6008c294862308110b9e9a0827983e6124c84d827885230cac1738291052a2302173d33d065509e613c875b0f9a0cac1c282250442088c3ee886b10aa03342b982950406199488a8ee31d7e3174387832d065e1a041748785027e201c426427983e6124c84d885506b21f3213bc32b11ee1fe451888fe83e720b413b87dd03e6457c249427783e6427c1958855052209e40fb80cd092607cc11282231a4a0e1411082e71896144c13b88a911c605cc27983390d021c3c18c4339844a088462588e30286208a13bc22506560a440fb80cd092619a41118d25070a15cc33291150e1e0d6c372909d04ee1a040b78173114617941d290250c36157c88b8475086e3f2a13bc32b0ae608941108c4b070a04fc18685b70f0a09dc11282230926349419c4513844a08841738c4b06562154148827903ee033424982231a4a0e14278817510d615cc33291150e2e1c3c0ea813f061a16dc3c285df067322840a1880c86334fc433088fe85cf0cac42a829104f207dc06682250446124c69283850442144c27881750c4a22a444a88ff0bbe198418c85bb27e21c5c19c81d505ce3afa312c17509e20cac14881f7019a089411184931a4a0e1488a871703aa189444281411019189619582910ae6445438786e50f764274381866509e203341c2906105d22132289c85504f207cc312885f04f20cac1488573092607cc33485e5074a186c2af9117086e3f2c28981d708ea4092312c32b0522124c334889511fe23b433083190b7617949f8861b0e2616ac3d885ce874b19a4838435b86560a4462e427984f20e941ad8854874b089411184931a4a09e43ed889c84f3427c0f94277865e1d6a0f9c1f3044a088c2498d25065608843f48851105a21940b981fb0f5a1d6c75f832f04f209dc14f884d0c4a0e9442a47ad844a088c2498d250f591896277832b070a08941108667219a1c5c38781d50c4a1e123f4c32b09261f5c3ee909910aa0a4c43547d786560bb614a886a83e7089411184931a4a0cac1c287d70cd642641d387dd03e62004428882d10ca03340b984ef074a213417688708faf089411184931a4a087c42a87db1dda39140138017058604f43f447cd844a088c2498d2510a11ace2708cb68927124c11282230fae21dc3e686b306d20d340c2882c8f9b14b42da87f10656088411187cc8fe31d6c1958225043e08841119007058a39141388e348fd30cac11082231bd237841388dd68faf124c42a47cd9e663b4c1388ef68eb70cac112822104463bb478182711d911b4e0e68cb48d671fa442a46258b6e434a288c6b30a11124e249820f044a088c1d283a70c6a0d3c426887710e22b94428449389260e9442644938a5a16d41128027043e088c00b8511259604f424986d28a2321dc29685b50f9a0cac2888295044a088c31284930eb616bc799475b844a24044564625844a009c10f8017027a1d6c2d78be1108a20940998dc88a2308940138223002e14443fc86250b5e1f943ad849302791f363fa832b019a0894111882311fe07f457288a90b9a124c1a688ed107e05bc27884e106d61af21d2c22504420c9418383050c6e07641d24511844a088c1b0836b0fca124c3ec432b86561444432432b90920884111931f06551eb6428835f10591b4e43b836110a11ab631c91ac8d43198c2b886a1235d10961f3825286571094435866310920cac21b91f50ada1f7414b86d30d591c063b783ba8da721241ab87cd06b22142356d0a121991096424832b086e47d432384250d5a22243f8884923ea191c21283268d5b21248fa8647084a088c110828703b618e4195843720e60c3c35686d30fc51ab6435852d0a520814a1982230442212414381db23ea18e4839830f06560f94112864103c60d54323842503d20cac21b851107ba127c3568897115a4b7447393d523a646e2356d38b24de223a195c8490d5a0caca0f8805102610ec3fa432b90920caca0f87dc8da71f5c9c587f886572124356832b0e0247d432384250446088414381e903b618e42b687ad112a22243319073061e202444b937f09561ddc580874125aa0f0c369880f27ca) (ReplayFast.packedGroup 6 0x15142a386e724c6311a35fc3b10b1f47dc66c43b18e7e09346148bed18462eec298858f04361d0c3b38c0f0e960ec435f8725077630123b3cc29184617e42c785310ece302c1ee877387c2107417587698a4a4a7a3b3c74304360ebc2a0904a8e971504605874787ba104a3a1c5450a8e303c9318bf08e7f04bc176c24d05d91b9e27d84f91902422c67746bb89f613e4645908b1a090bb6241925705d9163e2c6858f19ce305a35accc523ee3052359c02108e518ce4ed862180262bba2e6c15b02ba2db22e0c055234116c6642848918fd162660784bb182d15be23c847b19e612ec68144cd9832332c6448d030fbe33ca245c14304e90e4e10083210f550cb664482c318310bb61768be917760b145e342eda58232441618c2885d71214673847c84ef07fc910422f823e415a0bdc8890296126a0b1c2db1bf104d61b7856a81a305d4359405b8fba0884112822f00b6225c62580d1064a0ea43e4827681a3016c1108225045e225c62588e7104a050c0fe87d702f607cc1ab88c5063a0e4c38986a9099a20cc0b184a31509016e3eb817b044a088417682eb00b6312c193405b8fae05ec02d81f3044a009c10f8223002e034409a832d0916398c72782c71b8604f40de858901ea170209ac0d102f61f5c17682eb061e016c0f9835700e204d446088e30cc215ba09ac32b019a089432e81350b62443c22583e511721f2445e880f1e1904d632e852d004e10dc21f85cd117a46d423981348b9b07cc1ab856f11be07cc1ab856f0a5a009c8da84730b9a128c23e45cda52645bc41d456f8952455a068c17b0fae0bb4175817b01a2094419680570add0bae175831f06422042176c22f0fae05ec426880106420c94175422f86560bb4117831506262092117c17b05d605ec128832d065605ec068822f00b607cc1128027043e088c00b85c101ea15bc2c4848b1cc6393c16389571b85170622285b1844a087c2c9cf0b1e9a0b1472d4589844a087c2c3cd891b260b146d0456f82f60344112821f0ade47a472a456f806601ec3478727191a142679f82c51e090346112821f04420342266c1f3044a009c10f85290446005c2458e631c82393c2c88e5f0f2239848228e5507761c8c3cb85b1098b17cc2b5448b891612368fb8f3e891701d416282db0a723b7c6f2813d037a06546c9920b20010cb6112821f01f90bae112821f05233c9472882c51e0105ee195817b05da1f720bdc17b00b6087c22281cd9cb647dc79b41998cc6162a0bdc4370a5a05ec88e85b482f71fbc43540fd9a5205ec6a040d19d7638c41628ec680b71f74068805b086e14b4013801711a210ec479916f22a212e433485b52659034602d84370b0e03f43f580d122a61ff2068c32b0ae6195c3e282910f8a0894111916f22a2210c3ec863503ae03441aa87e481fb0cac2b981cd086e0a5421e915311ae195c07e87c5116903f60f9835727e21c3c8a988d711a60894110822322a2210c31b863503ae07641868355111a501444f405b865621ac02d87dd01fa0a543318573202503f643587dd10b2016c87f92d501fa0cac14a92cd097e1304102832b019a0a5451883c30cc613bc1958573070a089411084a30b1640543d087990b6e122c91186e5027e09f4175830d093e223a07ec7dd10d60cb402d832b052a198c2b991210656216410280cd052a1a7c07d80fd005e198c3bf8509280613bc1c290ff25aa0244262848d03aa066427587ed0ee5131606682950ae618843cc86e5213a09f490b875720b10cb63ee805b040a21ac331832b065a131406682950ae616243d0869f01fa00bc3cc86e50e9207cc1ab84cd21e60cac39f8858865b0cb419584e3091f0a541ccc573249d0cb619582950ae60334331885922421584102877f0d3e1d248ee80fd01f600bc87f80912065016e432805b041a20b202dc05b0fb9085e25485b906424e12068c1730656034427a81f306ae0894110856f0fce0e6438b870f24461b948fe813f04fa16dc175830d0fc5016e10b805b032a0dec0f9421790d6085c432911b10a9085e0fb832b052a07cc1ab866527e2216410b8864826337dc6f282c51b85016e02d82250446219443b942103ae4c2202dc86b0cae0ca4195857303e60d5c3ee8295019a07dc42c87d50b9a13d40ba85db09c21ad43c080af00b64b544008131196d085e22884188263195c195857303e60d5c1c286af0d6e1b943b387850f864274875853d2052164c196405b82ea0cac06681f306ae0e1410b87430e961d1c83e87690f4a1b9c35d8633026206b487590c304fa016c29f82eb0162164c24785c08b9b21442e6885e8e7f464c8aa9191194a485c39f87370d1e19d491b84a720b11cc60a181410e61161e3f98586914307ac0f7806e80d701ac975446b8b6611ac23e4527863e080c14b8526913b06448c148998152156c13446018c022ad244ace97058e399a449c0e10055224621f8205210d222624c8a370b860aba1dcc5db09ba1e143bb83b8910f12cc82f81d901d9221605e927e8e631cc41194883806232aa237c46f0b3a04b243fc31f26ce47fa00cc01923a921f600c88aa90f7006459740438032010a2f4c0190bd121e600c9440831f00640c74871803243ba436c0192105218600c91a690bb00649c940818032020242bc01925b1214e00c8a2a909f0064976484b8032)) (q (ReplayFast.packedGroup 6 0x7ac324830b18762fb461a900d191a30bc38e8753257d13ae0f5863b03be1924121830b076741cc18842e388fa11fc1e1808d03d61924116830b201a0ecc82c84eb0f2216c466482e304661b5c3928c8d0e0e305c1158bae89d711fc23e808d0c9207ac116830b201a332c64482e309d60eec33f871c89d7332c23f853b231a30621d9c47d08fe1ca438e83b3199632343838c1904562eca1d9c7290e3a1cbc33d808d0c9207ac116830b201a0f0c27585b118fa32141dd83bd0a3600141d944eb8e661a0c1718232879f02340f781eb03be079c65185cd079e31d428f8c330ade13ac650456f811a147c61985cd0ade325c23c8ce7195a149429b83bb0e3a1c9c39486990c9a327c9438c9b24c64a7c6248b9f1ff2316a326c08d192e15bc23c8cad0a6e0eec38e86d10b9a147c619805d03ce07bc0f581df194613dc27d83e716da2d149209243052a316a28fc08d079e31d40f585cd0ade325c0f381ef03be328c1248b6d006a0ef438e8753257e328423c8cad04860b145fe43cf8b9a0f0c2b7808d192e079c0f781eb03be328c27d864909f20894845811f08fa3284806925f0b3a12241858329048614bc5fe8c8d0e3a1ca43a9864d07ce2db402c83cf0a3e116c25d8c9b24c610342058c49173e19cc654464d811a079c0f781eb03be328c27b84fb09f20fac64f8063008a14040158b3d08064a622e6c56f011a07ac27d864909f213f464c90db0616173463a8643a116403423e45cd811a325c64c858f07c62db41ee8c9f211e01443218c9b006a0ef438e87530ade49f46508479195a14dc2e64643811a103c65485330b9b4d8462d456f811a13ec27c84fd257a00742b783d9193115be0468c9703ce07bc0f581df19462f2c22f87270d1e1c7439484fb09f24af4010803f0c9a13dc27e856f07ce092464f89db18661404943828d18b6326c931840f189232a4138858315b915be04681e703de07ac0ef8ca30b9a48dc5b644eb89121e449139204865b02340f781eb03be079c6518c19201a0cb2266c0c527910cb615b8c8885d7011409e4109a4d21022046c247049a0bac1f28109011a1ad2176c53b26c1042617682eb07ca042495b8412811b0bac0ef810905da11ec32181e724c6023495d923306aa4a7c0df837a811b498c08482eb05da093423d847507c20f94046861523ee30d46268cd3000e3192046c4f909fa2fb45dd8c05182e302c60a821b007e0eb408a805d077a1c7439087290ce21e3c943808d181e4ff42049263184648cc5f885330be6159a176c2eb07ca0f84084847508f609340ef81e703820bb45dd8c171816305495992b124ea4aec2ce92a9181d0bb6175810908f647dc5e982d519610bae175876708fe495c126832d17b90bae084824d0c86079c23c82ed05d601243a3840f08221b9c3b38ccb0ade1334646925f25761c8c2f986150ee213ac81183528ecf13dc27d93748dcf13dc27c8c190b1230543738501245227a23a3c2eb00920bb40848479049a190c31d876717da308c6028c17183214cc1dd871d0e521e44605908f0e8e006c94f92330c3a06f4064476784a21d9c3b48c8d0e3a1d4c39483c305d60bb4084847907d610343cc80590f8630ec61e8c37091212ec1e7851f08b51f0e646871d0da218ec0ef823305c24cdc4f5479997022d845bf8791891241623b4c10908f230d46648ccb00ba150424483cf0e661cbc341867b240a31f480682e104651d9e17582ed0212190c31d8799211e1d1c00d929f24662e2430e42eb821211e4126858f05d61d9c3c887690f3347dc65f4791a3ee2e8a3b4c7690ee612243c0d1f719911dce8fb8cca8ed347dc6698c3520b2510c399476797da308c6058c05172a305c60c83bf09124a6a3a5c5b30e7f15a429746f1a46615aa35fc5510c2a15aa2c7c4f909fa0f74847801b13b50bb622981ef03be1bc2175c109026b04d42da90ab0ad207cc29741358a4a16cc2b5410983de077c176813508a6042408580bd07d2020c23e82eb0a5a21ea1d8c0f50cf104d612886bf0762093409a841107ca11f492b873f0e9601642c78c29180a2e5429b934a8b1f1d9c162858e8ecf47dc63e474b96be2da41628b8c826b0bb435f824d026a31c48228c2b17ea31a45b28c650e7e0b5c02e8c5f248608bc07a8b98826b0bb40f7864d051a1afc1e183eb08ee0ec43a5863b03be4f2419283a7010e28ec29281348e97016c17683b10c8607ac31d81df0c920c342d48327074e14bc99b92468e7f31c45fa82c518ad1b9e27b84f909fa25f45a446bf849a1afc6758c0b197e14e48fc46bf849a13e427e83e307ba423c1f080510036121423e89db24ae1aec35f86e718091afe847805107c6093429b86bf07ba30541f18b5f211e01449b08bf48d7f14dc1628b6924860b5c073933718ed1aee23e9257090a30a466c8b8d192214ec92180e7057a4cdc65d43b18d760ec467583dd0ee61d1a1d8c3b10d761cfc16286bf090611f41f087668d7f495c63f8bc707ba1d1c673876908391aee1d8873f07860ebc35f85390e961d9c5e98bbf090631cc2a0845924ae1aec2c88bc68ecf07bc0f5864907d20f94450841d0826012404f929f0a5200ac09c811f061a0c9c0e981768e970ebc23e82eb08b2495c2c6874b0a820b14617474b8a721aec63986e7858a31f235dc53904321c7436182c50d76) (ReplayFast.packedGroup 6 0x101607b80f9080921560798d8e90a70edc1aa84f90b911f9e4c48981065e24b227bc4f7037206cc3f3434386860dd2428c343014a4a12426c26f06560e3430985690ade14ba420c60d0c260eda41dc31b13a520660b08818907307740f6810a810307cc0408352906720cc6da4837813a1b54132483381ee03cc6b64825a31a071240cc1591c2d2046116826d03e2052427e480f81160f12400c1e303b607023fec0f90461196e0ad93cb0cb61c9c005868f1105122604e848902ed1fce2cd90d48fdf056c22f908900f91fb63e18dcc8fd702742ad90c523c61022244c09d091206dc03484ea8fcf054c0f847e580ae01e23f1cf9505b6380a3efc60f0a3d1cf682d84828463015c01a80790d0a1a3c36887270462145c3cf464f9c8a3a4c7458e671d1e193c39e927c8fbb084c42747d985a63a5a3ebc11f00551f562fc85ff1e651e063c088188fa70b3c1698e628bd317a439547c98246054a3e1c2cf05a63ab23cccaf9138e2cca3c0c2db18811d3e2c180f7261a1d3c221477389762a1a3b4c0bd00551d9e83684088e8f0b6c7e9474389f20aba395c55708111b9e2f484d88daf40d488f908a8d870b5416b8df68d771aec16782b71bfd1aee70582c31eb906360c68189005518ae017862a8d6b4dfc8348f5e8d6322cc44a8dc8882f43542a884168d4711944b8468384ba06348c0828a8cff0cf481a466d80d201940f8465188722452326c12b0b4e480a1d8c035076119261a381f08c8706c40f8463b808a1682319c5e706de186a316c4ab0cbe4efc81691ca8b9b02940f845b18f664f6a0ccc1990b6205840ad8dc68b6334ac0ae8d1a83334da4699406b88761e740cc405180a201aa2d1c05128491686028901e8a0b0144282454b80a2152a2c7c0511495162602892e28137014404d456f80a2168a28fc051284513f60288fc889f7014497344f980a2168227bc051203113ae0288840824b0144092405f80a2017a244c051201d0f3e0288836876f014432841f180a207c21d9c20910a50cb602881b1203d0c2e2c1862c85c7088439f405180a219b2131c323111507be1b4910083d7150436141e782ea496a0efc9ad0dd2299209ec0f3126104de48a8913094a246208ac0110d6102ae12f8352811b0114944405180a2045423d80ab19b2023464b82d1231a3012055c05107d247dc08a813d015646345af40ab826e0aec166853723ee04540558059006a1e7c921871d0e4e1b443479237062608cc0ef824317f230041178b9501e62fd20efd18d17d904f68fb813700a2045423d80ab18522e3401a8243077a311438e854123d21b441899052826f0144046813707d22db209bc115011a04dc8c68bfc826f014408a847b011a32b429b879f0e4e1a3c01a808d00a2045423d8cad05ae324c1628c750156016403c822f07ca2e7c07a8c9e822b023408a848324ae04dc5e58be905762f1a09bd257011a04dc65682c718e904de92b82d30572324208ac115026e0fa40284137826e00fc01a8b5a826f2f4c0188b72822b04dc09e8115180904f609b8bd3011a0b3c64b4137822a04dc046813d17fa2eec15c8bf9257617cc30a8c230a661d0c3e9413d80a2023429d8c730e421e3c0ef82cf058631d495d85f30c2a32a42b3813d1891077e028808d17960adc5e392bb0be618545f28567178204f693183e5082504de0468137027a2f2c1648bcc827b0b3c16a8c92826f2ff45dd82cb1801045602883e509f213f41158632815701441f0808d193232fc09e8c0b03be11ec23a8bd719c200fc08a80ab03ce1c9c3518137034208ac5d341e780a20f8422f8bd681570f840ac80aa83bf01441f0813d1816023464c8ceb231a0b4c5eb413d80a20f840468c99059e2f5c168847b19d502ae1f48b7680a302340f584fb0c9213f41e780ab027a077c86d83e3211e0c2c02881e703de13ac13182e30766010419682b716d10cb690c832c8767332c5b98161006601ea171c68f0e4e323415b8c7c83df077c2c783e301560f3c0f7822b04c73064602928325222d7a0f7c1df211e01442c783e3079e089c16886ba83cf13ec27c864283bf02ac1e7808d03be31fc15b84eb1815077e0558cbf027a0f3c04684fb09f2422c23e84eb24be302c64682c90e4e32cc367833d18a208bc1148ba6827b02ac1e784fb09f24af423f801d24ae423c5eb82b918fd02ae05592570c9202340f58309079e023431d81df076502ae1e7808d09d602ac3b98c18815716243c0858908fe11f41e782e3011a13ac28f822103d619242b783090b3a14bc92f8329078613ec244824907d6114c0559263081a102c09e8161134d04f65b98b8716c619cc5ac40ab865213dc0ef81e709f202ac8b18049083615442b4899502c22dcc5bd8b6304b62d62055c1eb011a1924184811f0c7613ec27c813d076e02ac41c895f16ca319c0b092aa815707bc0f38263017e02aa2c4c47f08fa0f3c171808d09d6147c11081eb0c9215bc184859d0a5e497c08f84fb09fa305c244858900c60f9c022802b08061caa2c4c4f709f613e45af816113c6278426e84df0b12279c4c9926321e115be23f847d079e0b8c04684eb0a3e4034124856f182e30145fc8b5f257e00d493b456f8ade0adc642456f8ade31f45b992bf02c20164019923f0eb115be0208c8d0e3a1c9c3a9868f257e307c5b4451f811a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36e25dfc2d71f492eee4858943127e1ba44994bb3926e0bc449f4baf8076306a324c7c90c912eae16082d91bf1014609c81b100a200aa5d3c46d25e924560fb8914921308140fd8908969313845a44ba38b6614ba5cfce6905763a82295cf5b1cea0b147d2415da16e05742954b6582460aba5b1c45107d52d8673991f71f1922065b28b60851f22045ae8b631e650986130828e973315f41db47919c6639dc3c88e7c8a573c7c2958df0972b26ac84b89ac8ed3030c3b44b8da17236b478e4b878b920eda5c0c877060d05760b0815d1a392dfe01a803f1a3d2df60ff939c96f7016476c4b778956242a5b9c8c110812db62d587bc96d70aec7274b69a0b611f25b2d2131d220b3475a47e38fc639ca5b1c2d11ca52d8673f8f9105ae3eda5afc12305612d764408f148c63478c82d863096130d7c1b58b08969f215c216439ba73a0e6c58d8b4e966f452c4ed49879ece0b0c70a496f930e25bc4c1843d166d25be21c843f12dd2d6e7f78e9a96b336941628dba96a33fcc1628f76968720a474e4b3b940605cc53849df9fce275e1628f7090533fc41628f74867f0bdc19f81f08d6320a435849d193a212944eb42a98ca210fc4ef418983120aa20dac1bb036a07c2462c6471189261e4c38b5108762cea56ecde91e660b1c781499795ba370a091c123132d025e7a28ec71dd6025c7a34b41a23e40d2575cded15d63d12599cafb0b3a240e093812312060ab23e9c7d310612cbe81a847c963b379c79282c71e012c3616a8b0c962f00947704b0d85863c0a311c9250c452c2e7298b07a3ee3c9a3c0c7811d512bfe30a942a95f347dc7024af79ca2379c1618f0092e319ac4b845578aa6155a01bc037007e00ec6c142eb85d611f257ace3923ee3b52576cfe723ee3ab23e9c7d31b860b446fb4aeb85b6395a56ec2d91cc52ad616082d71cd523fe47f8e529223396478482c51e8d0bae09082ea8f0347dc7f04481823e1202328c9170ca22442311c1330c4504c63c08130915b0e2c45649138082244a51fc5bb02824c6a51ac6470c8216a442b492b946a24ac21d8a3e956720fc14640379b3200dc6f5491380763622442d159154d15162a289128913486c244448b894e122a350c4390d4100665378018872f19841cb40d381a6221243ed1f510f92ac629291428fa329bc3e845ef8cba17ba54fc1fb20851a8e2f686a28d07036c34146338cd618ca54bc43d21fd29bea0f805a94970224042808b00b600aa35ec1f50d7919e601a867886e70e141b941478706051a226c44d2871098e25482629063379c72882db1e4917a62f48830945b0b5416b8e0e94574eb49ba4a0987fe4af24f5ce571cb238c472d80971c8127a66f58e5505863c12003cfed1d363b5c7f080071df9279e6f88e5d05b63d4220bc525082d278e79f8e5505b637aa4f0cf4f1e723ba43398d9a93931f0c8f848bd83ea22f24e3c2d7058239ba4e2c309258e05221bcc38b076e21dc111837903e523de47b82210609231e73d91f71f3520ee463883a932f049c0f8499595c22ac456f8ae515650c6618c8afe829f053c24e412588fe049495e4993a81226bc18e8a8093133e7c8fb8e7e92b726ac551832314f9018e116826d00c646ac3364781825e1e023b3c76713550d9e1b3895b15051d9e4d189b127c2262a060c7670a5d02ee05d80c100550da61b489a292fb12aca19497794aa29444bac4ab133925c62f283b692d70bc45514957a37a059a1b4c9b106d2262a1b3c36706ca2822496ca3726e9202e405837c922714cc81f8564920f3b8c7968ebf1e52025c795434f86a606243a1834e919f196485f44fb818a08248409389225a041427d88ce9167031489688b2920b21749c4401b80360f6224dc14b093514262848e5492070e240f845499dc23c7475e8f1b012e3c62210c3d70055025e2a4809708422d7494342678ab2099a480c06f10c123fe6f482db1e6523ee01f8dc28fdb0f9420a47c38fda1f0c1688e2a91f30dbc94047ef81f21fba47bc877061123d60a0920f153d23ce44c841491e307a4123828c91df02949ae48ed87ba4eb2475c01b23b20452473c3e50839239612f833d11c721dc18648e18456094a447c51f111d237e27e8252893711a424d4471a5fe11c48f940838106451246dc9bb26762b7a46bc7eb0825175632e85d48bdf197c32a8b508bd714dc29d8af71d710d561aa85eb0bdd235628f85b491a7121423e8121186123461408252919f034c42248cd88aa1762465c5eb06a9231631f88c490931b6c42448c98a9615aa436c0bb10d923162ae8876918717c49ca48c18ad221da45fc5290ad522f609986b887fb0ff436c46278402189a310c225005507760ee81ed0205099631082649177172445cc4b5090922de81a8482916b0a8c42448b3841206fa080c10101fe07c2458c899082522b643b83b691573a1473282c71b8d22a62718b0685cf08b4173427f84fe0c32453c0f92395229673d8e77084239e20bdd05b02f515362a685eb0a5d228e5a1852e914316ec18a8996913f1494135483b95d620ec58e4897818e013a44ac201121d223e2b78482911b09bc195887085530aa41aa85ef8bde14ba445d3ed1c45222686a84129107213424148778b8a14ba09bc977026d063e0c784d88aaf155c1db486583e22d0c0a9485f99aa0a2242cc5510a5d) (ReplayFast.packedGroup 6 0x1dae19381b7071606c4024805b029207c4329805110e208ec9e489eb12f2241c16b80968e7b23649424653827604e4015445982de0a1e9578c308303013c8c687f7023e0604618816e8393281448e843f1405067e4bf84e309be2d320c0c04f02764ad48c687f7010e047c02d816f017e292c015823b04a505be1f28a16809f05bc0278181064a12d424181c9002a2bbc587416f8302013c25184b5064a120c82d8459256a172418783870abe016c5878aef0456011c12092810ad6232400a81c50e7a0a1c2a7865308e61f9c20a86e7086e05bc0cf88331a1603cc3f0876b1302298c24989aa8fc326bc3f08aa2906727d414a8a04833f07140cf8add130621544c04181809e12d4241818128560e8c1d092b50c6a075c1f28833142f10544edc54f0ad520ce20792af26f9060644d820b256a07040c0818708e507261c3919f187619ac50b404f890612d40e4830f094620cc9e493d107ca013c115840f0dae1ac2027d3c900a60a3406d88af13b611b4525887d049a013a419c8330456103c6114833838a067c59b41c9894612d41f288330fb22884115804700a644449e481c928120dfc5c68b3723922d26499890b127e0a6614c89409067071411587d8839328841b391111066502459b81c9127d2d0e78b8d951dc2350c7928bed1e392cde4fd8a03140a13b448e4a8f8aa22a3c8be4b3193460bc44d54b09a70e268a582c05305124f22579c93f15420a5c53e4af1927e0a5c5504ad3a7920a3a50dca1b1d8d2426100890885070a0ca0842c18582393a557c23726ed2406804900b1202070a3f1ce8523ee3e923ecc7e3155e2b4c3ec8dc895a70b341658dd08fc71f8c516ca2d1d0a0b646e34a439486208255fc085047605341744a259f723e4a2a6c54d06a528865128a20955f0b3c16482d11c3529165f49306944b28946fb82cb1e65289616682d31bd1288678a8f2505b2379a3a3c12305550eae3a383ab2852373a24cd3bb0931287e1c582f90a951d1e70b87471d211b6606e88570db101962178065047d286e6e982db1c61285e447847293cb30ac72b49df93020d841b584dd143d273e17c8341076d273606e843292bf384416d8fc2898f0cd44af84c69397277c74c496387120aaa1fec02b01ba0ff2072c0e512c526de46d8137052a2d1218cc1db2041047608e8318931f0e7c337485590aa0d844c786e9142d266e4f180870a11259e23e898708e5255655f896692a70f941f08b36925f391471a89551d111ab66be82c51aa901460db8050850f0a1c356828892472d0c6c891f71c96397c6678e3c924334a407a8d888fcf1f9c4a981c9125e2484572892292e72d0c6c891f701e634d246dc8db133625cc4df499b91b64cec569483390662f723fecab5168e2d5471f8ea10ffa34e24aed1f713c503964ae896080cf019c0724987a67212124bdc97b23ee3b5c7ec8b311af125ee71d8ea5166234ca4bccf2d1e9a0b5c72d491b856647dc5f94919930e0b5415e8dfe90ab266c3748a1a89434c9c5e091f710aa34ca0e4c1c912f2128448d47e183fa142c4bd877d02661e745098b4b14891dae630877b0efa1d743d8879d0fc227949af876a8fc3475c4db476b8efa1e743bd86fd139e27948dc89ca8e7b1dac3f0873c8eb71d6c14347e78fce24624dbc6e9155d260e5848a4706c228924c0ca2106be2c124bfcb4916a525ee449848b15e609d24accee523ee39024a9c98312a62b944ac4973894a12ac4db45df929625ec4a9897312fe25644c085df0cba15cc4e64aaf955e2bc24f2c9e5169626da557cb4b155d174632f85d098770e1c1bf89709873416c0984c379a8e47dc6944c35890a11f409090b492bf12a44af4c33806a00fc68d434d801219e215fc2bf161a393a08ec04918624a2408e834c891b0b5c2464c2fa3ee1422615d1f71e6930a62468e62984b36248fb8d9898471b5c0984a3b947616a260cd23311c60c9a60bc2890fa20a1c32386410eb6047c9b64c138eb60a2a600ce5f23ee3cea3f0d0b10b690d2e17b82f906961f840f84a2787864b5250ec2bf1b990c6650e8a270631257621c843f12b92fae806905b08fd2c3e5f5848293db10f458749dd9c3a47dc6e646518ca2277421e89ec97db14dc6004b5592de16bc4b648938bde19643318b5481bb03744494b4797da47dc609437f8c6e0dfa493c439124d2ad655a8b46982b0b5416b8e2098273a1c7b282c51f85303e51d80870b4a45da605cfbb23ee3a321a5c1f106962d7a602c1490619300604783b097fb3f3c9eb4bf99d2647dc7df4bf5a0724bd24e3c4150852276a3bac9c70ee92fc691291c4832704a40c94bed857a0b5c5b2d1f71ef10d3e1a782ad0426168a1a7c353069e078c1098b64948700ec9184a2194860d845104beba0b61ac255acab51f01271e4e38eb7057a3e2a519ca3317d60b049914beb9f120af475a4a339fa63da41628e90925324ac494843d1465240e48182ae957b2af419089b2862b0c54189832114cd2fa65f482d3057637ea5f4ce1b05723db25f2cd6901e636ca5f0c03f006a3482419c83301ee03e46894bdd9b2e3cb407a8d448b9b02842e64bd9813605da5ebc11f0b112f4e4618899229d2f3e81e8dae979b2a0c1788aa49797226420d4bc79e663cc42fc8f2e862b267c18a89ae978b26ac4d7898b220a26a25e0cd7901e6)) (q (ReplayFast.packedGroup 6 0x30e42414213870e016c3ee888109f2223c99b84cf0fc22bb457a821323ee275a109cd8d0f1a391a0cfc0b504264ad412392810fa215ac9ed805b109e09341f5804f131e067c19284ad07a613041f583d306e6133e3f0859289831dcc3f08aed0b5e12fe1d58942842712d4027898f042612b695a8387064a17244644373890210a2109c6f106e502d605a82130b66128602d873e87e715a4451438d80a64f241c683b68433177c48e84df1279084e22884a107e602d42f9843700b6013c19386130c1a0f94242847d231a4cdc8228569088a102c456852f0ada119c10985a7046e0f7410c850901fa0a847608137168a149c4898c8709562c52250c3f327920e3402980b500b6013c5b9832687e702d402d909b22360fcc1f2847d186a0fd4233873e87eb4dd499343f3816a013c3358325070e016c029884107ca11f42b785c90ad221e20bec3f507e6137c4c589f902fa080425043f39356298c1f98a028943197c28584df0f06262c59589f687eb2a4454c91e513510fce3538a70835306a44cf43ab899e2a9a05ad2b50b6a114405a866f06e715ac94093db033f013c1938a1f2609055e9518aa2816b4ad41928977010e22ec027839f070e102c208845107ca091c2b583dd25024f6c46485430fa24e7c2db85c9090e0eac82293271336161c48880fd10b6244c1de80911d821c743918c87016a40443b2815707ea0fcc26084bf033e270c25084ad10b213741b98ae6894317bc25583731329067e0cf85ef09560dcc52843ab924625fc1d584a0924725cc49148bb809e0e7c1928387256a463444ac8bb11911e9e07a924281cb0394588843f13d91d0e10288948ce337a45868e528853258c3a142a19ea23c341628e5c84b724cc4a1890b27b224fa00dc415138e10a400d42198b1a4114109826f0a1203f44888587075a0eec48980910e3a1e9c3688f451cc63c4c02c82190ce20a8412d8eeb0502490476349cd8a9614ba4c8d3370829260e499893d127e24ec0a3894292ff24f449f84dd128925ee2b78b8692ef0f94242497191860be482e4959a5be26424a9cfa5058a3d6a4a8c4ef09e613d4592492f9afe36fc0798f4c92573e4c74082bd1ec124a674091f71f41249e15b8f8c91d70b245df432d8fb249ec3fb41e583ca0cb2313c3210c4d239689c87d880cb405c03248d38cd2186a452ca6f1565224e25c84848313009c0c4486186da463a42cc4ff112515561c3897084c3036c13042838aaa0a0a3ebc2250fad214e111885880d715c403548258712214a408c0df11d50ee627883b8891b088c47243fd84422042196c1d706590eae442829512ed01b622283fc809f013c0368c3500da0e2e115882480db123402788d3091a0eac027805b00da0e1c430406d817e016c03683270716218605f80c7090a261c028883b94960faa036c05b090a261c3298a4b07d601b4129448d875610542a7804f00b620ec1c3847d0a5e15ac3b5848c90770eac20a854f009e229443083270756013c12384151076153c89e937490c30eac20a854f009e2184452cfcb0ad520ee993883b115e4f22440d17d0c664a023fec57b07fb1ff41fe448d8cd615ba1d5c3ab009e016c21b84510822123423e888126ea121c9c68467114a0c9482d8927064a114421b8b470eea0f74123852f0aa215a480e892f13be05ba493d0dd201618dc44e48a587460e8431b81d9113b0f7424f488191020c9482d8a32891b1234192932708fa30045858c2926ea17f4233873f02df05bc4d8448da1824c9c2468a071852172c5ae43ab88221144027805b10c20c9c44e8053279208dc144828d0aa240241d593751a3228da1d5c23705c20eac5199289011a00b425083dd12f52276027845110c24c9c193937507ba28da430c28f279222043fb9375155e2da20cfc19f1482291c26e8a3c80df0f74037485595064cc4554483b8fc21e02419c7d925121fda3fec3d513991f9e1d1916d07411f868ca87bfa7ea24fc21e8a888f3324249e1477394ae251414a8aa88ed7467c581473d925624a421f892b124e24a222cd2b50031097641d8951087e1e620c0c3e904a5013e25c804e812f21840e1404f80b6025c027866b0bc2186a027c04f030223a40bb847708b209741878181009e23a40bb8097233e4634251873d27a20a2239ed3c9166e12366008b0b034a309212ec181009e23a40bb8477012e0dfc8cf918d04ba1166942910723c6254a12ec8e902ee1fdc569825d17e2254a12ed32903d2444a0c0c0972136013c0c081b7017e103c0d880490822463402d825d064e0e2c3f0912b0ed5097604b8181081e013c0d890fb017e0124208837f233e463402d825d185a44ac218847700a2194c9748311144a1f8c5b082d7114a39e43b98e7c84bb43c43fb8ad322721efc06f91128303025c84d80972012467c027918d03020c9c12e8bc911321fb212ec19522264f248228b0b279230944ac848d1caa0eec48992308303402c1bf918d0fee2b4c9949139181e227412e8952812f013c04b845882df2aac53486e91549025e0c092b5009e016c0b780bf012e06dc0d88049185a44ac3f08325010e1cf23f0c327029221c40f84097809e05bc05f840f0822060495a918d0ed60e1c192808708222ad40db80bf081e06c4024805b0272194c0288a4b0cda2d3c5aa8097168e1ff472682711c7d) (ReplayFast.packedGroup 6 0x1d740ea878502d6475c04984c9022e0ccc039807502fd112e22089ff028645244fd8457123a112c50384a9140a1d142659343025e16ac449444ba29227ec1918a068883281c3a38a04863312dc22583d308820c6421947478e8e41fc4fd832316fa07fc32e84b708a245444668441123a10644fe4747896e12c43a2ca0513f612b414b845712391d0e502865d089a27ec2568297123a32bc11682370f9627da226c98b0e8a113236ac4b113f511365038a03140a113448e843f0da91ac622583d30d611b5636a84ab13151b56630877d0f3a197c029856d0b162812226c44d0daa281a226ca0500a610e404589fd284e27ec503826313fe12d422646d580a618e435a89fb0c624d12358c6390c8e12dc5904507940610dc5028663087e2474a228c3f13160f0c4ff8201094e141c3bd875d27ae281a327c43f140918c6192898b0c4b1ba44fb40298956080401481668bd3012402290e0855b0aac1568021113d17562ab8b98804714a401184088b4714e429d8fa489271f643fb91eb2511113e1b68630880b0fb454b437988ca221c82f863f27cd0cbe1db82f90b4503760f180dc8313262c50189f727b2281a08ec11d1541051e53c843914fd04768c58a7e804f0cbc126824708a6041c8d58a6d009202f40628379081e04546189289130e04840c5844f2256051c36a83e118f2009c84c8775168e28044c0864e804f44ac062840f1862062c013804925120c9c18688c1023a241c35d8a0117f1051e1bc8453020e091c1978049017a031408a9289089e44ac61889870946103c0c58027015a46ac126812f061e0d5c3b383e1096a28a43ee880b03120c94833837b019621042db80e7178a1014249820112ae1aac3da85d514ca2a9c5028a95028e2a6a2eac5d521b1124e5318a031676124a202caf515da10149d289ca889f035c657862511490de62298107018a0cbc0248a6d2356091c1268c312512009c090844f0c3e1ac441b8379041e0c943dc83a70c6a18e43a3852f0aba0ffc23e8775094628043a18aa486f3093402480c52512091c35888370c3e30c40138327061a312c2db86370c7e191c9e09375074a0de446283ff14021dd2227c32f08a6041c0628c310242009c024928914da46ac123844f041e41e497085e906f62f4c1aa92610825113e062837d06ea0c9c2f390d7089d1d9e8af91408e8f18dc8db46b181ae32bc46e93fa8c53197c31446218ab209a2233d2651cc10cbe310832f22d6091c12684110ed646ac657912b08ce22dc358432fa2d61884242845318f203141268247065e0c94587432f89460c3c30f80e706ce1d1c0298c0b0ece32bc7eb86bb095a160c1978aa88e8f3cc47938ebf13aa351239fc4ad02664f1a314c663154d18868b586210e7e0e7c2298a6d2356030c05e87470c1a103c26c856908a6083c04186288e8f114c2f4473f8c420e7c192873f256a225239fc73f22d51d0e50189ab15460ce4531473f8c420c94062837b284e02f41cf845320f246ac209889920ea120c45c905b104a230c3954621848e1884229916b235629b405e80c3018a103c1be90fb090a15a430983e101aa18a624188b901de18a4312856e8c5314bc01386288c4345ac242933308a6031406180bd048e0f8453680d523564b442098caf288a22642698635064e0dd440586db0c411aee53e93b715411ab60a483268c33257c743444f861a113c111885c8c2f217418645fb940e27dc4c587c1140517d6940846687e7184c30683f28bdf0bd448140a585ee02940f845ed92d62a022f5c17b0f9112b625689fa82132ba408445e9841e0e7c04d92e109a6104a2efd3ed1bd9161e2fe87d51ead15367a985fb1ea9149e1198d4889a7209c395861689a30cf43a344cfa3ee1ab2260c6690c3112b62fa8a0489430aac00a8aee88d717ac74f435f86be29aa233c1f30a990e965518a7d074a280a052c0a5068e227c5af44059afe34c41628d5688032a3c94043ab8802106a094c6bb0f450426535835f13f5029e09480a709a204221b9d1e3218a09ac2f684d2854f24647358a1d1d190a9640f87428427207c10981fd12c103760f4812d01b908660fa89148427207c3a189d283931964285419f921249c20bec02108d2053a0bdca3702f5006e128801a816b0af46f2401b80361bc42d9801b09421bc200dc0b5003605f40278fcb0a2a4bcc1be417d8972006a07ec05317924f2200dc17d01fa067c242804f08fa184c02d80b50bc2091c1f58327266e07246258569115a14bc235801a82fb016c0cf80b501fa17841f58387064a19ac84d804f00b6121423e9337022a23a40be8467092a27320bec97b07b220f44e340fd81fa0c9c0cf804f0c1a184c05a805b07c2091c126817d08ee4cdc109914b157e4bf42b4865304d222b4297899906e9084e306861300b615a44608415115a14bc3ee85a90cee0a9415385e9218a004c3ad417d833e184c306832702fa120c09881c9943e03ba0bec05b00a64f244568551051103f625a819f009e0dbc306909b0cd60c941c384a3016a0c3c02d824707c209342b4852f0426211c41e943702fa03f4323837308ee28ea07ed04509f2223c99b859301fa14242c38ec10f4d05f602984f9111e10cc0979337019605f40e48405130505f6755821902fa0eaa109c2130cee217c836805306e6264447492ee86e7))) (q (q (ReplayFast.packedGroup 6 0x372219dce110036022c69080e72746091c6eb402783ba009a01cc0390a6a0cea31ec04908391746190935e80df0f9c037438d945e473a1c3c6b1124a2562159c5bb0ba107760ee82b317860e1c6068c6d05b60b4c5f9824d18b10e1e62a838705862fca1c3cc551786093415c8c588567463448d81dd8c7a0acc0ee83870c9619141c641dd811607722d0cd9f01ea3d2a0a7c879029d09662a182588b1703cc07c8dbc8a9712949e143b1925e03d407c8da0875f168420e427d888a452a0f5c583183507561d781ea833715cc13e41978a5e17842a5861c80ab023c29983b1075a151c0cd8197005e499460d879f0cf2195c38e80e91df24c0c2b9858b0f42075408880550ded1a260ac807c88e31494238434583e61a220f6c1ed0689026606c80988e5700d460146df811629620f2c1e303c913ae15984ea8c43188489f46598cd2209a1bcc36f16250a9625983788427084c27f82a4843307ec10c42618af20982321c1b70566190a324d2bb1831188e1b5862287130e24324439ba0ca0e6a028c04900a10826104886c88e314b423843b98cb20ee204bc1f3012d1b5e18d88f4857f0d5c15f46d59b1647dc6d541af896623320b2c16501e606ba361d2790b9d1afe259908a8d6307d40fb81f9121d193e7c88fb31b5e06940494223a502088c03245fb98d64ee22edcfff0a5d088e04592810bb61afc2a88223185a14bc3ef859d151e45ac11588d08bb74a0435f90990aa2088c123852f22d616742cb80bd018616a660283268a9b035c452427784ee2992281ce290c9e3aa2064c02d0192360202ec5db1c420174717853307821c9c347854d1a4e140c6e885a91c5a176c121824d1bb6300c70745db9c4200d42a68d268b530f8402e8e2f1c420f9471585331c4a153469380350f3e0164393868f0bb5161e02c87ce8a9b140c1278dd08a0747dc71042ed856e02da02ecbe700ba38ac1f283e70a99017602e8ddb0492090c1238d271ba2383c6fb85031c5a0f847128e2100b20bb202ece210b0e389402e85a90d0a1b142fd8d27049e41446e845fb806a176e03c80f91bed16a62a0805d0e521b4494392411c4e09bc44c8de3249a37da2c3cbe707c60f842a6cd271c5a140c70780270035140e0b085030a9a37447158df701f21b1c29d8e208a9b38ac03882431bee376c02980f91216041c657912b133a09c46f14503894601c41ee8e211c4a00d460f86850d1e1ca439385030486376c82c848716c64dd2281ce21191a37421afcae906bd0ba6930809d082905362ed84dd119d017e02f828681c3013c30f405f837a11ec027820d056606dc0d8805b017e194c3368049037a46741f2847b08ee4634209805f0fd60384395840922ee149493d87e11569038602d91e317ea135c31f8635180a239486e832680bf0acc0db81b100b602fc329866d00be06f402482e900da1ff40a691df181e28d204cc05b0566076c0f4809901c2194c5ec442f978e161c2a6442d829a0c121d2c0bf00550ad629983b485670acc056822b05690d160508344850710b4141842e84db47dc6958e7716f63a120a3cd67058a354a032c08b08a6041c229808b00ca184c31e8027078a030c8d5849280cb0194045845322d6051c01388e0828f022c41c4065811608843d982e30a4a114c27d810700ca030c20788ad09f20f8451482370af90196171808b08a61ecc083840f0116114c8d5906d020e030c0568243044213ec30d8357045a09b487c84f907c212d40328247003e051c447848326321b5c40541478622128c94484770b5216dc2fd8929074a2f144638503237a29740a344f9a312121218cc4f906311a560fa81f913451a260c690c88c9f0b547e3463181f21f3a05bc0b716ca39c205bc0b7045636a205bcf79049a3d8c10f803b049e46341218d5915de380476680131e26014c0798c070d121a5405b922b01223bc47be855b04d22e04657890c8c4b452c3f040b9811e1b7c34a878f241a02e41b185668c3323fc36189968b43106c22292608a0f2eac9898e0e89b72af418f831d137d132e222841c88434dfc255929482fb4b240be84208993305430c44c3a5a623bc0df444d888e4982225c76f078111067918d95162e3c5a21cc9930ff50d2e0f98900868b0d1414183b6867748448cb856686670e1c2f485a086330d2c48142fba0b6478c8e242f18d620c620c4d165017e0522069c22d115d024e4c58a070126280c50280d3123a10fc312809314062814069891d087e4dfc3c1871905f627ec2558273146227d2069c16b0126280c416808b05e2281c0c4820f0c620e849a286e90c6e27dc229916b01a64ba448280c306124ed4015418985e2281c0498a03089a27ec35a84ad195e08b411b818885e3114c502816b0126280c226843913fa141c06c84db140105ae0498a0302d612ac503416b8126280c17889fb066605aca1393a686670bc44fd866b0126280c503865f26fe1dec3d893bf13ee130c139891d13ea28c450242f18126280c1c7831d140e0ccc3a182f08667281c1c78093140611340b58a050e8610e413189fd187e27fa0bfc20124dd05ae48e80930c9e280a08bc1ff095216e41918bfe812731e448e8a07089628144fa844113fe20bc41581170646024a08bc4b90da9024e32e85b9095215cc06681fd070a050c27982fb06761c4c38b870f0d52) (ReplayFast.packedGroup 6 0x21021e4c3c900020f2c1f187ba87970f9c1e4c00110260f745ba42a589e613bc3b18c8c80070014001822b0ff1000e000918d07ba3022000c3d1000210ac39b86750549000600283d1081a112400087290e3a0f24396873909ea13c4001851907dd0f269358cf6800300141e8840d09ea13c4279874f07960f2400480010a2e0f0438e901107e20f9c5bc43d1889220543f88533088e0eec38e872907a209244044449800a13d427884f30822103c40a87e90892146428b83ef0eae0f22224c4f509e213cc001882b079600241f84447902a204c29993250e9d10ae0028411081a112466843c7881a0012152c42b102900161e3800509ea13bc3ef40ed854a18dc07643c788a200120d2c19d24be403427a84f109e613bc23c847b23c640dc59e8447164500162258817078e067427884f3225e1fc400286d3231a11e43fc87db191a1c743a9845b0b1a42aa002c80d078e112c40b800509e213bc0d284e70ee21c8c646881e889700141e3803b09e213bc40681a109ce1dc492e40ed8c6a03b21e3c815000a0f7465e83c7102910ae3a7842a878f0f1c215c3e716e10f1e01780590e9e1ccc347923518c500165d08005174a13945d684c50946112c5c787f5033a13d427884f308560f1c5c98c8d0e3a40443a9846108b611745cd8521001a497c5f583f723c640dc5d4842716450f1e0028ba509ca2eb42258b8f09e249245cd84610eb21a3c1e3442b800a2e943fa819508560ef401a845488572ed427884ef085500162ca87290e3a1cbc33d844b171e067427884f308f22eb422d845d0a3600141e0459587a21d3c5cb824916ad0f1e26283e3048609345ab8b970e562e7208cc59502320f1a262c4c5176113962258b8f08f20672262c19d089611ec5c7444b8fea0f94225445587be2d5a225cbb10fea0f9c1ee8b57174a13cc277815b17ee1d3a224d42d198106762628455006a20bc2248701100a0674206844b1a12208467a444b8f9a14dc1e087230ee2067427884ef089613942fe933719711c062628455006a20bc40287cd0e02209441c876d081a0f6c416476d833a1f34672844b19d11c060ce87cd17be112c5f144c5900a13140ce87010f99115640284c5033a1f3422a870197423344666876d081a330222ac701100a067422a8d0910ca2f7c8c68c1d0082216a432c19d1a12201401f885b9042210222ac805033a11541f38b8488ab1f3429b84548e031f3429b84c5033a2edc5da84558e0250ba224c80509ea13bc22a8449151121062068cf4889714dc22548398e9e413481d482f8f9a14dc262819d176e2ed4225c44b285d20b60ce8d0717b633c401f8820904b13cc277930102b61d8a410d26d285920163e6819d0fe2203440a942f0ee21c8c41244c5833a1f3426287f1101a17e441088148ffb11944a843d189ea13cc1e844c587ca13d427884ef08a2111459f8b2c833b1f34402882d0ffa14dc3fa819d0fd2153c40684c5104120b640284f509e620545d083e707ba2dc465e805907961cb439c840b18de3302415c4f509e61cdc80886750e3a4ab41e5482189e213bc9d48820900b1f3440c8411081e20143f48815287a404438e8825a076323440b881fa31a1fe240cc411225613d4278840f08622a1c88f8c6a8f9b1f343fec4f509de11443efc44515111d3e27a84f317150d363ef8107171a1fec36a87d50ffa0f844c4834d23ee3e8c7cd85350b061d3c36384ab13090d3673a8e830a660d348d847fd8ffa47dc7d18f971f3614d4318c0590c611f7e1ee87fb0daa1f5407987df0ffb39d473b93151d051f7e8fb8fa31f2e1f7629a85868fab35740e0d1f71a5506160c2836d03811f2610193e88f73022c2298b388f67082498747a7845645aa3d1c535224e40023d0c05305164f220b1c8ab02c6017416180b682c70b140b141dd82660a6a0cbc1dd032d17360ee85cc8bab07742ea43f383ba0fca197c1dd065d02960ee80a48633077418c433f83ba0cfa268c1dd09a11e760ee88de8f1b07744e7405183ba01421a7c1dd069d1e160ee8bd68efb07745af412383ba048a104c1dd041106d60ee81b48aaf07742ab412583ba04923bac1dd10811dbe0ee88a28ed70774432476783ba223a3aec1dd11a913de0ee84f682030774080474783ba1f7a336c1dd0cd918ee0ee863a8a0b0774282458f83ba163a2c4c1dd0b11026e0ee809a8adf07742b7451f83ba147a27ec1dd09f90f3e0ee83ce876f07741db41f183ba07c2076c0ed08ca4eaa1dac05907691d169038bca8e870b3c6fe46f785a20172377c83f22191ac60fa93d28cf33a548fb8fc08c97175c29741ef89c607ba322c13306ca2974949918b039e01c421b902b034d10061088c20878b005415189c48677047c6184283a2962264141429b9c220a6c6e4804120a21b34392833b2126386214dc3c523ee3724126833b1c3214cc3cf87270d1e00d48fb8dc9053638541218dd700ae01ec2008e0285370cec70c85330f3e1c843c787270dde37a42c180f90676386414d9049208e09bc6f088991c2510061f28818867738448fb8dc906760f160238d20867738446f491f71b920cec70a80f90486375c02b823104e2490c1378de10a6e1004429859d00b90cee708833b08a637a470184111b0e0f1469080f307ca206448543c5a3ee093c6e4433b8036022c229833b078a)) (q (ReplayFast.packedGroup 6 0x45cc10985ab132601ac07d839b0e2e1dfc3a481bb104617b45988bb315422fec5ff811714c616dc549815110364d341e192d5151106ee02d84370fc2101c20940fb9326084c2d58a7d126e29fc4d18a81087e500c3d586e90eee29ec52d8741096a206c9de83c325aa29e2035d09b22e6442c8b988852136264c09587b904260e6c38b869f0e9201ac49f81bb0fc22a2406785710846442407d41bba2e64dd4251909b13260f4c9de817b064e298c85393711e0101ae8b9909b132604ac3dc821307361c5444281c509562cd44a1806b03762a320e2c21307361c54485843f00d626940ddc445039a093478e412b8f72426c8b9911103762214095829716ee2bc20ddc7b921364f2400685b300b645cc09581bb086e1f842038430837745cc3dc8af1213600348888b1b13264f2410985ab00b61eac285918b0ef60d643d88397037613b45398a9514ca43c412f8d19103506ee3dc893b126624d425a90f104be4702095d09b001a264c3dc9111279206ec8b982130b5629f449b8a7f134610fc37487ab14b629ec24880fd046e312c23c812b0512482440041bb801a18e432387b900b606ec20d81bf8aae2e8a0ddd349037e003432387b900b606f40dd85b310962e8c2a9937b038a016c1ee83e508fe02fc06392c908e64ffc09241c580b618e432380bf0826155c977869d0a5d06fe00687b900b615dc5d141b58fc2073208cd0750835043e08788fb1ca9043e020803d1bd502d6188834c809719c415f80b51b850036087804b023206fc45b810f0f72012c84d93c9001a04c208cc00d021e012c3dc909b0c3e0dc49e48119206a04c208cc10f09050036087804b001a1ee484d8119036a187c1b884a1279207120dac04b021e06fc08c800d213606d425081c586222c720dac04b0f72426c9e44119821e012c08c81b5037f43c41b8912b038906d60878119001a08ac57792f1002a120c81a9041061223dc2e2854f03690466087800d0c3e435c1b8822b023106d69bd847282334bc445b8308821f463484d87b9001a012c9e4843881c31f5c4e2404b801a012c31c92d10af2467c2bd810f01c21b041988237218a4a14261937b231a109417440e1809618e4087800d00a64b4484d81b50622038408c85fb0276305a070c05301c210920dac04b050208b48cf835725a2157c00680530af615b484d819506223c847928ee1036a3c7c0df8f1d08223c5c5218d94837f1ee484d9173166a03942808651072a1c120dac00d0096014c84d831104720a1431c810f233e046425a84f681c346342508b1c80970384025410f8bce4a92070c00d239208dc86b837f06e2217a025c0e100960dc408781bd0f72016c20d90c510e20a2a087d09b062203840258371001a120c45c903502c62bbc115841b0996431405391ed05150386025888300960dc442f82390f72016c1f9887109ed012e3dc80e0801b012c0878299036a003484d92d1037e076c9e8828c837f06fc123867680970a6484d87b927920dc4025800d054a04c20dac29906e206d4152d035001a120a0dac04b001a04c40da804b001a1ee484d91732792038c3f0897725c906d614c804b001a1ee484d81b5064e0bdc07e81308533043c30f41a585b6396a025c10f0c3e0dc486b8241001a426c02592f10349012e087861f06e2435c00687b900b6426c0258299017e1ab214cc241034b120c81a89f0801b0694087861f06e200343dc909b22e6106c20e90c5231a0c9c968824705124f24993937507ba05ec62541a5821e0034473419f8bce1e120cec8c10ee905ae09882f50fa5046645b8b1c821f1ee400d40d38f72016c1d2400d837a187a005c6a310f1000e32f890b095608040a0831b0b76000c005877b001a251484d80930266059c91c86a50b561be43198795278900369e182e1153e1374049893d089e2b9449a400b8cbe12ac1008512800724dc32f84ab0402144c389877b1ebe000c41140059266242c27f8bbb000610dc2dd890b063612ac100838300a613fc0028945001618d44a087e10b0215fc1dc893c8017242c25590730416024c271819e800b226c14c816a800713fc9e487e101a61f02000c001000600141ee87ac800b0f84000c001000a002c1158c08801700040018ce3033a002c000800319c632f40ce8c8d0e3a1d4c621847b17a9002e23a8cde8007000c006811907ba1fe2001c00d021e000c1ee88128007000c005815b054904661158004821f0f8c006c001001a2dd41f387ba801b00043dd8003001600fc00284f309de056c25787610eca404439183c10a6633a440c83c7189e50f466d400b800232f440a83df16e210ac001815b09e613bc66b873a8007000c5e88003033a11e440a8cc708561cec33d8119034a31ea001c19d000611e440b845100022f54a1d80030ffa111440b4003800600045ea83dd102d000e2518001000614ec1e48c8d0e3a1d4c00680e7021e0f4427884f308ba002c3e7410f8002001427884f30fb61eec22e8119021e201c2ec8c3117ea50ea006c003191a1c743a99011033a001402484f509e213cc02d83cb0fb6117422d8119001a043c290858d100e079482b83f70a5e497ca0e87e88797000c0008c8d0e3a1c8c80887530ee20f2c1e8c3dd19bd0f2e27a84f109e6117422d800d021e14842c683f7000a067427884ef186216d40ca85f309d2) (ReplayFast.packedGroup 6 0x28ac429831a8237076412481e90206090c12383dd069a2e3495b833b1f1e24ac49f8501131102ee05d8db101e6368c1628d8a8177051c695407f8486091c148805302c6046c3fb81d9049207a400a810303c20d342d880bb09fa4f240a8830307521dd49ba856b00fe153c3f640bb80d207a40ec81e1046e006422c86130ed500561218247002a058c08d837e802b0924121824703d207640f080bb002a008408d814b07fa01e442193750e160f941f08a6d0c4a04a205dc24300d2091c0f481d903122bdc05d8053046e054c25a835520e60e8431b82a286ab07a4123824315ee014c145807903b2088442183551746003412f809306ea04cc5848f5886ab19bc3ae4189a0ae30c427583a108c62d840068a76817707840ec84fd02a2090c034824703d2088403c80bb20e60ea41d0861126ea4adc91992a106aa0dec38583e5031102ee03c8af701fa02ec39f437f82c6415c3fb437180d60a2a0dcc1b3037207c21afc041186500f601f803d1a5d0d6625a8788869f26b4485899d146226aa19fc33f0ef90d061db83410b110b5616a82d700b90d2642c850a85db0b44176433b88a217643c493df09624ad41be85b5009d0cc614c8b45052e04da135c37b272217c438d902e81ff0d2413540799bce0d3c12183311b0a03fc19d8d1f1c0a01e4705840b1c12024431586930d0e03cc01d87e51ba903fe7028e0d0662361403c8e0b07ce0f7468f80ff1c0d0cc61988e0480f338141a7822b0676347c6c280f50486375403c8c110a6e01721a7caf91b8d0cc61158330868f1d1c297433b9c0a011c198d1f71b8d01e61278d1f048637546f380790662383203cc0570456361401780f300f21a1477c86d10676377c940885300a61d1a19dd24d04e24eba198c24f1a3e090c6ea80571bce38145bf90930e4e1a3c03c80f3045636120c2c20b03090cbe07c86c685830b5c160432ba0820f6211dc23b08590c660fa832127e50bee111910c85f3009c12940d981b2035c1e742f584064802152c47d0ade259a151c0fb16dd000e001893284ef3acc8fb8fec8497121423f87f30825089623785b4837f04ac3874191928624cc001893e824b00cc69141198b161682085c2cf0ded0406373924a814b4c9c0528d8f1a663a6c7598ea501ff03cc98a40a5a3ee35e47f68bc10fba3f62040c0810b3a08942f1852e8103114c125808b011a426407f859d2006153422980a5010208440eb800d020e0cec080847507c218e4a2281072132003420980930fd60d4c0df4101811a426404081d708a61674801854d014a02344588353265d03fe052808d0c39029604081d7011a1674112860f0c12088c1a9884f065d0206046859d023202043078609044604041a782f9143e15f41db40818b3a02340528b330efa0bdc2f381f1068e020400680a502462ccc17b81f1262230c4085859d0efa06441ee881b07ca0492052d3a10b3a078c04680a521920ac400a8aef24be003404980d90232426407f915f037f06fc5ca813306be0a6a0dfc1cd0e7e2772052c59d0232023484c8899064e0294061841a8233153406b85ee814b0bdc112858f116a0292080c22510ae036418c408d84ee2fac13b808d06de4cba046c00d011a16749c786110c2a182c1129255023208ac15281bf0dde03ec42b82a304a641d417f810108250a8e0df82f702020caa08cc00d06ea0a8c92a82770c2a089417a918d023221dc2e38a0911890466112859d0c2a046217ac08d0c2a167411281bf023303ec4258857023106fe17c830104a502360df861501160a9413b932f17d6003430582a31496023423f841b08061c6c89e908a837f18540458277054a2fac0df841a84ef0bd413b859d271e089417d833110ba0402198c27705f608ac19880fb05f20c040c043318c22182c30a859d044a215c41f864706571754209427784ee0bee1958615083909de195921506de0dc417d900d0c2218541ab80ad054a4f0418883270946024c5e281331c16379c7068583154e09dc53f432b88a60bd630a82a511cd0afe1fd8b4e81cb25b418f80e4854b0afc15242e985d2395479e80330f450ba601a91f708cd0a9600682a5255e494c1748412837f18441128301037d0ba611280430b3a0abc30882e9060208dc2ab85da85d30cf4308859d044a1f44470852f0f1a0fec83a42bf8b3a003415292af055e494c1b7833d04564e3c112840d118a03ec425885708a20afc1748424857f456c15f42e985ee0afe10a8504854b00342ce92af056106d68fb8e608133222c6ec406b84de0cac41f400d801a01ac30a838b00d61ee484d82bf054a026400d831a81330ba415f800d00d618543dc909b22e6200420884cd013206d2174c00d00d618543dc805b05d2036c06f865310010ba615f82a5001a1ee402d884b05150afe3dc800d00d6185480482e9057e426c17a831b8f4210e217ac05b11820c9a174c00d0b66003403586090c1e0edc3dc805b109d0afe006806b057e167442942bf80d6003430a86090c1e1ee402d8a8f057e212c1db42bf8b2e214a152c00d00d61ee402d8c6b0aa2429c2ce852e85332c544e884a709562c62142cf111cc20b0c6fa400180021b0a02ac00100a90a0600086bc8427000459541c5800247f2075c00101d506ee00087868257000434040fb8c22182c1db406b825600342d987b92136)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc40274013802206641d480490026052c0268045009228dc9ba80a480270124473401180220114026819904a608fc06b822d07520124009866b034a4ad494087e72166021c3f0825b256e02ea0d2c049008a01340cc81ac80270044022804d0332094c11f80530092004c83983a303b6069414540bb862a02ea0d2c1a5035b0c541a641a591f24a120ccc1992292003a0ccd149064a17a400d818b086e18f20c5c4bf01b64fbc0018179852a26740b2c6e9149105160f193110f41044e1fc896681ff083c83c913b14da46ac9a288e10c6e0c2427e40db9542077c5534099954225044d68a6501f228fa04ac179126501d621b94070fc1006606b8053064e03f411b84d50b8e036c14483b70ab203fa007c019061e035c12388af0fc202640078855222216bc2108073a6ae26b2007c0190132216406b8247115e1f84029828d01be0a2405081db03c6032c478830f14de0c940b78113135e21bc4398aa712862a3453382010ae20e0c0a08145039205949ee8b0104ea1ddc049807500e60fb4097874102564b5404a8801108a003c40e9135153905164d7820104aa128c9ba85d710ea156412f8a75028a17741b0829f01260cdc97b8709153a1dfc8ee41138f16242c4cf820515ca22844d084a326ea097c325409981ae006412388af0fc2014c14488f114de2a94550886310ce24fc5448af3154615c41928a6302ae26ac1c1825f022614bc54984b50bad0066029824705120a3405088af00320c3c06b8a6f0fc2006c57980992222062c20d90c524c2156c818852e831700341c3809302ee49bc0cc84b50316269a0ccc485049616ac1ee84211036269a04cc3270033091c3358053003202646878289051a435c0f6409981ae006a00cc66b00a6147c04c8615074e076c00c4099813229bc064cba30bc6429204cc0530cd6147c192800d0be6035c537826f06ae0dbc07d8247049a094429785c9051219dc13090d50a86121c12a90fb0126106c20980ad02ee0f740648099026626ac4d081d11351026604c87a324ca372a0a7c1331789051e69b91f71af5040e5a4894281af014c2ba8caf01ae09148d9832681af014c06b910d05f6040c2d984531111040e0298caf0aea090c17d808b01ae007c188834d25f208e40738a6f08a6030c01588c7028e0f844c340d7a3a2014c2ba83270116035c02985750dda32bc11c910d05f629bc22b845323564c5c08392f9018600ac081810707c20074613812111ad040e11c80c3005602449ba84690486053c919837d0925035e0458199135e16ec4d689b10cae014c6578239045a443406b857514de040c05681a520f210dc18a8ae5134206b4049836b08ae22a44d541ad841e08241c488d8834b26c408180ad033226bc2dd8053221a09546578239045a035c2ba8a6f0622268c0d28209262e269c21b91db0dfe1dfc22b89ab26ea081c1a441a5934626c404983690d2a1ea438987170e1e1bf435b870323b60bcc8bf89a7039e26840d684e10cfa26a2081c0d700a615d40e38103261e041c18889a30422024c21b81ef13550666029857514ce474404580530aea267c91e8a5b14ca1974657823901ae29bc22b819914be1ecc0d280928333014c2ba845714c6267c52d81ff247a06642dc817f086e4c5c9e68b1e834b014c2ba8a6300a615d432281998956115c531418b80a629ec54a836505260a5c527893b0aea32bc1738a5e8313198432e8a7e80ff093403f417994b60a5c532416b826605042dd829f281e1ac20a9c16b143505460ed8ffa824f062c37040f5839a093c07a8f4902a637bc6a5815b1e6e05440934153a31a0732093ce5b1e6e14ec6a58c8d0e4e1b3c5de40f587d2352c07a8f4d08f637bc0938f1d02b2073479b815184860542093c24d039903d60a985ab024e03d46f7412787d2396c1688f1d0b56164c4bc822f024d054e2d580f5231a37ba0a8d1e91d85049e083801b0839023604692ba81eb3d3407a824d034903d61698f1c8167147c171400f870605e41dc800f0b7e14f48b440ab859a0b2c02e4091931202441278d6281232624115898901223eac7cf8daf01ea049c7da821f04863b3c60882311e3e14dc68680531f6e4a042a883468123049c7da8daf005e01c45e78f1f0486102c7d98fa90156024404980b3001a1a44940856b1df23bd46868258824f157c0938fa702970f7420e412780b201c45e791b11f3d02ae0d0807fa31a01e200ec0790486092400e803d1ca234ac73a807f07c20f9473b88c700b203e45f7407f8486007473a82491a56394403c8e7f00fe0f743f788c680ff066473a8d2b00f200f473b91e7246d007600e91f700fe08fc03c822105863d6c2ce81270a5e4aec90a85e1011a02aa03fc249048601fc4c383e5118e20c40a380f90fa9051e1368d5d1cea3e5c2d1863082470aa4328411b931201e40cc815b23ee357203fc24307c212040b14069936e0ea4263401580d207640f4801502460bfc0a9824704860784124879d055e01fc2f583dd14da2ac409182af0b4a0aac599811b20ae134414580531685046e027835309d60d3203fc3e103b207a409193ad055d00561248243048e07a40ec81e1002a040c03f811b07ca0d345c692b70de216c41d08351001a24dc5748b60823701fc0ec824903d2005412182470236040c1a692b70de20cec1d0800d0c9e) (ReplayFast.packedGroup 6 0x475c17785b50e69021e8b08aa680eb021c03a8a7e810f00a45508aa70cbe26b400c8a9500160c8c7af87130f62506203ac02915422a9c32f8019152a26b425382012136024c09983211b3900a6553845100521f1453f4029a2a62aa432a8019152a26b425481430016045c19185ab071a12e45424019935a00a403a843700321f841e992fd096a126c41d407580522a84553800b0d6a29fc0f6802915422a9c110817e80331ee400c4029823a0066553802900322aa404988bd01da2a6a014caa101260064554922f154d00661ac809302660064110802900ea12d455088850c0a2a6c26f8629036e459a03acaa1026607d42e38a65154e18a444287bd02d607ba014c22106b2024c03a8357110a12d4048802900364662014c22106b22a8400c866b012601d41ab84b5154e04cc43586051536137c014813f0bae065a03acaa1026601d421b8099153618a40f3407580ea021a04cc4650922036a043c00b01e901d64a08aa110d601d43f08a53107a12d40668a9b277a137c0ba828114c900661ac8aa1012604cc53f831d040e02dc26f8a9b0bca19f42328375154e135c90f829b269e075c0f181c907f218ec21b81050fc1002e0058aa10132035c19280eb152a021c334801908024f22043c099010e024c0758a95135a2a9c0058aa1155222f48e18a9a823b12dc9ef40eb8132035c1928a7f135a07fc55385b90952050206bcaa700162a841d48a7f01ae4f240e681ff01d6047454a85b9028308f443f8162823b2a9c0058aa1075229fc18f80eb096e0242075c00b15420ea406b93c9039a2a9c25481af1529035e5538099155e2a5406b84a91359035e04c823700a60a340f4830500162a841d48a7f01ae250410191c90c7e16dc3608257154e0c7c43f8aa922e6081c92a82f50b56186a04cc00b1542026484f811c8133002c55080eb22e6024c04c830f14ca050453f836f135a2a9c53986a702d625042518c9482830e3c08e40eb81d60476193809881d72aa4532800b154212c484f84a3135a2a9c19c8ae526a102664d68a650282002c55083a914fe0c5c0438093070602644a084b9012203ac54a84a9154d03ae0fc835901da0bc45548a9b15161ea40ba80cf037d02660058c791541021e005820d1541002e4d6800b14fe0c7408e400b810e002c049800d155221ac860820b00c22a9c1ab836d0c6e18d43138a7309ba2b9454d8a6527221c6c5d392e922c600aa043c00b0126003455484ff10d60c3c08e8a7f064a2a9c06d85af086e0ecc04c400b83f6002c4a089ad010e0c3c08e8a7f154e0c9432f84ab01162994013813316d9021e0058941135a021c553862f003e0d5c9b28aa8801726b427f8885010e06ec26f8a9b10d6138c55480530aaa002c54a81430266073c0fd8aa70c520c8491d80eb03df16ac3198a72839f06ec26f8a9b09c62aa407384ff00a60d5c0e78a7f154e0884a1581ef18760c942d58098837706ec0e78a7f01ce07ec0ca8aa70c521e643bd8231064a144c532423186ae50ac1b58aa884430c8455341cf872204720ddc1bb039e039c0ca8aa70f321de483e8cb68377039c0ca8aa70f321dec3548318810f29fc043811d89fe02dc1c782390126137c54d824b01ae08c40078221023a02440dd81a323c611dc03c424b816e0e3c11c809309c62aa426f8a9b10d64f240458453147246ac836852e8473003455484dd15360bbc8b8886b0a5d05fe4d684ff22b205fc9a98090846310dc89287e082c7058c04940b7816e088627f8884816f4d1c05b931c83770e3c5118a73001a0d745544163801a2aa205bd347001a081a05ac163016a0b4405b40ab815629120dbc357213106c63d881ba82fb091c47141378cd6134a05fc373075d027612385a880a302fc02881bd036e06c433681f30ca50146122840d044209540288325037a12c40f981b7074e104431a8639026e02740be88110ca505f604e81bd036220dc9f18268829305f49ba413783e615749ba88ed0a5d014612a8259064e02fc1188245086e08840de81f3036206dc02480ad061e01440a4824b146e07c45a281370532032c11c425984424f7a12ad18d04424c9c1188245086e08849ef824b801e1334192818a848b06f40f9824b04a20912125c0bf00a1091611083ea847319943e44231837a06c48f54221818a017a10fc4a5238e345c2a5404b80964aec30c421b8a4a17242ab4211805608e443e4209867e0aba103c3650125010601a80411a5107be84f81ed864a036a0f2c2c1200d01ce0e6807281a30dac06840b38c1e02ca0eac21b03a902ae055850683bf02ac51641d18b8611c2092c0410249008601083c4839b035c9e341c980920792076c4b301d9071e1f2889c835b065431141a58c2a01920cec64709310666176895281fb083c19940bb88520c041a040b785760b4c6e240b580ba02dc15c8162814b0ddc0068374810f0c7418f89f2808b0a441768b6b1cc5004e0f4827e802300442f493c9009a0114009823701fa094c0ed8843001d004e00885e9222201cc09d80930d2a0134022812f064e0254129822d0dae1f04251801315e5005e00793c880270114026801100920cec05a40118332014c0088013010e0ea400b819d0276024c022804d256e094c11b8049025e15ac1bd916b0a9e12fc3b982190d7216bc3f18321223e26a2043c62f2856)) (q (ReplayFast.packedGroup 6 0x74a035c0070b6a1664037837d073e165c1db8053004612c4128824d00d603d41f587e107a60fd2035c0070b6a1664037837d073e165c1db8053004612c412683dd0179001e123824d011a01bc00d80230c161e242d9806b01f6001c05f90d50826106c1ee8453255e03042e492bd064a045a060c4870b8e0c9c1b78101240e09bc06080cb27da38c41618eba8197395c1618f068183177c6e940bf8046001c23f806b01f616cc3c486110c1617cc128824d00de006c05f85c7092a0c9c36f8101012d02fe2e4832506ea25c436d8472800f01ac07d85b300461e241238251049a023403785ab08f223a400385c9064a0bf41ba80bf10160fd40e48144817f006c05f848d113223f499b400791d216dc3c485f30036171c193836f000e02fc3a28caf266d001e19388e9025e0d5c00d830f0032025c08080fd08a6509c53691ab0196104c8c384090a86001c0a38583212202768fb8d30800f027400382770f0200d40f5409d818219742e787af0de60b7c0d4815f0139030654e8a750c02299a04ec65d0956173c59d8a6304261eda04bd327186e0ba42a1887512fa21a2035c5b300461e242f98251049a006c0358053012e11e41fa8c37033a150c174409780a6008c3c4824d07ea0934029810f011a091c32385b300d627a400d82850be6312c193839d012e2e8c2a19264812f14a402d8279219615f407d406f80de0274006839f0eba014c1268023096216d400d809700a2052c05ed3ad07e9025e00685b50b36025a04ec00d0b6a166c011847f00de003404685b50d3a166400d8051001a0ebc982406f83e601bc123800d0c9202f4805406f801a16d42cd83250416467404b8afb00dd025e011847e80df082c1d38637048e09341288023096207cc09d80510386402c804930f012e0d2c0c1801902920f5403787bf013902f6028936e813b3dfc7e382bd1d51008e1f28135004608ac20e402388f6008c02d83e107ca027405e859d0b1a4bf41f48475026a030444b80dd0866014c14180d5048e043c4f4828523ee0ef42998e311cae390438e854703a903561ad83150ff5030625c80c1048e0c3c011805b07c20f9404e80bd0b2e167413e8475094616ac049834f0432035425f911901e9035609985d30f6a1aac18c813f26b20c344ab40c18972008c02d83e107ca027405e859d04fa128c049834f025204cc06a9118817b0afc297409d817a008c09a83e509720304335805b0bc22e0c251847b096a2e8c20e8413214a0ffc10d80ad04560d5c19280eb013a2772075c96d0e7a048c09980d5864201e2060c05b0b6a4aec919847b083a104c115809f0812030434e9391054e1cf44b78103024502f625c80bd07ca008c3f080eb01aa264c46340ff813e50fa075c243160a03d206ac01701e902f61f2847507c204d405e40c3819e15c48099130807b00f46e540bd8826107414187ea813b053c049402381d602742d98023026a007c06a80bd07ca107411580c301fe466497483450212264c5b040ff811602348d5880a81d711ec04583e5116503561f28888817b1e9c23a8023013a007c188847b00f2457c25180931252068c0d080eb06ea478c0a7409d8046022c2da86f1257614b41f284fb0826107407f837d013e08ac061836706b603aa011c08100360f94011841d018602f406a919903e6426404e40d580360f94011841d017a030c20981f30102022c2da92330b2e02748d594270181008e1f2801b07c2022c20e824708f629b48d580c3017a03540118279044a00aa011c3e1048e022c1f28a6d01aa006c20e80bd018603148d5847b0826020423a85b3204a04b486a802b1016509c011408181024aea0b5cd7702b238720b1c13300f1050e0128d3e80ff1f5409a8d650286024403f82431a76350c00585831ac20f742288d5d1abe4dd429990df090e4a6a0a1c1351aca0f946b08d430283160c005411d840a144208bd11f226a0dd2001c0031285045608485e706cd040e1b581dc8203003c0058093064a4fbc081843f0315022600d80890de2121408a83a1231a02240329337020209242128a16822b0454080820b05d602243784115826a1212044c00d15fe040404484f8820b0c84048410180ca041408083eb026a276c58192b52502013c20a8169090a261c8c6822f037a012436c8c1304a6494c195921c820304148cd8065020204d40274101820a102c95a8169231a094c09a83dd08fa045c0eb81db0416040422c8a37022a08fa08bc1050816463409a847d07ba4ad48398637022e07840f181b3271e071c184845904d6259a08bc1690202127c51b81e908b21e72082c169096215a457f866b20e60764297800d090a13e461a85d700220fd2075c31116c1036e1f4833a81af10cc2068434816f07fc5fe8bb8813314942a78b4e810f15c43318b0080eb09140bb401b8036019603292b700e901960f9806500ea1bc40409099064e019404584530ad224140be407580ca022c013406580ea019403a808703e61d2a043c1a500eb114c03a808722f60dea043c0751606022c9ed82fb117e114c40782232356041c06280c306fa083c0e988490f3901d6045845300ea46ac2fa40758ad648cc229880f256a0cb2014c569233100660438075155200a45508aa70cbe006454a89ad094e080491785af0ba2024c91d821f0f6a04bc26e875f1536) (ReplayFast.packedGroup 6 0x1bc400d87d2817702ec0e181c787ca03d20e1c6f1017610dc08981bb029b0f84010411380363c9479f8eeb1b421c1c393868f0d9e08a4731918d008e01746a883b10d1102ee37892b50036022433780bb01ea0534792811301c9053607a86f1256a06ec089c02107a6044c20a40bb8de2006c5818485231a02ec2124021804215aa062d403040a1dec35481c3038e0314530814d14d1071e54e814d1555070e4d8814d1351037e44c80de824f2d0409341b18caa16e425481b10ba104a6008914c81ff0f8c0e18007049e04a401481c3000e093c094802302f6001c09480f500464aec0468fcb01fe140a0e1c3e9090906d62518147034a006428a81af095604969b580fc807b0d7c092803c819706d479e401f803e032a0c8c01f032106fe00f897e81b3007c06c4003803e000a07fc01f0661012e00f804a8133007c07f402180420262033c01f00cd005e00f80168377007c5aa41b7803e0a1a0d9c021042106be00f93ee835b007c57940e5803e03920d2c01f097d025600f80948317007c0c541a3804220f20d0c01f10a9067600f834e832f007c582418f803e0b920c6c01f070d0626010818c80bf007c02f406d804201b2027c01f009d060e00f825c82ff007c3b9417d803e25520bcc01f255d05de0108ba282d7007c0d64169804222b20afc0210edd054601088c0829f007c647414b803e12220a4c01f0fc1051e00f93c8828b008443d40438042010a0a1c01f222104f600f89648277007c19a412f803e4cd2096c01f266d048e01086dc8213007c10a4107803e245a015c0210055040e00f89448203007c49f40fd803e242a07dc01f128503ae00f893481cf008429740e1803e252206ac01f123d022e00f89308107007c4a74075803e252a032c01f128d018e00f894c80b7007c49d4027803e2612010c05b003f009c07087a70106022c2298065041e007c9a2810702d245d406a807500c618dc3b4802106f503863178065932601943d38019010603848fb8e830b061fea070c09b0105032e25f85af0ee501a66b4806923ee34b2034c0cb07ca46341268d5b0536038406583dd1ad604d46b9824d1ade35141218d3d08a635a45f0853307821c7439486d100d1032e065800b1a89032e0658d6d1a8a160c6b9813501cd032e065918d1a59039e00d8d5b053603861698d74819747dc6b440a1875a421204ec8991015026e7d181411e2d020e04180278116009a041c09b01060384229809d02c21e04229809d00ca026c00280e700460f847fb91f724860164751409b80ca020c229800501c2039c121809d02c2028492191b11fee008c7fa408388a603d4070808b08a607340838a6d041e18bc9a28083013618dc115807501960c2404687c281c3114c04581070456114c73d80e10a6a14e47d781351f61038604584531ac239ec01990010d9a1c942298c8d00090276229800501161e9c04e40dfa23e1884133870c81bb2a3425589a481b3016c0c7913524a501a682c9241090e09bc03440bb851e1f4c022811f0175032e00880e0818b229c9ec40a180ae27bc1f08edc813f26cc0998a0a804f001c01340979aca35740a18d10810319940c48a8080ef01dc004862a80eb46ac83b879c800b00141218e99012e3f9429a80751df6091c7cd82491aee0204364878f0ace17cc0508fe3083a104c2fc85ff013e3f9c7dd802317122dba050c00504863a6404b8fe50a6a091c7cd82491aee0204364878f00ea3bec2b3913b018a024c7f185f909c63f9c0118fe10bb205844d54097800a090c74c82471f3604d41688fe680eb01d404b8075116102065de82d10a6a3f9c09a8fe480eb001411b8247062a3e6a002c0f500a6032c74c80d5000a0a2414681db03d2037c05080810036001c7f3841d00ea0b6c70e40819d3203d47cd82cf1c3a004404082b71ee1001607a80cb01aa4f2406c8253075203740118fe107c6001440d937481bb03d406580d501b2094c7cd8fe701ba172c25f40dd87d23f8206cc0f5019603549e483250f8a062a06ac08b05f2001c12940cb849e036411580cb1b6e105c7f2856b001a024c7f181a101a903666bb8ed501ea014c77d828904e208ac07a8db7227604f2065c24f1aee090c1158db7019603568c68e1c819704bc07a80f3015a01c408380cb1f3605ac48540cb81ea03cc76a8057049a3a6429a87ce81930c940b740c18a1a054428740bf819a0a5444840bd963a0b4c15d8de4812f44ac4794081823e1f5c2e6875a800b00649f784bf000a10fc0bc406f80a230c2035c7d3045e0112014c08d28564aea003c02908a200a40118007048e427c0f9850f0a1a07643348648805300a4003806f0036008c1268019264e012c040806b0b063acc7c382bd1fa101ae037802300520934993804b08a61e02025c00f02024f22014c04b048e09341938251000e07cc011806b017a48cc01480970102185c8b540bd848e001c0f9852f174616642ce8b290c91025e00d8525246617cc3c48017012d01ae025824d064e001c037801b00460424585800b0cf2160c60583dd08a224b2025c00700de008c258806b0b6a166c2cb8251049a02f49d6849d07ba29b405f88e9009502fe9d683dd0962006c0e8841d0092012e080804a817b008c258937480d7001c0f9801b0191001e037800704f216d4919837d0b2e0e7c035845301b2))) (q (q (ReplayFast.packedGroup 6 0x47dc741402b875600aa024d35b036901061f28040808f001c0094045812201e423d80128077137c1cc40258032022c21f8a5080130024049836b004a0a3c049836b0032004c1b38103213e2a9421f80c8804b0094025909f034204542604025906600440ef4009801a00242178053004a43047fe81df028e29dc08f8011005b1a0c0d94025801210bc0068003213e431c53b40038032003c00b81af064a000c21f818a80130034004817f0342427c00790c080130a3c1878619006200340ca8139185214c416b81e51b12002472e84770836395420e8bf5004a10dc72090c5089a21845e640098946362401881951caa11f420d83bf007600940b8926520b6193438e8e41001214741708e310da2226413782348027454c00f8013090611f402f88e68027011c009812120ae00b2009c047001a004c022822b02f21f4c05a806b0b4e4d52009c013001a22e4845804b006e04c2022c02d090a12d4016801f083610749688013001a422c05a803700d6111433581370ade1aca016c01f083a4b44009800d08ee00b4024908b054a19ac8c6806b0089012623b800d07ba04a40bd8c35008900b6024800d009600b2024c013008e11dc00f92d1083a106c0248967054a19ac052804d014e4984465404d803e132a016c01b0996004c023801b25a2107420d8477009200340168a3711d204dc193402d8036003424b83d7005a02940c9839d012e04da016d261006217cca108da70312150c016804d24ca1422024c121001a422c81a867f0c9a169c0bd836f0512109c08480670411011e009861f0036007c010804f0cd21afc024918d0905004e2f2801311a6007c30f4013801a0154023801b003e00841d4847700d6004a023c05508ca1964413866b00ba005c009804701010176413866b00aa003402e806b80e6024c4c9812902c50176413866b014a0ca432c805508ca11b40068013008e11dc85a806b00b90206052832908ee04b402ed37513c101562f291e309ae02940eb866b20e6006c413404780264634023828f0036187a023c5e5008e136408b88510cd6209a023c013231a48b4054804506e6006c23284770cb24dd415040138bca003402a805d008e209c30f92d121ae19ac08b80b30686004a02ec1310c3248b40934055808e015401b89e280ab187c413866b014a478c02e88c320b60b840188531090a0eec38e86d1006e054c11983e115d5004e02e80bd10160274193824100260a3201bc24f012a0a741268a21045602cc040803700ba157c051838100aa0b4c6f58d1d1b0602846ee405580fe01e478b8d951dc2015422040a3a0f60b4c6f58d830ce63772050c3bf0e421e3c39386990e3a3be4298879325164834908856701e224e204ac05d049a02f202ecc29049e354479f805d049a090c7928ec702b2015c02382b50061020602380308083010402f841c80fb08b40a380730016050c04082370f960252018c031231a032a018c031049a39840038f5705b637d2018c0b701423d3c6fa80b91a9e3c8c0ac803101461c9c347923700fa3d0c1ed822b0231028605c8d4f1bea3c8c01880bb1d8a300c3478727014102ee6fa8f23059e090c73040b99bea09441278f23059e398205bce611bea0b3c79140a39e7a37d481d80231ead028622f8f3c8137414c2934097814607c2028c051036d019e051806680db01fc1f3800500da026a047c2db00f101fe6ae807f008e359203fc07f231a070203fc07f0faa01e40508069012e023c1638d5301670cf4156826504e60292050c2d900f1025e11587d4811f023c03fc07f1acd023e0598d3f1aba34443c9808f0a8e087401d85330abe0efc5d78673012e415438e872103ee05cc77c878f017206ac98185670d5e0a5406685730cae24e437281c50b22066c29f80a08167344469f808f0a8e357481d8baf20aa1c7477c84bd260502ae25a809081130c8c05b4087888a16f203fc00700fd01b606d801e80b305f42d7813a809f006c055918d0fed01263ec919f033e186a023c021008312e400f40218676007e0238021003e17cc00d8569026a411402483e107ca03d4073858d07d2010478b88311e32350c02f80592172490a020d045009e01041de87270e461a3c3cb91f71a52395c7319273246d013e72a82d11e7d012600f85690036011c010847d01de0112023c01f00a615a40238089028e05dc23e884d009d011e00f85690036014c01084b503020f94059804f0c2618343ba81690b9206443b3805f07d20c545c64021826a007c027918d1172184c01080530ece18341db81510b91008601080f5231a25da010d18d0456007c2b48437026a006c24180e70486169c2cf8307163a060c31985fb017a044a00fd28100420124044801f088a053200fc021001601b40d2801f0642049200fc0212502012400d855f029201b40d2817f001606bc303809300c218d400f86f10112013c1ab84a303963ec4023840b226a06fa036c02102921bc494080490112013c1ab84a30016014c00d855f0d820a241458315032205bc11681e303b641cc31a80470b5e2a3455180870a460312023c01b0fc608ac0238db08093006c0a18147035a1b04859809502921ba4039402180424a0405d40218de2006c20880f50386017c0248089004206ec0728f248043261c2078411256a00841e9806d12ce190406c41c38456) (ReplayFast.packedGroup 6 0xe4113800d2182051c95d828e80ab00e4113805500521f6414780111065015601c8147044e1fec1648b068073015401c905b201a010423e403980aa00fc1138065007208dc12982f7111a06e201cc03f00aa01940de86eb001a06540208021044e0164003832508d640043658797013a051c92c8c0123ee30a40338ee50072366202cc05500ca010402c8055037a00340ca8041004249640a38993088101960328325008e0df2032c055044e4a2400887fb05a202346144055811a089c02a895d0132000a02ad1f7044e042c0479320807f019401f806d000e47dc02a406d807e01941138b46807f01b4020811f00420f9c042803e80db0194021806d00e2001c024406d80ea047c8fb807500f601bc032807100da23ac051407b80ea0104010806500e2089c00491f71f860b44128806c80eb0194035d1f7009d019612891f707d201940388049056e01ac0108f7707ce0504002406ba3ee3c12032c065023e415c1f4802107ce1072032c25100e20124046810a80c7043c1e089e280b30db492f8b2e80ab01c403682c9056e3d92027c2270991010e16480808077014c021402f887e500c3bf804c805700048a4800b01fa00644d5843f0cc60a5400f800d012600ec4d481a3012e2692000d149003e002c07e8019135626c43ff8803135e02a401780930416123c26e89a900021a6c177818701be458c37d82b113422b944cf8325047601ac015402f852a138c0278363005d013e21f8663052a03341c284e3230a00bc05f811d0eee05cc05880af00fa1b8a017c573019a161405f92d7212a158401787770dca066c13d805721764dcc03d400b809e452400540258122056c024400b949a0e3c012800b0d76015410684ac80ab002c1c78089004a1aec8a9817d00324d8c8d187130f62085c02c82970cca05ac032400b81120c7400c8b7d0e261ec4005804f22a6015406a8a13142a085c50782f122f2283202ac20d009f0094528400b80aa02240128075003e04cc18e801916fa1c5c3a4866500162b5c0ba81a7015a106c26583ed152e2b12005c05500c6002c0448025063a00640ff81a3009e1a2c562406381120094045823d159e17cc45e8ad70cfa1194248899480ab022418e801916fa1c5c35b915300aa018c57380d115b646d48bc8ac880ab454c044831d003208f402a808315aa0bc48bc8aca80ab022411e88bd00ca022418e801916fa1c4c3d881ff0cca114420c805481130064332838f011206344c684db01fa4f1c4df8025177226ec38891530f4a27042d78603137211448da84191369022e0128ade809f01d400f8019087a013c562400b80162b82044c025041a26ea012c0250015019603280ed01c1015602a8ac3136a03b419194191581015614b91b5137212e417880c1159a0f0c044402580aa136c0128a5480ab0154059808b14aa197c01289b309564dfc374877b0eee2ab43548741001a282c04f8319091604fc55c85c715764d3425a8ab7144e28da02ac055001a284c1c7813b137e2b8c33380b30116454c00f813306ca079c0538adb03462b2202ac00d011602cc05a89bd071e4f1c8a9801f131a136c1b280550f8e02ac46d84df014e18dc31f86470b8626e44da815f228e435489940b58cce12ac9bf832309da1e0c006871902da2842059c08b087e0062055d1532316440425188db0c0a02ac26f8a1309562632055cadb095626e2052c01f014a12d4302817721ad02961ff9132810f04cc19080a4804b0094005c00b14ad009627f899d09560c84006809302660294192802502c9002e0458a55001602ac05a89bd15760c8c13184ab0d6a2d9c56880b309ba021c56c40ab803210fc2d7899d09560c841c986e9149e292419280aa8017002c05ac0b70ef61ec405a40b7887e4dfc4ce40b592ea13fc2d785d306420672059c43f08762b1a054c205040203f2053d0cd164e1c5c0568749080a106a052c091008201e201bc0370fa5028e1688fc281430adc6aa409d828e00c204cd153041a45241be409781864424350407d81d204ac0aa81110b81003e1f28993001e090c1f0807d029e02640cb854880fb454c00f841c801f454c1f484a3001e0f941298019003e01f41a680f512b610fc09e400f87ca06dc00c915307c2008c4e48149001e04bc3e940958a5606645cf4081859e0a6a035c0c701a5019e2d785ad251d017e02881b7025a4302007c57b01c6035a000c7c500be2e5400f801901fa003407a89ab1362269414a86630ae22674139800f135e0c544cf85af1f5a3ebc64e85bb0bee000202fc7c5003203f44d5843f01ea0a544ce80e3108e22bc85981850296218202ec187230e07648b1812280ab0c7c276404f888a25a2026c2950ae64482025c3e5118d0126013807e80870a340a3403f8826010c20e402780e201b48fb824f004e362c728807100da012c03c803f07d20084741853307821c843c7871d0e5202441f383e3049203fc73b8e330092160c41a83cd1496159473c841f209e4a9a013c24f1ca201c4036804b00f200fc1f480211d0614cc1e0871f0e9a1c7436883e707c6092407f8e771c66160c07b8233004e041c3168442809701c403691f707ce093c73d807100da012c29983bb0e421e3c38e8729010a0fa4048824f1ca2160c2a290471cf2390c05483e3049205143c8404b87d201c4036824f0042)) (q (ReplayFast.packedGroup 5 0x2e3200dc0050032005c021801b087e0c54025401b8032007c4d58a6306261fec01985830095005e00c8295004500562558104801f00145518aa5010e226c0494005800a003c00b82470076076c421400f801e0084002805300e6264c0088027231a094c1a68015036e013c321400f800a006c002805300e60f841f2800f0972264c0a1803f034206b42d781490841006e25c8016800b00dc1268007048e094401c8c29208a009461b805700364c04921871d00b21b44028800501ea0c9c17083dd0466279200dc24d000e006c02083e1007900de0118021132601243fd8243231a004403140238082008a007c00d001d008e011803680c700c478b8ebd0a662e4201ec03d08d600e40128aeb0782150438e86d1064e0b8404d4059807a4e6461b8063004a279c393805702b648fa002c005124100ae137802a800309bc0004055800a438a005c3710015014e1378146809f2234005404384e6002a01fd14b001500e60028e5480670014741402d800a3992012c0051c61007600282dc8023009403c4009800a01fc73b83b51ce9001600e800523ee002415e8926801300247b282c91eb5001600e802d026a0044027818f23ee013c004803f00660014050807e806700247d182b71eed00160218033004600e429a90010d8a404402982b71de6151c1858005081a3e847cc9217097611e47ce4053806614d480086cd0d1a00247ad8161183e0cbc7b783dd0009013e0118053056e47dc01f86eb001200e40218d551eee3694986804f0d99014e01f82270699013e34b868d1eb636940b080f300ed010e0048f05056e3c5a01cc0090f35004600e91f7002200243a18f5a805b002411391f7012900760048227003a001c5a3401d8036001c016801d007100b6004803f099d007600d8227000e11ac01990010d9a1c943cf802d003a001c00d80090082089c5ad850908d600cc80086cd0ea220a402185871fb60f7400285832539010e01990010d921e3c3628ef9031e03e4002840d0eaa15943d182950bf23f7c0868efe807347dc0048b50805b001c004803f099e006c003802d083a089c235800923ee00e4079858707ba3f6a01cc00916b100b60048227185d00760048227000e47dc4ec4011856e0b0c03c40098022001c01c82270022006c123801d00a2002408f8064803b089c235803f007a0b54027900100d20a6c366872527950046113803900aa00fc12982370022403457d8043003900463ec828f11ca047c00880530059015602a801b0072089c02c811f000e091c032806f001101968fb801b044e001c235803f00d22c2c768928d00de2f9202cc0550072001c035405580aa) (q (ReplayFast.packedGroup 4 0x2a72003c00113562a94551800d0642024c0098133000e001403c801b0091003e00c80050002128c004830f064a004421f940301921dec3d88017135e267c00782b2802f006400284a300120004008843f0192003404994030ef61aa400180f5040a0c3c02081332732059c1ed82411bda1cc46e94011800a00640048325000226ac5528aa314c607f4006865d012604cc3de800f8b56004a004c019000a00040048663087e500c017877b00861bd40b78315001a50ac1b7804501260d5c00981330b5606a400e4009801e26aa000c001049a007c0018031000e0152000c0050032005c00f8021087e0004021831501224dd4024802301e600248c68005062a00444d7899f0b5e2b944d081850cfa024c50c89a880130064002802700661b54463856307ba017c08d8008804700640488049004e008421f8205003e00c407a87fb0ac63c5c222879f01ba1c9c067868f231a00642b880350122195c0ae8079246e196c2718afc800300640028017004210fc10286570be600bc02693750efe00048c291dd0956024c02e8a9c804300144d58aa306420124008801b80be006c079918d0da9006e8c687fa802f005c12680050032005c001832500824e6400d843f038d006e00289ab02ae04cc0c28092802f001400d824f002e010c18a822b07ca) (ReplayFast.packedGroup 3 0x2452400240018032001400080fd020203ec2558191064a010c1c28573010e00540498041001a4304030818502060d5c31a80eb0c4e17740df81b125ee016a000c019000a007c0008007040a10fc00889af1362003404980130b560de4004830f00060c943d581a9242a269c0528f0f09be26a2004c005000200444d8801f06f2004c2d9866b001e0024839802926ea075c0ec81db208200ac8c383150352002c016822b075d004600c8005000e10fc0008011008e0322008c019000a001c21f8663001e0004004801526ea2aac006866b2856024c83983570266075c0ec81e7230e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29556 : (runProg 6 (evenMask 217) (s29556,get4 s29556 0) p29556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h76 h84 h86 h88 h90 h100 h102 h106 h110 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u116 (R u100 (R u84 Z2683 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2689 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2692 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2693 84) 100) 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29556 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z765 15),(R (R Z5083 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1906 102),Z6192,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3199,Z7106,Z3199,Z3199⟩⟩,⟨⟨(R u84 Z173 84),(R Z4360 u120 120),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1168,(R (R (R Z5371 u22 22) u86 86) u124 124),Z1168,Z1168⟩,⟨(R u106 (R Z2186 u98 98) 106),Z6420,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z3327,(R Z7234 u110 110),Z3327,Z3327⟩⟩,⟨⟨Z394,(R (R Z4723 u120 120) u124 124),Z394,Z394⟩,⟨Z1382,(R Z5685 u124 124),Z1382,Z1382⟩,⟨Z2465,Z6651,Z2465,Z2465⟩,⟨Z3579,(R Z7489 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z645 79),(R Z4899 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6012,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2869,Z6884,Z2869,Z2869⟩,⟨Z3763,Z7617,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4108 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5134,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1978,Z6226,Z1978,Z1978⟩,⟨(R Z3229 u110 110),(R Z7136 u98 98),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u65 Z232 65),Z4490,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1241 26),(R (R (R Z5412 u22 22) u86 86) u120 120),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2241,Z6472,Z2241,Z2241⟩,⟨Z3399,(R Z7256 u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z441 65),Z4755,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1410 26),(R Z5751 u120 120),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2518 49),Z6737,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3635,(R (R Z7508 u88 88) u110 110),Z3635,Z3635⟩⟩,⟨⟨Z689,(R (R (R Z4940 u22 22) u76 76) u86 86),Z689,Z689⟩,⟨(R Z1653 u88 88),(R Z6063 u98 98),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2953 113),(R Z6958 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3831,(R (R Z7648 u98 98) u110 110),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4180 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z998 84),(R Z5188 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6290,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3254 127),(R Z7188 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z284,(R Z4542 u120 120),Z284,Z284⟩,⟨(R u26 Z1295 26),Z5482,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2304,(R Z6539 u98 98),Z2304,Z2304⟩,⟨Z3465,(R Z7311 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4796 u22 22) u86 86) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1480,(R Z5855 u124 124),Z1480,Z1480⟩,⟨(R u49 Z2610 49),(R Z6793 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3680,(R Z7534 u88 88),Z3680,Z3680⟩⟩,⟨⟨(R Z720 u110 110),(R Z4965 u76 76),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6112,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z3042,(R Z7033 u110 110),Z3042,Z3042⟩,⟨Z3875,(R Z7695 u98 98),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4296 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1065,(R (R Z5347 u22 22) u86 86),Z1065,Z1065⟩,⟨(R Z2108 u42 42),(R (R Z6362 u88 88) u98 98),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3271 63),(R Z7213 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4680,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,Z5505,Z1341,Z1341⟩,⟨Z2358,Z6580,Z2358,Z2358⟩,⟨Z3524,(R Z7399 u88 88),Z3524,Z3524⟩⟩,⟨⟨Z585,Z4855,Z585,Z585⟩,⟨(R u26 Z1507 26),Z5968,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2755,Z6822,Z2755,Z2755⟩,⟨Z3725,(R Z7574 u110 110),Z3725,Z3725⟩⟩,⟨⟨(R u79 Z747 79),(R Z5042 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z6156 u110 110),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u127 Z3151 127),Z7071,(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z3992,(R Z7749 u98 98),Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4070 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R (R Z5087 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,Z6199,Z1923,Z1923⟩,⟨Z3208,Z7110,Z3208,Z3208⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z4426,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1177 u88 88),(R (R Z5393 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2191,Z6432,Z2191,Z2191⟩,⟨Z3353,Z7239,Z3353,Z3353⟩⟩,⟨⟨(R Z403 u88 88),(R Z4733 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1390,(R Z5707 u124 124),Z1390,Z1390⟩,⟨Z2478,(R Z6695 u110 110),Z2478,Z2478⟩,⟨Z3595,(R Z7493 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z656 79),(R Z4903 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6026,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2883,(R Z6903 u88 88),Z2883,Z2883⟩,⟨Z3773,Z7626,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4120 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5145 u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2015,Z6232,Z2015,Z2015⟩,⟨(R u63 Z3238 63),Z7153,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4502 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1280,(R (R (R Z5416 u22 22) u86 86) u120 120),Z1280,Z1280⟩,⟨Z2252,Z6488,Z2252,Z2252⟩,⟨Z3434,Z7273,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z450 65),Z4764,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,(R Z5826 u124 124),Z1447,Z1447⟩,⟨(R u113 Z2536 113),(R Z6750 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3642,(R Z7513 u88 88),Z3642,Z3642⟩⟩,⟨⟨Z693,(R (R (R Z4947 u22 22) u76 76) u86 86),Z693,Z693⟩,⟨(R Z1657 u88 88),Z6071,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2961,Z6970,Z2961,Z2961⟩,⟨Z3854,Z7662,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4254 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5314 u22 22) u86 86),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u102 Z2060 102),Z6304,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3258 127),Z7197,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4626,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 Z1299 26),(R Z5486 u124 124),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2314,(R Z6548 u98 98),Z2314,Z2314⟩,⟨Z3491,Z7321,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z550 79),Z4808,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,(R Z5864 u124 124),Z1491,Z1491⟩,⟨(R u49 Z2719 49),(R Z6797 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3686,(R Z7547 u88 88),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4989 u76 76) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1786 u36 36),Z6122,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z3068 u115 115) u124 124),Z7042,(R (R Z3068 u115 115) u124 124),(R (R Z3068 u115 115) u124 124)⟩,⟨Z3881,(R Z7714 u110 110),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4300 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1072 u86 86),(R (R Z5351 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2113 106),(R Z6376 u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3293 127),(R Z7217 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z354,Z4694,Z354,Z354⟩,⟨Z1356,(R Z5596 u124 124),Z1356,Z1356⟩,⟨(R Z2371 u42 42),Z6595,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3545,(R Z7406 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z589,Z4877,Z589,Z589⟩,⟨Z1516,Z5980,Z1516,Z1516⟩,⟨(R u102 Z2787 102),(R Z6829 u98 98),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3735,Z7583,Z3735,Z3735⟩⟩,⟨⟨(R u79 Z751 79),(R Z5047 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6168,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u127 Z3162 127),(R Z7084 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4008,(R Z7754 u98 98),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4078 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z793 79),(R Z5099 u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1966 102),Z6206,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z3216,(R Z7118 u98 98),Z3216,Z3216⟩⟩,⟨⟨(R u1 Z201 1),Z4454,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1190,(R (R Z5403 u22 22) u86 86),Z1190,Z1190⟩,⟨Z2212,Z6448,Z2212,Z2212⟩,⟨Z3372,Z7243,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z408 1),(R Z4743 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1395 26),(R Z5729 u120 120),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2503 u110 110),Z6719,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3615,(R Z7499 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z660 79),(R Z4910 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1617,Z6034,Z1617,Z1617⟩,⟨(R u49 Z2921 49),(R Z6913 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3814,Z7638,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4128 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z5167,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2027,Z6246,Z2027,Z2027⟩,⟨(R u63 Z3244 63),(R Z7174 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z258,(R Z4508 u124 124),Z258,Z258⟩,⟨(R Z1286 u90 90),Z5439,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6496 u98 98),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3452,(R Z7283 u110 110),Z3452,Z3452⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4784 u22 22) u86 86),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1466,(R Z5830 u124 124),Z1466,Z1466⟩,⟨(R u49 Z2546 49),Z6757,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3649,(R Z7520 u88 88),Z3649,Z3649⟩⟩,⟨⟨Z702,(R (R (R Z4951 u22 22) u76 76) u86 86),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6083,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2986 u42 42),Z6981,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3860,Z7672,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4266 u22 22) u86 86),Z88,Z88⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5323 u22 22) u86 86),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6316,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u127 Z3263 127),(R Z7203 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4638 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1303 26),(R Z5496 u120 120),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2339,(R Z6563 u98 98),Z2339,Z2339⟩,⟨Z3498,(R Z7343 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z557 79),Z4827,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,(R Z5870 u120 120),Z1496,Z1496⟩,⟨(R u113 Z2733 113),(R Z6805 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3694,(R Z7560 u88 88),Z3694,Z3694⟩⟩,⟨⟨(R u15 Z732 15),(R Z5006 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1791,(R Z6131 u98 98),Z1791,Z1791⟩,⟨Z3094,Z7052,Z3094,Z3094⟩,⟨Z3885,Z7725,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4306 u22 22) u86 86) u124 124),Z141,Z141⟩,⟨Z1130,(R (R Z5359 u22 22) u86 86),Z1130,Z1130⟩,⟨Z2125,(R Z6400 u88 88),Z2125,Z2125⟩,⟨Z3317,Z7226,Z3317,Z3317⟩⟩,⟨⟨Z364,Z4708,Z364,Z364⟩,⟨Z1364,(R Z5640 u120 120),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6611,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3563,Z7422,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z619 15),Z4889,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1536,(R Z5991 u98 98),Z1536,Z1536⟩,⟨(R u63 Z2814 63),(R Z6835 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3746,(R Z7590 u98 98),Z3746,Z3746⟩⟩,⟨⟨(R u79 Z757 79),(R Z5053 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1893 u38 38),Z6176,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3166 127),(R Z7090 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨Z4034,(R (R Z7765 u98 98) u110 110),Z4034,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4098 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5125 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6216,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z3225,Z7126,Z3225,Z3225⟩⟩,⟨⟨(R u65 Z221 65),(R Z4464 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5408 u22 22) u86 86),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2236,Z6460,Z2236,Z2236⟩,⟨Z3380,(R Z7250 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4749 u76 76) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,(R Z5741 u124 124),Z1401,Z1401⟩,⟨(R u49 Z2510 49),Z6730,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3619,(R Z7503 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z680,(R (R Z4919 u76 76) u124 124),Z680,Z680⟩,⟨Z1630,(R Z6048 u88 88),Z1630,Z1630⟩,⟨(R u113 Z2943 113),(R (R Z6949 u88 88) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3826,(R Z7644 u98 98),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4160,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z949 84),Z5178,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2038,Z6267,Z2038,Z2038⟩,⟨(R u127 Z3250 127),Z7181,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4530,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1291 26),Z5458,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u106 (R u100 Z2279 100) 106),Z6527,(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,⟨Z3458,Z7292,Z3458,Z3458⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4791 u22 22) u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1470,(R (R Z5835 u120 120) u124 124),Z1470,Z1470⟩,⟨(R u49 Z2550 49),Z6763,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3665,(R (R Z7526 u88 88) u98 98),Z3665,Z3665⟩⟩,⟨⟨Z709,(R Z4961 u76 76),Z709,Z709⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6102,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z3024 63),(R Z6996 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3866,(R Z7684 u110 110),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4282 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1046 u22 22),(R (R Z5340 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2083,(R Z6354 u88 88),Z2083,Z2083⟩,⟨(R u63 Z3267 63),(R Z7207 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4648,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1307 26),(R Z5500 u120 120),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2345 u110 110),(R Z6568 u98 98),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3506,Z7363,Z3506,Z3506⟩⟩,⟨⟨Z579,Z4845,Z579,Z579⟩,⟨(R u26 Z1501 26),Z5956,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2744 113),Z6817,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3706,Z7567,Z3706,Z3706⟩⟩,⟨⟨(R u79 Z743 79),(R Z5030 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1817 u115 115),Z6143,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u63 Z3125 63),Z7066,(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z3978,(R Z7736 u98 98),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4312 u22 22) u86 86),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1142,(R (R Z5365 u22 22) u86 86),Z1142,Z1142⟩,⟨(R u106 Z2172 106),(R Z6410 u98 98),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3323,Z7230,Z3323,Z3323⟩⟩,⟨⟨Z372,(R Z4716 u124 124),Z372,Z372⟩,⟨Z1371,(R (R Z5650 u120 120) u124 124),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6631,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3572,(R Z7445 u98 98),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z631 15),Z4893,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1549 u90 90),Z5999,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 Z2847 127),(R Z6843 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3759,(R Z7596 u98 98),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5076 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1899 102),Z6184,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3194,Z7095,Z3194,Z3194⟩,(R Z4042 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4059 u22 22) u76 76) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z766 15),(R (R Z5084 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1907 102),(R Z6194 u98 98),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z3200,Z7107,Z3200,Z3200⟩⟩,⟨⟨(R u100 Z174 100),(R Z4364 u124 124),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1171,(R (R Z5372 u22 22) u86 86),Z1171,Z1171⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),Z6423,(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,⟨Z3328,Z7236,Z3328,Z3328⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4724 u120 120) u124 124),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1387,(R Z5700 u124 124),Z1387,Z1387⟩,⟨Z2468,Z6656,Z2468,Z2468⟩,⟨Z3589,(R Z7490 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z646 79),Z4900,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6016 u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2875,(R Z6887 u88 88),Z2875,Z2875⟩,⟨Z3764,Z7618,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4110 u76 76) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5135 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2001,Z6228,Z2001,Z2001⟩,⟨(R u63 Z3233 63),Z7143,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4494,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1273,(R (R (R Z5413 u22 22) u86 86) u124 124),Z1273,Z1273⟩,⟨Z2242,Z6474,Z2242,Z2242⟩,⟨Z3420,Z7258,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z446 65),Z4756,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,Z5823,Z1413,Z1413⟩,⟨(R u49 Z2524 49),(R Z6738 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3637,(R Z7510 u88 88),Z3637,Z3637⟩⟩,⟨⟨Z690,(R (R (R Z4941 u22 22) u76 76) u86 86),Z690,Z690⟩,⟨(R Z1654 u88 88),(R Z6064 u98 98),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2955 113),Z6959,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3832,(R Z7650 u98 98),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4181 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5189,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6291,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3255 127),Z7190,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4544 u120 120),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1296 26),Z5483,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2305,(R Z6543 u98 98),Z2305,Z2305⟩,⟨Z3467,(R Z7313 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4797 u22 22) u86 86) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1481,Z5856,Z1481,Z1481⟩,⟨Z2700,(R Z6794 u88 88),Z2700,Z2700⟩,⟨Z3682,(R Z7537 u88 88),Z3682,Z3682⟩⟩,⟨⟨(R Z721 u110 110),(R Z4980 u76 76),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1765,(R Z6114 u88 88),Z1765,Z1765⟩,⟨(R u127 Z3056 127),(R Z7039 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3878,(R Z7696 u98 98),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4297 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1069,(R (R Z5348 u22 22) u86 86),Z1069,Z1069⟩,⟨Z2109,(R (R Z6363 u88 88) u98 98),Z2109,Z2109⟩,⟨(R u63 Z3272 63),(R Z7214 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4682 u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,(R (R Z5506 u120 120) u124 124),Z1343,Z1343⟩,⟨Z2364,Z6583,Z2364,Z2364⟩,⟨Z3525,(R Z7400 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z586,(R Z4856 u120 120),Z586,Z586⟩,⟨Z1510,Z5972,Z1510,Z1510⟩,⟨Z2764,Z6824,Z2764,Z2764⟩,⟨Z3726,Z7577,Z3726,Z3726⟩⟩,⟨⟨(R u79 Z748 79),(R Z5043 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6163,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u127 Z3152 127),Z7081,(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨Z3998,(R (R Z7750 u98 98) u110 110),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4072 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z787 79),Z5091,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1953 102),Z6200,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z3210,Z7111,Z3210,Z3210⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z4428,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1179 u88 88),(R (R (R Z5394 u22 22) u86 86) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2197,Z6444,Z2197,Z2197⟩,⟨Z3355,Z7240,Z3355,Z3355⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4735 u22 22) u76 76) u86 86),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1392,Z5726,Z1392,Z1392⟩,⟨Z2479,Z6713,Z2479,Z2479⟩,⟨Z3596,(R Z7494 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6027,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2884 u52 52),Z6905,(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨Z3774,(R Z7629 u110 110),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4125 u22 22) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z5146 u124 124),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z2016,(R Z6240 u88 88),Z2016,Z2016⟩,⟨(R u63 Z3239 63),Z7157,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z244,(R Z4505 u124 124),Z244,Z244⟩,⟨(R Z1282 u90 90),(R (R (R Z5417 u22 22) u86 86) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2261,Z6490,Z2261,Z2261⟩,⟨Z3437,(R Z7274 u110 110),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z452 65),(R Z4765 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,Z5827,Z1452,Z1452⟩,⟨(R u113 Z2537 113),Z6752,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3644,(R Z7514 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z694,(R (R (R Z4948 u22 22) u76 76) u86 86),Z694,Z694⟩,⟨Z1659,Z6075,Z1659,Z1659⟩,⟨Z2965,(R Z6972 u98 98),Z2965,Z2965⟩,⟨Z3856,Z7668,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4256 u22 22) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),(R (R Z5315 u22 22) u86 86),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z2061 100),(R Z6310 u98 98),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z3259 127),(R Z7198 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z300,Z4630,Z300,Z300⟩,⟨(R u26 Z1300 26),Z5487,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2315,(R Z6552 u98 98),Z2315,Z2315⟩,⟨Z3493,Z7325,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z551 79),Z4809,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,(R (R Z5866 u120 120) u124 124),Z1492,Z1492⟩,⟨(R u113 Z2727 113),(R Z6799 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3688,(R Z7550 u88 88),Z3688,Z3688⟩⟩,⟨⟨(R u15 Z728 15),(R Z4990 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1787 u36 36),Z6124,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z3087,(R Z7043 u98 98),Z3087,Z3087⟩,⟨Z3882,Z7717,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4302 u22 22) u86 86) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1074 u86 86),(R (R Z5352 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2115 106),(R (R Z6387 u88 88) u110 110),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3294 127),Z7220,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z356,Z4696,Z356,Z356⟩,⟨Z1361,Z5604,Z1361,Z1361⟩,⟨(R (R Z2373 u38 38) u42 42),Z6600,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3547,(R Z7410 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z590,Z4878,Z590,Z590⟩,⟨(R u26 Z1519 26),Z5982,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R (R (R Z2801 u86 86) u114 114) u120 120),Z6830,(R (R (R Z2801 u86 86) u114 114) u120 120),(R (R (R Z2801 u86 86) u114 114) u120 120)⟩,⟨Z3739,(R Z7584 u110 110),Z3739,Z3739⟩⟩,⟨⟨(R u79 Z753 79),(R Z5050 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 (R Z1866 u98 98) 100),Z6170,(R u100 (R Z1866 u98 98) 100),(R u100 (R Z1866 u98 98) 100)⟩,⟨(R u127 Z3163 127),(R (R Z7085 u88 88) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨Z4018,(R (R Z7759 u98 98) u110 110),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4080 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z794 79),(R Z5100 u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u110 110),Z6207,(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R u102 (R Z1971 u98 98) 102) u110 110)⟩,⟨Z3218,Z7120,Z3218,Z3218⟩⟩,⟨⟨(R u1 Z211 1),Z4456,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1191,(R (R Z5404 u22 22) u86 86),Z1191,Z1191⟩,⟨Z2214,Z6452,Z2214,Z2214⟩,⟨Z3373,(R Z7244 u110 110),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z411 1),(R Z4745 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1397 26),Z5738,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2504 u110 110),Z6720,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3616,(R Z7500 u88 88),Z3616,Z3616⟩⟩,⟨⟨Z669,(R Z4915 u76 76),Z669,Z669⟩,⟨Z1627,Z6035,Z1627,Z1627⟩,⟨(R u49 Z2926 49),(R Z6946 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3816,(R Z7639 u110 110),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4140,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),Z5168,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2028,Z6248,Z2028,Z2028⟩,⟨(R u63 Z3247 63),Z7176,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z268 u22 22),Z4512,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1287,Z5450,Z1287,Z1287⟩,⟨(R u106 Z2269 106),Z6500,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3454,Z7285,Z3454,Z3454⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4786 u22 22) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1467,Z5831,Z1467,Z1467⟩,⟨(R u49 Z2547 49),Z6759,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3651,(R Z7521 u88 88),Z3651,Z3651⟩⟩,⟨⟨Z703,(R Z4955 u76 76),Z703,Z703⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6084,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u106 Z2997 106),(R Z6982 u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3861,(R Z7678 u110 110),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4268 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R (R Z5324 u22 22) u86 86) u120 120),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6323,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨Z3264,(R Z7204 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z328 79),(R Z4642 u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1304 26),(R Z5497 u124 124),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2342 u110 110),(R Z6564 u98 98),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3500,Z7352,Z3500,Z3500⟩⟩,⟨⟨(R Z562 u76 76),Z4834,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1497,(R Z5871 u124 124),Z1497,Z1497⟩,⟨(R u113 Z2738 113),Z6806,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3697,(R (R Z7562 u88 88) u110 110),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z734 15),(R Z5008 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1796 100),(R Z6132 u98 98),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z3095 u52 52),(R Z7054 u88 88),(R Z3095 u52 52),(R Z3095 u52 52)⟩,⟨Z3886,Z7726,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z146,(R (R (R Z4307 u22 22) u86 86) u124 124),Z146,Z146⟩,⟨Z1133,(R (R (R Z5360 u22 22) u86 86) u120 120),Z1133,Z1133⟩,⟨Z2135,Z6402,Z2135,Z2135⟩,⟨Z3318,Z7227,Z3318,Z3318⟩⟩,⟨⟨Z365,(R Z4710 u120 120),Z365,Z365⟩,⟨Z1366,(R Z5641 u124 124),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6612,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3564,(R Z7424 u98 98),Z3564,Z3564⟩⟩,⟨⟨(R u15 Z621 15),Z4890,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1542,(R Z5992 u98 98),Z1542,Z1542⟩,⟨(R u63 Z2815 63),Z6837,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3749,(R Z7592 u98 98),Z3749,Z3749⟩⟩,⟨⟨Z758,(R (R (R Z5054 u76 76) u120 120) u124 124),Z758,Z758⟩,⟨(R Z1894 u38 38),(R Z6178 u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3177,(R (R Z7091 u88 88) u110 110),Z3177,Z3177⟩,⟨Z4036,(R Z7768 u98 98),Z4036,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4100 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5126,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),(R Z6218 u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨(R Z3226 u110 110),Z7127,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u65 Z225 65),Z4468,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R (R Z5409 u22 22) u86 86) u120 120),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2237,Z6464,Z2237,Z2237⟩,⟨Z3392,(R Z7252 u98 98),Z3392,Z3392⟩⟩,⟨⟨(R u65 Z434 65),(R Z4750 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R Z5747 u120 120),Z1404,Z1404⟩,⟨(R u49 Z2511 49),Z6731,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3620,(R Z7504 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z682,(R Z4920 u76 76),Z682,Z682⟩,⟨Z1631,Z6051,Z1631,Z1631⟩,⟨(R u113 Z2946 113),(R Z6954 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3828,(R Z7645 u98 98),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4166,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z951 84),(R Z5181 u124 124),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2039,Z6272,Z2039,Z2039⟩,⟨(R u127 Z3251 127),Z7183,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z275,Z4536,Z275,Z275⟩,⟨(R u26 Z1292 26),(R Z5461 u120 120),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2300,Z6532,Z2300,Z2300⟩,⟨Z3460,(R Z7307 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4793 u22 22) u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1471,(R Z5836 u120 120),Z1471,Z1471⟩,⟨(R u49 Z2551 49),Z6767,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3666,(R (R (R Z7527 u88 88) u98 98) u110 110),Z3666,Z3666⟩⟩,⟨⟨Z711,(R Z4962 u76 76),Z711,Z711⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6104,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z3025 63),(R Z7000 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3868,(R Z7690 u98 98),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4284 u22 22) u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1048 u22 22),(R (R Z5341 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2104 u42 42),(R Z6356 u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3268 63),(R Z7208 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4674,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1308 26),(R Z5501 u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2347,Z6571,Z2347,Z2347⟩,⟨Z3517,(R Z7373 u110 110),Z3517,Z3517⟩⟩,⟨⟨Z580,(R Z4847 u124 124),Z580,Z580⟩,⟨Z1503,Z5960,Z1503,Z1503⟩,⟨(R u113 Z2745 113),Z6818,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3716,(R Z7568 u98 98),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z744 79),(R Z5031 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1849 100),Z6151,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u63 Z3127 63),Z7067,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z3980,(R Z7740 u98 98),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4328,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1153,(R (R Z5367 u22 22) u86 86),Z1153,Z1153⟩,⟨(R u106 Z2178 106),(R Z6411 u98 98),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3324,Z7231,Z3324,Z3324⟩⟩,⟨⟨Z377,Z4720,Z377,Z377⟩,⟨Z1375,(R Z5660 u120 120),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6635,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3574,(R Z7446 u98 98),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z632 15),Z4894,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6000,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u127 Z2852 127),(R Z6846 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3760,Z7607,Z3760,Z3760⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5077 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1900 102),Z6186,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z3195,Z7096,Z3195,Z3195⟩,(R Z4044 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z767 15),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,(R Z6196 u98 98),Z1911,Z1911⟩,⟨Z3201,(R Z7108 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z4422,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1174,(R (R Z5391 u22 22) u86 86),Z1174,Z1174⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u110 110),Z6428,(R (R u106 (R Z2188 u98 98) 106) u110 110),(R (R u106 (R Z2188 u98 98) 106) u110 110)⟩,⟨Z3351,Z7237,Z3351,Z3351⟩⟩,⟨⟨Z401,(R Z4728 u120 120),Z401,Z401⟩,⟨Z1388,Z5704,Z1388,Z1388⟩,⟨Z2475,Z6668,Z2475,Z2475⟩,⟨Z3591,(R (R Z7491 u88 88) u98 98),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4901 u120 120) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6023,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2880 u52 52),Z6889,(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3765,(R Z7623 u110 110),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4114 u76 76) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5136 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2002,Z6230,Z2002,Z2002⟩,⟨(R u63 Z3235 63),Z7144,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4498,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1274,(R (R Z5414 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2248,Z6476,Z2248,Z2248⟩,⟨Z3432,Z7260,Z3432,Z3432⟩⟩,⟨⟨(R u65 Z447 65),Z4757,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1425 84),Z5824,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2534 113),(R Z6744 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3639,(R Z7511 u88 88),Z3639,Z3639⟩⟩,⟨⟨Z691,(R (R (R Z4944 u22 22) u76 76) u86 86),Z691,Z691⟩,⟨Z1655,Z6067,Z1655,Z1655⟩,⟨(R u113 Z2956 113),(R Z6961 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3847,(R Z7651 u98 98),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4182 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),(R (R Z5190 u120 120) u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6292,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u127 Z3256 127),Z7191,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4546 u124 124),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1297 26),Z5484,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2312,(R Z6544 u98 98),Z2312,Z2312⟩,⟨Z3488,(R Z7318 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4798 u22 22) u86 86),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1482,(R Z5857 u120 120),Z1482,Z1482⟩,⟨(R u49 Z2706 49),(R Z6795 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3683,(R Z7538 u88 88),Z3683,Z3683⟩⟩,⟨⟨(R Z722 u110 110),(R Z4987 u76 76),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1782,Z6118,Z1782,Z1782⟩,⟨(R u127 Z3057 127),Z7040,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3879,Z7711,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4298 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5349 u22 22) u86 86) u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2110 106),(R (R Z6364 u88 88) u98 98),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3273 63),Z7215,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z349,(R Z4684 u120 120),Z349,Z349⟩,⟨Z1350,(R Z5507 u120 120),Z1350,Z1350⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6587 u110 110),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3536,(R (R Z7401 u88 88) u98 98),Z3536,Z3536⟩⟩,⟨⟨Z587,(R Z4857 u124 124),Z587,Z587⟩,⟨(R u26 Z1512 26),(R Z5976 u88 88),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6827,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3729,(R Z7578 u98 98),Z3729,Z3729⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5044 u76 76) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6164,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u127 Z3153 127),(R Z7082 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4002,(R Z7752 u98 98),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4074 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z788 79),Z5094,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1954 102),Z6202,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3212,Z7116,Z3212,Z3212⟩⟩,⟨⟨Z194,Z4438,Z194,Z194⟩,⟨(R Z1180 u88 88),(R (R (R Z5395 u22 22) u86 86) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2198,Z6446,Z2198,Z2198⟩,⟨Z3357,Z7241,Z3357,Z3357⟩⟩,⟨⟨(R Z405 u88 88),(R Z4738 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1393,Z5727,Z1393,Z1393⟩,⟨(R Z2501 u110 110),Z6714,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3613,(R Z7496 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z658 79),(R Z4906 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6028,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2912,Z6910,Z2912,Z2912⟩,⟨Z3810,(R Z7633 u98 98),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4126 u22 22) u86 86),Z35,Z35⟩,⟨Z917,Z5147,Z917,Z917⟩,⟨Z2024,Z6242,Z2024,Z2024⟩,⟨(R u63 Z3241 63),Z7166,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z247,(R Z4506 u124 124),Z247,Z247⟩,⟨(R Z1283 u90 90),Z5432,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6492,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3445,Z7277,Z3445,Z3445⟩⟩,⟨⟨Z455,(R Z4766 u124 124),Z455,Z455⟩,⟨Z1464,Z5828,Z1464,Z1464⟩,⟨(R u113 Z2538 113),Z6753,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3645,(R Z7515 u88 88),Z3645,Z3645⟩⟩,⟨⟨Z695,(R (R (R (R Z4949 u22 22) u76 76) u86 86) u120 120),Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6079,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u26 Z2972 26),Z6975,(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3858,(R Z7669 u110 110),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4262 u22 22) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5316 u22 22) u86 86),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u100 Z2063 100),(R Z6312 u98 98),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3260 127),Z7201,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4634,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1301 26),Z5494,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2318,(R (R Z6555 u98 98) u110 110),Z2318,Z2318⟩,⟨Z3495,Z7331,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z555 79),(R Z4811 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,(R Z5868 u124 124),Z1494,Z1494⟩,⟨(R u113 Z2731 113),(R Z6801 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3690,(R Z7551 u88 88),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5000 u76 76) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1788 u36 36),Z6128,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z3092 u52 52),Z7046,(R Z3092 u52 52),(R Z3092 u52 52)⟩,⟨Z3883,Z7722,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4304 u22 22) u86 86) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1075,(R (R Z5357 u22 22) u86 86),Z1075,Z1075⟩,⟨(R u106 Z2116 106),(R Z6398 u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3300 127),Z7222,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z359,(R Z4698 u120 120),Z359,Z359⟩,⟨Z1362,(R Z5605 u120 120),Z1362,Z1362⟩,⟨Z2401,Z6603,Z2401,Z2401⟩,⟨Z3550,Z7412,Z3550,Z3550⟩⟩,⟨⟨Z591,(R Z4881 u124 124),Z591,Z591⟩,⟨Z1529,Z5984,Z1529,Z1529⟩,⟨Z2806,Z6832,Z2806,Z2806⟩,⟨Z3742,Z7587,Z3742,Z3742⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5051 u76 76) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,Z6172,Z1871,Z1871⟩,⟨(R u127 Z3164 127),(R Z7086 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨Z4020,(R Z7761 u98 98),Z4020,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4090 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z810 u76 76),Z5101,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u110 110),Z6208,(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R u102 (R Z1972 u98 98) 102) u110 110)⟩,⟨Z3221,Z7121,Z3221,Z3221⟩⟩,⟨⟨(R u1 Z212 1),(R Z4458 u120 120),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1192,(R (R (R Z5405 u22 22) u86 86) u120 120),Z1192,Z1192⟩,⟨Z2229,(R Z6454 u98 98),Z2229,Z2229⟩,⟨Z3375,Z7246,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z415 1),(R Z4747 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1398 26),Z5739,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2505,(R Z6721 u98 98),Z2505,Z2505⟩,⟨Z3617,(R Z7501 u88 88),Z3617,Z3617⟩⟩,⟨⟨Z671,(R Z4916 u76 76),Z671,Z671⟩,⟨Z1628,Z6036,Z1628,Z1628⟩,⟨(R u49 Z2932 49),(R Z6947 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3817,Z7642,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4148,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R Z5169 u120 120),Z943,Z943⟩,⟨Z2029,(R Z6256 u98 98),Z2029,Z2029⟩,⟨(R u127 Z3248 127),Z7177,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4522,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1289 26),(R Z5452 u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u106 (R u100 Z2270 100) 106),Z6507,(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,⟨Z3455,Z7286,Z3455,Z3455⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4787 u22 22) u86 86),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1468,(R Z5833 u124 124),Z1468,Z1468⟩,⟨(R u49 Z2548 49),(R Z6760 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3661,(R (R Z7522 u88 88) u98 98),Z3661,Z3661⟩⟩,⟨⟨Z705,(R Z4958 u76 76),Z705,Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6087 u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z3013 u90 90) u114 114) u124 124),Z6985,(R (R (R Z3013 u90 90) u114 114) u124 124),(R (R (R Z3013 u90 90) u114 114) u124 124)⟩,⟨Z3863,Z7680,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4270 u22 22) u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1023,(R (R (R Z5325 u22 22) u86 86) u124 124),Z1023,Z1023⟩,⟨(R u102 Z2071 102),(R Z6350 u88 88),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u63 Z3265 63),(R (R Z7205 u88 88) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4644 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1305 26),Z5498,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2343 u110 110),(R Z6566 u98 98),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3501,(R Z7355 u98 98),Z3501,Z3501⟩⟩,⟨⟨Z567,(R Z4836 u124 124),Z567,Z567⟩,⟨Z1499,(R (R Z5872 u120 120) u124 124),Z1499,Z1499⟩,⟨(R u113 Z2739 113),(R Z6808 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3701,(R (R Z7563 u88 88) u110 110),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5009 u76 76) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1798 100),Z6135,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z3096 u52 52),Z7056,(R Z3096 u52 52),(R Z3096 u52 52)⟩,⟨(R (R Z3911 u22 22) u86 86),(R Z7729 u110 110),(R (R Z3911 u22 22) u86 86),(R (R Z3911 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨Z152,(R (R (R Z4308 u22 22) u86 86) u124 124),Z152,Z152⟩,⟨Z1135,(R (R (R Z5361 u22 22) u86 86) u124 124),Z1135,Z1135⟩,⟨(R u106 Z2165 106),Z6404,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3320,(R Z7228 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z366,(R Z4712 u120 120),Z366,Z366⟩,⟨Z1369,(R Z5647 u120 120),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6615 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3566,Z7429,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z622 15),(R Z4891 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5995,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u63 Z2826 63),Z6838,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3756,(R (R Z7593 u98 98) u110 110),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5073 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1896 u38 38),(R Z6180 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3184,(R Z7093 u88 88),Z3184,Z3184⟩,⟨(R Z4038 u120 120),Z7825,(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4104 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5127,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u110 110),(R Z6219 u110 110),(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R u102 (R Z1976 u98 98) 102) u110 110)⟩,⟨(R Z3227 u110 110),(R Z7130 u98 98),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u65 Z226 65),Z4470,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,(R (R (R Z5410 u22 22) u86 86) u124 124),Z1235,Z1235⟩,⟨Z2238,Z6465,Z2238,Z2238⟩,⟨Z3395,(R (R Z7253 u98 98) u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4752 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1406 26),(R Z5748 u124 124),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2514 49),(R Z6734 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3632,(R Z7505 u88 88),Z3632,Z3632⟩⟩,⟨⟨Z686,(R (R (R Z4937 u22 22) u76 76) u86 86),Z686,Z686⟩,⟨Z1644,Z6055,Z1644,Z1644⟩,⟨(R u113 Z2947 113),(R (R Z6955 u88 88) u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3829,(R Z7646 u98 98),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4176,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z960,(R Z5185 u124 124),Z960,Z960⟩,⟨Z2040,Z6276,Z2040,Z2040⟩,⟨(R u127 Z3252 127),(R Z7184 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u102 Z277 102),Z4538,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u26 Z1293 26),(R Z5462 u124 124),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2301,(R Z6535 u98 98),Z2301,Z2301⟩,⟨Z3462,(R Z7308 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4794 u22 22) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1478,Z5853,Z1478,Z1478⟩,⟨(R u49 Z2608 49),Z6768,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3668,(R (R Z7529 u88 88) u98 98),Z3668,Z3668⟩⟩,⟨⟨Z714,(R (R Z4963 u76 76) u120 120),Z714,Z714⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6106,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z3036 63),Z7020,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3873,(R Z7692 u98 98),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4292 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1063,(R (R Z5344 u22 22) u86 86),Z1063,Z1063⟩,⟨(R Z2105 u42 42),(R Z6359 u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3269 63),(R Z7210 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4676,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1310 26),(R Z5503 u120 120),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2351,Z6575,Z2351,Z2351⟩,⟨Z3519,Z7378,Z3519,Z3519⟩⟩,⟨⟨Z581,Z4851,Z581,Z581⟩,⟨Z1504,Z5962,Z1504,Z1504⟩,⟨Z2750,(R Z6819 u98 98),Z2750,Z2750⟩,⟨Z3719,Z7571,Z3719,Z3719⟩⟩,⟨⟨(R u79 Z745 79),(R Z5032 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6152,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u63 Z3128 63),(R Z7068 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R (R Z3986 u22 22) u86 86),(R Z7743 u98 98),(R (R Z3986 u22 22) u86 86),(R (R Z3986 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4340,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1154,(R (R Z5369 u22 22) u86 86),Z1154,Z1154⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u110 110),(R Z6412 u98 98),(R (R u106 (R Z2183 u98 98) 106) u110 110),(R (R u106 (R Z2183 u98 98) 106) u110 110)⟩,⟨Z3325,Z7232,Z3325,Z3325⟩⟩,⟨⟨Z378,(R (R Z4721 u120 120) u124 124),Z378,Z378⟩,⟨Z1377,(R Z5661 u124 124),Z1377,Z1377⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6639 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3575,(R Z7448 u98 98),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z634 15),(R Z4896 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6003,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R (R Z2855 u115 115) u120 120),(R Z6847 u98 98),(R (R Z2855 u115 115) u120 120),(R (R Z2855 u115 115) u120 120)⟩,⟨Z3761,Z7611,Z3761,Z3761⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5080 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1901 102),Z6188,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z3196,(R Z7097 u98 98),Z3196,Z3196⟩,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4064 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z768 15),(R (R (R Z5086 u22 22) u86 86) u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1912,Z6198,Z1912,Z1912⟩,⟨Z3203,Z7109,Z3203,Z3203⟩⟩,⟨⟨(R u84 Z179 84),Z4424,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1176 u88 88),(R (R Z5392 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,Z6430,Z2189,Z2189⟩,⟨Z3352,(R Z7238 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R Z402 u88 88),(R Z4732 u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1389,(R (R Z5705 u120 120) u124 124),Z1389,Z1389⟩,⟨Z2477,Z6683,Z2477,Z2477⟩,⟨Z3593,(R Z7492 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z648 79),(R Z4902 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6024,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2881 u52 52),Z6890,(R Z2881 u52 52),(R Z2881 u52 52)⟩,⟨Z3769,Z7625,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4116 u76 76) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z5137,Z864,Z864⟩,⟨Z2004,Z6231,Z2004,Z2004⟩,⟨(R u63 Z3237 63),Z7151,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4500,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1277,(R (R (R (R Z5415 u22 22) u86 86) u120 120) u124 124),Z1277,Z1277⟩,⟨Z2249,(R Z6480 u110 110),Z2249,Z2249⟩,⟨Z3433,Z7267,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z449 65),Z4760,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5825 u120 120),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2535 113),Z6747,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3641,(R (R Z7512 u88 88) u98 98),Z3641,Z3641⟩⟩,⟨⟨Z692,(R (R (R Z4946 u22 22) u76 76) u86 86),Z692,Z692⟩,⟨(R Z1656 u88 88),Z6068,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2958 113),(R Z6967 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3848,Z7655,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4183 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5192 u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u102 Z2058 102),Z6300,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z3257 127),Z7195,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4548 u124 124),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1298 26),(R Z5485 u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2313,(R Z6547 u98 98),Z2313,Z2313⟩,⟨Z3489,(R Z7319 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z531 15),Z4807,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,(R (R Z5860 u120 120) u124 124),Z1490,Z1490⟩,⟨(R u49 Z2707 49),(R (R Z6796 u88 88) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3684,(R Z7545 u88 88),Z3684,Z3684⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4988 u76 76) u120 120),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1783,Z6120,Z1783,Z1783⟩,⟨(R u127 Z3063 127),Z7041,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3880,Z7713,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4299 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5350 u22 22) u86 86) u124 124),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2112 106),(R Z6372 u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3274 63),Z7216,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z353,(R Z4686 u124 124),Z353,Z353⟩,⟨Z1355,(R Z5508 u124 124),Z1355,Z1355⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6588 u110 110),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3543,(R Z7404 u88 88),Z3543,Z3543⟩⟩,⟨⟨Z588,Z4858,Z588,Z588⟩,⟨(R u26 Z1513 26),Z5978,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6828,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3733,Z7581,Z3733,Z3733⟩⟩,⟨⟨(R u79 Z750 79),(R Z5046 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6166,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u127 Z3154 127),(R Z7083 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4006,(R Z7753 u98 98),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4076 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z792 79),Z5096,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1960 102),Z6204,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3214,Z7117,Z3214,Z3214⟩⟩,⟨⟨(R u1 Z200 1),Z4446,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1181,(R (R Z5396 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2205,Z6447,Z2205,Z2205⟩,⟨Z3359,Z7242,Z3359,Z3359⟩⟩,⟨⟨Z406,(R Z4740 u76 76),Z406,Z406⟩,⟨Z1394,Z5728,Z1394,Z1394⟩,⟨(R Z2502 u110 110),Z6718,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3614,(R (R Z7497 u88 88) u110 110),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z659 79),(R Z4909 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,Z6031,Z1606,Z1606⟩,⟨(R u49 Z2920 49),Z6912,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3813,Z7636,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4127 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,Z5166,Z934,Z934⟩,⟨Z2025,Z6244,Z2025,Z2025⟩,⟨(R u63 Z3242 63),Z7172,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z249,(R Z4507 u124 124),Z249,Z249⟩,⟨(R Z1285 u90 90),Z5437,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6494 u98 98),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3451,Z7278,Z3451,Z3451⟩⟩,⟨⟨Z459,Z4767,Z459,Z459⟩,⟨Z1465,(R Z5829 u120 120),Z1465,Z1465⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),(R Z6754 u98 98),(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,⟨Z3647,(R (R Z7518 u88 88) u110 110),Z3647,Z3647⟩⟩,⟨⟨Z697,(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6080,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u26 Z2978 26),Z6977,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3859,Z7671,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4264 u22 22) u86 86),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5321 u22 22) u86 86),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2065,Z6315,Z2065,Z2065⟩,⟨(R u127 Z3261 127),(R Z7202 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4636,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1302 26),Z5495,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2319,(R (R Z6556 u98 98) u110 110),Z2319,Z2319⟩,⟨Z3496,Z7338,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z556 79),Z4812,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,(R (R Z5869 u120 120) u124 124),Z1495,Z1495⟩,⟨(R u113 Z2732 113),(R Z6804 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3691,(R Z7559 u88 88),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z731 15),(R Z5001 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1789 u36 36),(R Z6130 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z3093 u52 52),Z7048,(R Z3093 u52 52),(R Z3093 u52 52)⟩,⟨Z3884,(R Z7723 u110 110),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z4305 u22 22) u86 86) u124 124),Z139,Z139⟩,⟨Z1129,(R (R Z5358 u22 22) u86 86),Z1129,Z1129⟩,⟨(R u106 Z2119 106),(R Z6399 u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7223 u110 110),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z363,(R Z4704 u124 124),Z363,Z363⟩,⟨Z1363,(R Z5606 u124 124),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6608,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3551,Z7416,Z3551,Z3551⟩⟩,⟨⟨Z618,Z4882,Z618,Z618⟩,⟨Z1530,(R Z5990 u98 98),Z1530,Z1530⟩,⟨(R u63 Z2811 63),Z6834,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3745,(R Z7588 u98 98),Z3745,Z3745⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5052 u76 76) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1892 u38 38),Z6174,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3165 127),(R Z7088 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨Z4028,(R Z7762 u98 98),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4092 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,Z5115,Z811,Z811⟩,⟨(R u102 (R Z1973 u98 98) 102),Z6212,(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨(R Z3224 u110 110),Z7123,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4462 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1202,(R (R (R Z5406 u22 22) u86 86) u124 124),Z1202,Z1202⟩,⟨Z2230,(R Z6456 u98 98),Z2230,Z2230⟩,⟨Z3378,Z7247,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4748 u76 76) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1400,(R Z5740 u120 120),Z1400,Z1400⟩,⟨(R u49 Z2509 49),(R Z6727 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3618,(R (R Z7502 u88 88) u98 98),Z3618,Z3618⟩⟩,⟨⟨Z676,(R Z4917 u76 76),Z676,Z676⟩,⟨Z1629,Z6039,Z1629,Z1629⟩,⟨(R u113 Z2940 113),(R Z6948 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3823,(R Z7643 u98 98),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4158,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z948 84),(R Z5170 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2030,Z6264,Z2030,Z2030⟩,⟨(R u127 Z3249 127),Z7180,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4524,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1290 26),Z5456,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u100 Z2273 100),(R Z6517 u110 110),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3456,(R Z7289 u110 110),Z3456,Z3456⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4788 u22 22) u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1469,Z5834,Z1469,Z1469⟩,⟨(R u49 Z2549 49),Z6762,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3663,(R (R Z7524 u88 88) u98 98),Z3663,Z3663⟩⟩,⟨⟨Z708,(R Z4960 u76 76),Z708,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6095,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z3018,(R Z6994 u98 98),Z3018,Z3018⟩,⟨Z3864,Z7681,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4272 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1037,(R (R Z5326 u22 22) u86 86),Z1037,Z1037⟩,⟨(R u100 Z2074 100),(R Z6352 u88 88),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u63 Z3266 63),(R Z7206 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4646,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1306 26),Z5499,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2344 u110 110),(R Z6567 u98 98),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3505,(R Z7357 u98 98),Z3505,Z3505⟩⟩,⟨⟨Z574,Z4838,Z574,Z574⟩,⟨Z1500,Z5955,Z1500,Z1500⟩,⟨(R u113 Z2743 113),Z6811,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3703,(R Z7566 u88 88),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5010 u76 76) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1800 100),Z6136,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z3097 u52 52),Z7057,(R Z3097 u52 52),(R Z3097 u52 52)⟩,⟨(R Z3974 u76 76),Z7732,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4310 u22 22) u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1141,(R (R Z5362 u22 22) u86 86),Z1141,Z1141⟩,⟨(R u106 Z2166 106),Z6408,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3321,Z7229,Z3321,Z3321⟩⟩,⟨⟨Z369,(R Z4714 u124 124),Z369,Z369⟩,⟨Z1370,(R Z5648 u124 124),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6623,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3569,Z7443,Z3569,Z3569⟩⟩,⟨⟨(R u15 Z630 15),(R Z4892 u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5996,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u127 Z2846 127),(R Z6841 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3758,(R Z7595 u98 98),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5075 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1897,Z6182,Z1897,Z1897⟩,⟨Z3185,(R Z7094 u88 88),Z3185,Z3185⟩,⟨(R Z4040 u120 120),Z7832,(R Z4040 u120 120),(R Z4040 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4106 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5133,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1977,(R Z6220 u110 110),Z1977,Z1977⟩,⟨(R Z3228 u110 110),(R Z7132 u98 98),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u65 Z227 65),Z4482,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1236 26),(R (R Z5411 u22 22) u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2240,Z6468,Z2240,Z2240⟩,⟨Z3397,(R Z7255 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z440 65),Z4753,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1407 26),(R (R Z5750 u120 120) u124 124),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2515 49),Z6736,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3633,(R Z7507 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z688,(R (R (R Z4939 u22 22) u76 76) u86 86),Z688,Z688⟩,⟨Z1645,Z6056,Z1645,Z1645⟩,⟨(R u113 Z2952 113),(R Z6957 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3830,(R Z7647 u98 98),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4178 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z969 u115 115),(R Z5187 u120 120),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2050,(R Z6280 u110 110),Z2050,Z2050⟩,⟨(R u127 Z3253 127),Z7187,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u102 Z282 102),Z4540,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1294 26),Z5463,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2303,(R Z6536 u98 98),Z2303,Z2303⟩,⟨Z3463,(R Z7309 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z512,(R (R Z4795 u22 22) u86 86),Z512,Z512⟩,⟨Z1479,(R Z5854 u120 120),Z1479,Z1479⟩,⟨(R u49 Z2609 49),Z6781,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3670,(R (R Z7530 u88 88) u98 98),Z3670,Z3670⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4964 u76 76) u124 124),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6108,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z3037 63),Z7021,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3874,(R (R Z7693 u98 98) u110 110),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4294 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1064,(R (R Z5346 u22 22) u86 86),Z1064,Z1064⟩,⟨(R Z2107 u42 42),(R Z6360 u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3270 63),(R (R Z7211 u88 88) u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4678,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1311 26),(R Z5504 u124 124),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2352,Z6579,Z2352,Z2352⟩,⟨Z3521,(R Z7398 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z583,Z4853,Z583,Z583⟩,⟨(R u26 Z1506 26),Z5964,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2753,Z6820,Z2753,Z2753⟩,⟨Z3722,Z7573,Z3722,Z3722⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5033 u76 76) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1851 100),(R Z6155 u110 110),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 Z3140 63),Z7070,(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R (R Z3988 u22 22) u86 86),(R Z7747 u98 98),(R (R Z3988 u22 22) u86 86),(R (R Z3988 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4356,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1167,(R (R (R Z5370 u22 22) u86 86) u120 120),Z1167,Z1167⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u110 110),Z6416,(R (R u106 (R Z2184 u98 98) 106) u110 110),(R (R u106 (R Z2184 u98 98) 106) u110 110)⟩,⟨Z3326,Z7233,Z3326,Z3326⟩⟩,⟨⟨Z383,(R (R Z4722 u120 120) u124 124),Z383,Z383⟩,⟨Z1381,Z5662,Z1381,Z1381⟩,⟨Z2454,Z6647,Z2454,Z2454⟩,⟨Z3578,(R Z7452 u98 98),Z3578,Z3578⟩⟩,⟨⟨Z643,(R Z4898 u120 120),Z643,Z643⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6008,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2863,Z6868,Z2863,Z2863⟩,⟨Z3762,Z7613,Z3762,Z3762⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5082 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1905 102),Z6190,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3197,Z7100,Z3197,Z3197⟩,(R (R (R Z4057 u22 22) u76 76) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29556 ok29556)
