import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s19869 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136352529055828) (lf 57349) (lf 57349)) (node (lf 64325255864341) (lf 860285395295158292) (lf 64325255864341) (lf 64325255864341)) (node (lf 778327) (lf 118757188632596) (lf 778327) (lf 778327)) (lf 3260709)) (node (node (lf 5033271307) (lf 981880382318870574) (lf 5033271307) (lf 5033271307)) (node (lf 127007486173319) (lf 1004411580500721714) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282160193960349040712) (lf 107764085456946) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391835)) (node (node (lf 1243039680132456452) (lf 918844280247222336) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1062970472097464516) (lf 1564776) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16309182643) (lf 134154915053656) (lf 16309182643) (lf 16309182643)) (lf 107212047859728)) (node (node (lf 1368227) (lf 1117012562409111636) (lf 1368227) (lf 1368227)) (node (lf 135804116164807) (lf 81373255860236) (lf 135804116164807) (lf 135804116164807)) (lf 1941725) (lf 109964249595962))) (node (node (node (lf 1335435) (lf 79169132593168) (lf 1335435) (lf 1335435)) (node (lf 1405189058262908980) (lf 1099000914557960212) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 876645) (lf 458788) (lf 876645) (lf 876645)) (lf 3391803)) (node (node (lf 13758472331) (lf 119852807749684) (lf 13758472331) (lf 13758472331)) (node (lf 57730333745161) (lf 778296) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 852024) (lf 15772246187) (lf 15772246187)) (lf 3195235)) (node (node (lf 14563860617) (lf 119852807913536) (lf 14563860617) (lf 14563860617)) (node (lf 50033618231379) (lf 120959097700444) (lf 50033618231379) (lf 50033618231379)) (lf 16712130803) (lf 1080953530431176720)) (node (node (lf 1360008) (lf 74773166489608) (lf 1360008) (lf 1360008)) (node (lf 66526963769417) (lf 765688909446594572) (lf 66526963769417) (lf 66526963769417)) (lf 2056415) (lf 113260637044800))) (node (node (node (lf 10000343173) (lf 7527172381168909221904) (lf 10000343173) (lf 10000343173)) (node (lf 581699) (lf 12818645028) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 14496235556) (lf 1925315) (lf 1925315)) (lf 3342661)) (node (node (lf 11745222791) (lf 1117005965339246644) (lf 11745222791) (lf 11745222791)) (node (lf 99739700883462732043010058) (lf 1004421477313478724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 118760409858116) (lf 7584211023) (lf 7584211023)) (lf 3375473)) (node (node (lf 1269901) (lf 1008916274136907848) (lf 1269901) (lf 1269901)) (node (lf 48933972369477) (lf 666607515399782408) (lf 48933972369477) (lf 48933972369477)) (lf 66528306077753) (lf 95668451049518)) (node (node (lf 11142328850567594852366) (lf 1099000913752653832) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398212635) (lf 8707773006888699510796) (lf 51133398212635) (lf 51133398212635)) (lf 2105569) (lf 927851487487967304))) (node (node (node (lf 13355901063) (lf 1116988373152989230) (lf 13355901063) (lf 13355901063)) (node (lf 1026932878649893058) (lf 891817740988891178) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443613413) (lf 11408965674) (lf 16443613413) (lf 16443613413)) (lf 3457359)) (node (node (lf 10403094675) (lf 9150485880549023481910) (lf 10403094675) (lf 10403094675)) (node (lf 51132458688525) (lf 1099000917913403462) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194349) (lf 972886378143219782) (lf 16175194349) (lf 16175194349)) (lf 3187075)) (node (node (lf 1269903) (lf 8265105227498765598796) (lf 1269903) (lf 1269903)) (node (lf 51132995510293) (lf 9127264264) (lf 51132995510293) (lf 51132995510293)) (lf 2056427) (lf 119857706909748)) (node (node (lf 32439284441139) (lf 1004413776973873164) (lf 32439284441139) (lf 32439284441139)) (node (lf 12839366271999406669900) (lf 91269397528596) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 3375377) (lf 1117004870861127756)))) (node (node (node (node (lf 155659) (lf 1117010368419266646) (lf 155659) (lf 155659)) (node (lf 65424633159703) (lf 1004410478975811604) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827031) (lf 134150351650836) (lf 1827031) (lf 1827031)) (lf 3391789)) (node (node (lf 11476770955) (lf 100059853537332) (lf 11476770955) (lf 11476770955)) (node (lf 8486466154191170060422) (lf 945860937054306354) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 118759201898546) (lf 1925227) (lf 1925227)) (lf 3244381)) (node (node (lf 5838659603) (lf 1008916274136809536) (lf 5838659603) (lf 5838659603)) (node (lf 8707854107422429315212) (lf 15839256684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13724918087124272316468) (lf 15838576744) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 918823943845543952)) (node (node (lf 10773348927598900822020) (lf 9150593984532266614870) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9076798002144061472918) (lf 891789696731217932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1007735) (lf 13086916666))) (node (node (node (lf 1089541) (lf 1008885487811067920) (lf 1089541) (lf 1089541)) (node (lf 532543) (lf 12818251812) (lf 532543) (lf 532543)) (node (lf 942187) (lf 13153894436) (lf 942187) (lf 942187)) (lf 3375425)) (node (node (lf 918813498284261508) (lf 918844280247222324) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 119310502125705) (lf 12818645048) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584194661) (lf 1098997064119550008) (lf 7584194661) (lf 7584194661)) (lf 3342691)) (node (node (lf 14496743572) (lf 1008923970718318656) (lf 14496743572) (lf 14496743572)) (node (lf 102158438020456222141603906) (lf 134153237332072) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16577880279) (lf 95668450787374)) (node (node (lf 95668988559498) (lf 1004411577682149384) (lf 95668988559498) (lf 95668988559498)) (node (lf 136904298930391) (lf 972854491232010252) (lf 136904298930391) (lf 136904298930391)) (lf 2023615) (lf 117660831105088))) (node (node (node (lf 13221666949) (lf 9150485859658302554128) (lf 13221666949) (lf 13221666949)) (node (lf 1630403) (lf 122606687027238) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 16375513124) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260743)) (node (node (lf 1187857) (lf 136347495596084) (lf 1187857) (lf 1187857)) (node (lf 120410416455883) (lf 1062972120760156228) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194343) (lf 134153572876356) (lf 16175194343) (lf 16175194343)) (lf 3506545)) (node (node (lf 1810581) (lf 9150566955237920948296) (lf 1810581) (lf 1810581)) (node (lf 64327672045651) (lf 765686706262540296) (lf 64327672045651) (lf 64327672045651)) (lf 113643749955258445145505848) (lf 981880387217866798)) (node (node (lf 16040452267) (lf 1004393985764278284) (lf 16040452267) (lf 16040452267)) (node (lf 138003407855819) (lf 9396092940) (lf 138003407855819) (lf 138003407855819)) (lf 3162371) (lf 1080973874818842696))) (node (node (node (lf 1188989884648439812) (lf 900815587818078254) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1026932878448541828) (lf 11409285162) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 8707755008982864412714) (lf 7047274567) (lf 7047274567)) (lf 3227987)) (node (node (lf 14161207443) (lf 1116992771199762486) (lf 14161207443) (lf 14161207443)) (node (lf 59928551661581) (lf 111063493050442) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255348851) (lf 120959835799626) (lf 8255348851) (lf 8255348851)) (lf 3383707)) (node (node (lf 1564823) (lf 8855446073854818779212) (lf 1564823) (lf 1564823)) (node (lf 1761367) (lf 107761266884616) (lf 1761367) (lf 1761367)) (lf 2056437) (lf 900819991971561526)) (node (node (lf 133053122240674) (lf 945860934504169484) (lf 133053122240674) (lf 133053122240674)) (node (lf 15101305051) (lf 97866467393556) (lf 15101305051) (lf 15101305051)) (lf 3522833) (lf 981897979403911246)))) (node (node (node (node (lf 1204357) (lf 1080983770423492698) (lf 1204357) (lf 1204357)) (node (lf 1107989974220161190) (lf 9932890132) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12986944728738600517664) (lf 891806189405683748) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3506479)) (node (node (lf 11476885643) (lf 1080963973643681844) (lf 11476885643) (lf 11476885643)) (node (lf 57729259987013) (lf 97863514972210) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 1098976173398753330) (lf 16040960235) (lf 16040960235)) (lf 3375457)) (node (node (lf 1499287) (lf 112155823800384) (lf 1499287) (lf 1499287)) (node (lf 12322920488879339913230) (lf 16375513183) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724918087123332661300) (lf 1062968266563846232) (lf 13724918087123332661300) (lf 13724918087123332661300)) (lf 89619862028304)) (node (node (lf 10847144912192639614982) (lf 860268901815189512) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48934106603593) (lf 1098955282677268492) (lf 48934106603593) (lf 48934106603593)) (lf 115457138689183988937637950) (lf 123158389325882))) (node (node (node (lf 4630585349) (lf 9150404794865009737744) (lf 4630585349) (lf 4630585349)) (node (lf 1564855) (lf 122608834625572) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 1098986069003108388) (lf 1990885) (lf 1990885)) (lf 3506497)) (node (node (lf 5301739535) (lf 1117002666804314164) (lf 5301739535) (lf 5301739535)) (node (lf 110514207752328) (lf 891820491177246788) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507057873101) (lf 7748524331441874059332) (lf 132507057873101) (lf 132507057873101)) (lf 3260777)) (node (node (lf 6107389979) (lf 1117015860944044096) (lf 6107389979) (lf 6107389979)) (node (lf 120410953375891) (lf 630578717038575624) (lf 120410953375891) (lf 120410953375891)) (lf 16577650871) (lf 95668450885678)) (node (node (lf 1053937981793255562) (lf 14966390792) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16711885015) (lf 7453367388276404027404) (lf 16711885015) (lf 16711885015)) (lf 8658034801) (lf 123158389325888))) (node (node (node (lf 4765048839) (lf 981863889644453904) (lf 4765048839) (lf 4765048839)) (node (lf 46734412161093) (lf 11140849702) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 134148204068900) (lf 7047258181) (lf 7047258181)) (lf 3162443)) (node (node (lf 1224996691971768328) (lf 1080987063388209204) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8634004080183119200394) (lf 13289119814) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911055) (lf 1062957271447568452) (lf 16040911055) (lf 16040911055)) (lf 3277173)) (node (node (lf 270359) (lf 927853679062138956) (lf 270359) (lf 270359)) (node (lf 64327135158293) (lf 9127100424) (lf 64327135158293) (lf 64327135158293)) (lf 140754200477940) (lf 1080959579020197934)) (node (node (lf 131403384938639) (lf 1004400582834143244) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029609626) (lf 8707836057283482812428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293443) (lf 112161125466188))) (node (node (node (lf 13490004103) (lf 900815588623450158) (lf 13490004103) (lf 13490004103)) (node (lf 98530627489893313900199942) (lf 105014769811498) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 120957688315946) (lf 16040911015) (lf 16040911015)) (lf 3490133)) (node (node (lf 7748434236364146507923) (lf 9150666024534118629430) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130305886871749) (lf 14093533247) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577896691) (lf 8707854105766852788298) (lf 16577896691) (lf 16577896691)) (lf 3539327)) (node (node (lf 4362346513) (lf 1008919572671791182) (lf 4362346513) (lf 4362346513)) (node (lf 103367511432038939215151126) (lf 111059801817096) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248985325) (lf 100066497560630)) (node (node (lf 31339638579237) (lf 105012756545548) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810651) (lf 7305793440084505690132) (lf 1810651) (lf 1810651)) (lf 3293461) (lf 1080977171206242382)))) (node (node (node (node (lf 1204359) (lf 1117015865977405536) (lf 1204359) (lf 1204359)) (node (lf 35737953558581) (lf 105013293416468) (lf 35737953558581) (lf 35737953558581)) (node (lf 1153045214564942040) (lf 882803388063301668) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3506487)) (node (node (lf 1155085) (lf 112155286831156) (lf 1155085) (lf 1155085)) (node (lf 57729259986953) (lf 107764957872184) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 13556596792) (lf 16040943819) (lf 16040943819)) (lf 3490145)) (node (node (lf 14429642887) (lf 1080976068271767616) (lf 14429642887) (lf 14429642887)) (node (lf 1071978770998050958) (lf 1062972121699680338) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2023543) (lf 981874338628845584)) (node (node (lf 12282290311) (lf 1004393985495842824) (lf 12282290311) (lf 12282290311)) (node (lf 66526426882121) (lf 7231889365801174908940) (lf 66526426882121) (lf 66526426882121)) (lf 2105567) (lf 109962102112320))) (node (node (node (lf 2483200005) (lf 918813493921579024) (lf 2483200005) (lf 2483200005)) (node (lf 11806492703664705568800) (lf 778276) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990887) (lf 1062958370958917668) (lf 1990887) (lf 1990887)) (lf 3195205)) (node (node (lf 11745239183) (lf 1117004865827602484) (lf 11745239183) (lf 11745239183)) (node (lf 1663051) (lf 14966882372) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 7748542345840383574084) (lf 16175177933) (lf 16175177933)) (lf 3195245)) (node (node (lf 14698111123) (lf 8265060189303468556360) (lf 14698111123) (lf 14698111123)) (node (lf 1089988771729391762) (lf 76974940848136) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 66528440393785) (lf 918829992434565166)) (node (node (lf 7315169293) (lf 105012488110088) (lf 7315169293) (lf 7315169293)) (node (lf 1117015867454570696) (lf 108861046964236) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 8657969217) (lf 136352529055808))) (node (node (node (lf 13355786375) (lf 9150593946049359642640) (lf 13355786375) (lf 13355786375)) (node (lf 97926681115943859833552900) (lf 1004423674323501094) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 11140923430) (lf 7315693605) (lf 7315693605)) (lf 3342667)) (node (node (lf 1204243) (lf 918834384642506806) (lf 1204243) (lf 1204243)) (node (lf 51132458688581) (lf 1004421477447696454) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657386792662171752) (lf 13288407110) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3424633)) (node (node (lf 188431) (lf 1008918473160163404) (lf 188431) (lf 188431)) (node (lf 64327403610181) (lf 93467615510536) (lf 64327403610181) (lf 64327403610181)) (lf 140754200461528) (lf 10939220020)) (node (node (lf 16174669969) (lf 1004410478438940684) (lf 16174669969) (lf 16174669969)) (node (lf 53332555817037) (lf 882786895388770324) (lf 53332555817037) (lf 53332555817037)) (lf 3178761) (lf 1008918477656555596))) (node (node (node (lf 13490069641) (lf 918829987132964910) (lf 13490069641) (lf 13490069641)) (node (lf 118211393167559) (lf 1099000916034355242) (lf 118211393167559) (lf 118211393167559)) (node (lf 1108016365720617126) (lf 8707836073776157229098) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178841)) (node (node (lf 1243039678052057092) (lf 1008918473160097850) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 130305886871693) (lf 14496292952) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880275) (lf 129756465823826) (lf 16577880275) (lf 16577880275)) (lf 89619861766160)) (node (node (lf 303139) (lf 981902372551442516) (lf 303139) (lf 303139)) (node (lf 119311441748119) (lf 129751499767816) (lf 119311441748119) (lf 119311441748119)) (lf 2105581) (lf 1080971125167358006)) (node (node (lf 64324987412517) (lf 1099000914021089292) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810637) (lf 7748524305053594992660) (lf 1810637) (lf 1810637)) (lf 3522847) (lf 119859854393428))))) (node (node (node (node (node (lf 155653) (lf 981902379597906006) (lf 155653) (lf 155653)) (node (lf 64324987297813) (lf 105013293023252) (lf 64324987297813) (lf 64324987297813)) (node (lf 778319) (lf 120956211920916) (lf 778319) (lf 778319)) (lf 3309861)) (node (node (lf 5033517067) (lf 1008901980485746734) (lf 5033517067) (lf 5033517067)) (node (lf 8486466157489772093634) (lf 1004413779524010034) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196222757368004680) (lf 9002893911361545863218) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3473755)) (node (node (lf 1220755) (lf 927851479636181056) (lf 1220755) (lf 1220755)) (node (lf 990904631520952460) (lf 852063) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007157) (lf 14764802140) (lf 2007157) (lf 2007157)) (lf 89619861864464)) (node (node (lf 1400995) (lf 1080987063388209236) (lf 1400995) (lf 1400995)) (node (lf 118211661586583) (lf 765688905285795852) (lf 118211661586583) (lf 118211661586583)) (lf 1153058959936815324) (lf 112161125400634))) (node (node (node (lf 1597579) (lf 900799095143563280) (lf 1597579) (lf 1597579)) (node (lf 11585104751532957909034) (lf 122606686879780) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 942181) (lf 118753161838628) (lf 942181) (lf 942181)) (lf 3440955)) (node (node (lf 9731940485) (lf 123151745286196) (lf 9731940485) (lf 9731940485)) (node (lf 12101532535098123534344) (lf 1826872) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9224444023324234301610) (lf 15838576696) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3228003)) (node (node (lf 14563844233) (lf 123151745450048) (lf 14563844233) (lf 14563844233)) (node (lf 63227757764691) (lf 1062970471157170268) (lf 63227757764691) (lf 63227757764691)) (lf 16712130791) (lf 1080971122617221136)) (node (node (lf 3959808043) (lf 882810539452432392) (lf 3959808043) (lf 3959808043)) (node (lf 103972048137830297584173128) (lf 9002776796880513089548) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 2056383) (lf 113262784528448))) (node (node (node (lf 13221568645) (lf 900799095949033488) (lf 13221568645) (lf 13221568645)) (node (lf 614467) (lf 129757338239012) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 14764703780) (lf 1925283) (lf 1925283)) (lf 3162439)) (node (node (lf 13892706439) (lf 117653516222516) (lf 13892706439) (lf 13892706439)) (node (lf 99740291179273090748661770) (lf 990899676537126980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 120959433146436) (lf 7584210991) (lf 7584210991)) (lf 3441009)) (node (node (lf 1810587) (lf 1117002666804412488) (lf 1810587) (lf 1810587)) (node (lf 64327403610195) (lf 7231790284410349322248) (lf 64327403610195) (lf 64327403610195)) (lf 66528305946681) (lf 107214061338670)) (node (node (lf 11142328850567594819598) (lf 860268902083624972) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357961242) (lf 115458116829196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249018097) (lf 109964249694280))) (node (node (node (lf 13356032135) (lf 819750793988456494) (lf 13356032135) (lf 13356032135)) (node (lf 918844288368394372) (lf 909832139498405930) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676933) (lf 1062942977796014122) (lf 15906676933) (lf 15906676933)) (lf 3490127)) (node (node (lf 12013707411) (lf 918834385179476022) (lf 12013707411) (lf 12013707411)) (node (lf 59928551710733) (lf 13556768842) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248952557) (lf 1062958370959196230) (lf 17248952557) (lf 17248952557)) (lf 3219847)) (node (node (lf 1564827) (lf 9150548943038434689100) (lf 1564827) (lf 1564827)) (node (lf 64327672045589) (lf 972852292208754696) (lf 64327672045589) (lf 64327672045589)) (lf 2056411) (lf 123156241842228)) (node (node (lf 92484965266054652776169490) (lf 12818939916) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1567305453124927572) (lf 93468420816916) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 3408145) (lf 113260637093966)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008926174237950042) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93696104730989123407855638) (lf 1004411578487455764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 1098959680724336660) (lf 1827023) (lf 1827023)) (lf 3359023)) (node (node (lf 13624254603) (lf 900819985864507444) (lf 13624254603) (lf 13624254603)) (node (lf 8486466157489704943750) (lf 1004418177570586674) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 11946229810) (lf 7315742795) (lf 7315742795)) (lf 3277149)) (node (node (lf 5838921751) (lf 1080973869248479296) (lf 5838921751) (lf 5838921751)) (node (lf 1062970472097415308) (lf 15838576735) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13724918087124272185396) (lf 16375513192) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 918841536031588368)) (node (node (lf 1368103) (lf 8855446081551400173658) (lf 1368103) (lf 1368103)) (node (lf 9076798001593970114710) (lf 9395535884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007727) (lf 117660831105082))) (node (node (node (lf 872488965) (lf 1116971880478572560) (lf 872488965) (lf 872488965)) (node (lf 516155) (lf 14965735460) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 972885277557686308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408193)) (node (node (lf 1171471) (lf 109956800512052) (lf 1171471) (lf 1171471)) (node (lf 119310502109321) (lf 129757338239032) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584194637) (lf 129749620686904) (lf 7584194637) (lf 7584194637)) (lf 3178857)) (node (node (lf 14496743560) (lf 1117010363385823296) (lf 14496743560) (lf 14496743560)) (node (lf 102157552558725185994768402) (lf 1099008064269221996) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16577880247) (lf 819750800632234030)) (node (node (lf 128654538793122) (lf 909832137216704520) (lf 128654538793122) (lf 128654538793122)) (node (lf 15101272279) (lf 76972793724940) (lf 15101272279) (lf 15101272279)) (lf 1958111) (lf 119857706909760))) (node (node (node (lf 1105927) (lf 918813494458548240) (lf 1105927) (lf 1105927)) (node (lf 1663171) (lf 1004410480183771174) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 118754235842596) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 1224988445433233416) (lf 1008923970718318644) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 120410416439435) (lf 1098986074036666436) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 8117513256112264724548) (lf 16175194319) (lf 16175194319)) (lf 3539313)) (node (node (lf 1810573) (lf 8855446071655795523656) (lf 1810573) (lf 1810573)) (node (lf 51132995624981) (lf 801715503818375176) (lf 51132995624981) (lf 51132995624981)) (lf 136905775554777) (lf 981891932828155950)) (node (node (lf 11745419407) (lf 860280996711710732) (lf 11745419407) (lf 11745419407)) (node (lf 9224371956933029675210) (lf 129751768203276) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3187075) (lf 1117002671837872200))) (node (node (node (lf 1188989885118226438) (lf 918829986595995694) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1630279) (lf 14966669354) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 111062083518506) (lf 7047274535) (lf 7047274535)) (lf 3277139)) (node (node (lf 12013756563) (lf 8265105215404137693238) (lf 12013756563) (lf 12013756563)) (node (lf 59929625468941) (lf 1062960575552520266) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679251) (lf 129755928952906) (lf 7852679251) (lf 7852679251)) (lf 3408255)) (node (node (lf 1826967) (lf 9150593979034708475980) (lf 1826967) (lf 1826967)) (node (lf 48934106587207) (lf 7969876220142187741192) (lf 48934106587207) (lf 48934106587207)) (lf 16846266589) (lf 900827140072210486)) (node (node (lf 1089971177395601554) (lf 1004418175020449804) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15101305051) (lf 801722104512135188) (lf 15101305051) (lf 15101305051)) (lf 3178773) (lf 981897981551394894)))) (node (node (node (node (lf 1335429) (lf 1117012567442522202) (lf 1335429) (lf 1335429)) (node (lf 1107989974220161174) (lf 14966489108) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 106390194929471084095537184) (lf 11408850980) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3162419)) (node (node (lf 13624369291) (lf 4295442484) (lf 13624369291) (lf 13624369291)) (node (lf 40136939708425) (lf 1062954527366152242) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 13153894456) (lf 16846266603) (lf 16846266603)) (lf 3408225)) (node (node (lf 1761431) (lf 963882476215304256) (lf 1761431) (lf 1761431)) (node (lf 113813078204559) (lf 16376389748) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114419) (lf 1099008059235991656) (lf 16712114419) (lf 16712114419)) (lf 107212048072720)) (node (node (lf 12282355879) (lf 666607518017028104) (lf 12282355879) (lf 12282355879)) (node (lf 66526426882133) (lf 91268860657676) (lf 66526426882133) (lf 66526426882133)) (lf 2105595) (lf 131952334995514))) (node (node (node (lf 1409392645) (lf 79170474819600) (lf 1409392645) (lf 1409392645)) (node (lf 1564847) (lf 111063492804644) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 909835981346619428) (lf 1876163) (lf 1876163)) (lf 3522881)) (node (node (lf 5301985295) (lf 112155823800372) (lf 5301985295) (lf 5301985295)) (node (lf 972888033719779464) (lf 1004411581708681284) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726093) (lf 7969885260326791331908) (lf 15906726093) (lf 15906726093)) (lf 3309929)) (node (node (lf 1269907) (lf 1117024657037197376) (lf 1269907) (lf 1269907)) (node (lf 133605361344659) (lf 6272523563778688778248) (lf 133605361344659) (lf 133605361344659)) (lf 9150697582724241866934) (lf 107214061174830)) (node (node (lf 2885984269) (lf 945860934235734024) (lf 2885984269) (lf 2885984269)) (node (lf 15101272265) (lf 107761535320076) (lf 15101272265) (lf 15101272265)) (lf 8658034785) (lf 131952334995520))) (node (node (node (lf 9597689991) (lf 1008885487811330064) (lf 9597689991) (lf 9597689991)) (node (lf 97926681115943860034904130) (lf 14966636582) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258149) (lf 1099008059235991588) (lf 7047258149) (lf 7047258149)) (lf 3195211)) (node (node (lf 9731956877) (lf 1117015860944044084) (lf 9731956877) (lf 9731956877)) (node (lf 8634058123378647646346) (lf 13288333382) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911023) (lf 111063962566726) (lf 16040911023) (lf 16040911023)) (lf 3309941)) (node (node (lf 270351) (lf 8265069198701746569292) (lf 270351) (lf 270351)) (node (lf 51133264076869) (lf 972852292208590856) (lf 51133264076869) (lf 51133264076869)) (lf 1153058410315284696) (lf 1080971124630487086)) (node (node (lf 8781505959233624260750) (lf 105012756152332) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956382669815962) (lf 8707854071681992327180) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326211) (lf 112163272949836))) (node (node (node (lf 1122437) (lf 7896107279136445759534) (lf 1122437) (lf 1122437)) (node (lf 98531217785703672605851654) (lf 1062954526829281322) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 11409358890) (lf 16577781959) (lf 16577781959)) (lf 3408215)) (node (node (lf 1220629) (lf 5637668922) (lf 1220629) (lf 1220629)) (node (lf 112713566560397) (lf 14094426194) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846332147) (lf 1062960569982451786) (lf 16846332147) (lf 16846332147)) (lf 13086752803)) (node (node (lf 6509830161) (lf 1117005965339295822) (lf 6509830161) (lf 6509830161)) (node (lf 103367511432038939215052822) (lf 115457848393736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17248985309) (lf 107214598209590)) (node (node (lf 31339638579221) (lf 1062954524816015372) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101305037) (lf 107762072190996) (lf 15101305037) (lf 15101305037)) (lf 3326229) (lf 1080977173353726030)))) (node (node (node (node (lf 1335431) (lf 1117024662070427760) (lf 1335431) (lf 1335431)) (node (lf 66524279136309) (lf 81370840555540) (lf 66524279136309) (lf 66524279136309)) (node (lf 140752589668572) (lf 891810587452260388) (lf 140752589668572) (lf 140752589668572)) (lf 3522871)) (node (node (lf 1140957189) (lf 113254932676660) (lf 1140957189) (lf 1140957189)) (node (lf 57730333745221) (lf 122608700391480) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 14093533240) (lf 16040943787) (lf 16040943787)) (lf 3514795)) (node (node (lf 14429905047) (lf 1117004865827602496) (lf 14429905047) (lf 14429905047)) (node (lf 1071978770998018190) (lf 1099000918718709842) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8121147479) (lf 981891930814890000)) (node (node (lf 15503646887) (lf 860280996443275272) (lf 15503646887) (lf 15503646887)) (node (lf 53332287332425) (lf 7305676342096147333132) (lf 53332287332425) (lf 53332287332425)) (lf 2105535) (lf 109964249595968))) (node (node (node (lf 4630683653) (lf 79170474868752) (lf 4630683653) (lf 4630683653)) (node (lf 1441222253865320480) (lf 1826852) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892547) (lf 1098987168514752548) (lf 1892547) (lf 1892547)) (lf 3227973)) (node (node (lf 13892722831) (lf 113255335444532) (lf 13892722831) (lf 13892722831)) (node (lf 50033081294923) (lf 945863686705791044) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676941) (lf 8117477227315245695044) (lf 15906676941) (lf 15906676941)) (lf 3244397)) (node (node (lf 14698111115) (lf 9150503904843137646664) (lf 14698111115) (lf 14698111115)) (node (lf 1089990970752647314) (lf 8707493781512778776584) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 66528440295481) (lf 918841538044854318)) (node (node (lf 164929563033612) (lf 74773770788872) (lf 164929563033612) (lf 164929563033612)) (node (lf 1794139) (lf 8707754992490189996044) (lf 1794139) (lf 1794139)) (lf 8657838145) (lf 918844286085726280))) (node (node (node (lf 11208351879) (lf 819750793317351470) (lf 11208351879) (lf 11208351879)) (node (lf 125907840344261) (lf 1099000915765919782) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 129753513033766) (lf 7852564549) (lf 7852564549)) (lf 3391821)) (node (node (lf 3422724115) (lf 100061195796534) (lf 3422724115) (lf 3422724115)) (node (lf 59928551710789) (lf 1004423676470984774) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200723052) (lf 129755660517446) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3449251)) (node (node (lf 778255) (lf 1080976068271833164) (lf 778255) (lf 778255)) (node (lf 48933972254741) (lf 8707628889501600137224) (lf 48933972254741) (lf 48933972254741)) (lf 8255332411) (lf 10939269172)) (node (node (lf 1974417) (lf 891817738975625228) (lf 1974417) (lf 1974417)) (node (lf 51133398294605) (lf 891794094777729044) (lf 51133398294605) (lf 51133398294605)) (lf 3211529) (lf 1008918479804039244))) (node (node (node (lf 13490069641) (lf 8265060175009817395246) (lf 13490069641) (lf 13490069641)) (node (lf 127007486189767) (lf 105015306289202) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642343) (lf 9003001993354556440618) (lf 66528037642343) (lf 66528037642343)) (lf 3211609)) (node (node (lf 1243039680132456466) (lf 113255335444538) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 130306960629957) (lf 14967046232) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880243) (lf 134154512400466) (lf 16577880243) (lf 16577880243)) (lf 819744752043212816)) (node (node (lf 319523) (lf 1008923970718318676) (lf 319523) (lf 319523)) (node (lf 135804250415303) (lf 972852293282758664) (lf 135804250415303) (lf 135804250415303)) (lf 16443613405) (lf 1116992774085738550)) (node (node (lf 64324987412501) (lf 122605478903828) (lf 64324987412501) (lf 64324987412501)) (node (lf 1826911) (lf 9002902902068126203924) (lf 1826911) (lf 1826911)) (lf 3178789) (lf 123158389325908))))) (node (node (node (node (node (lf 90119) (lf 1008923977362178134) (lf 90119) (lf 90119)) (node (lf 1499191) (lf 882810540257738772) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 9932963860) (lf 1843423) (lf 1843423)) (lf 3326245)) (node (node (lf 9597722763) (lf 1116988373153251374) (lf 9597722763) (lf 9597722763)) (node (lf 7896134315035445444742) (lf 12819251250) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196226605860044872) (lf 108863597101106) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3539291)) (node (node (lf 1220741) (lf 109956800512064) (lf 1220741) (lf 1220741)) (node (lf 1062962225558880396) (lf 1826920) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66528306159701) (lf 129757136912476) (lf 66528306159701) (lf 66528306159701)) (lf 107212047908880)) (node (node (lf 1466531) (lf 1117015860944044116) (lf 1466531) (lf 1466531)) (node (lf 8191327264458147414166) (lf 76969572335628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1056879) (lf 112163272884282))) (node (node (node (lf 1597587) (lf 79170474770448) (lf 1597587) (lf 1597587)) (node (lf 11585104751532957909018) (lf 122606955348004) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 876647) (lf 6979780644) (lf 876647) (lf 876647)) (lf 3506491)) (node (node (lf 13758505101) (lf 131948912050228) (lf 13758505101) (lf 13758505101)) (node (lf 119310502125765) (lf 122609640030264) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941613) (lf 16375513144) (lf 1941613) (lf 1941613)) (lf 3260771)) (node (node (lf 10067542152) (lf 131948912214080) (lf 10067542152) (lf 10067542152)) (node (lf 47834460741651) (lf 1062972122370768988) (lf 47834460741651) (lf 47834460741651)) (lf 16712130775) (lf 1116982327450206224)) (node (node (lf 32438747488267) (lf 1004410478170505224) (lf 32438747488267) (lf 32438747488267)) (node (lf 12691792317210438565960) (lf 97865930522636) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 2023663) (lf 10939433024))) (node (node (node (lf 10000375941) (lf 7896107262643771342864) (lf 10000375941) (lf 10000375941)) (node (lf 680003) (lf 134153237332004) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 852004) (lf 1990851) (lf 1990851)) (lf 3211591)) (node (node (lf 13892968591) (lf 119852807913524) (lf 13892968591) (lf 13892968591)) (node (lf 99740291233316286277107722) (lf 107764958167108) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449731119) (lf 13154189380) (lf 7449731119) (lf 7449731119)) (lf 3457393)) (node (node (lf 1220749) (lf 8265105225299742343240) (lf 1220749) (lf 1220749)) (node (lf 48933972369429) (lf 81372987424776) (lf 48933972369429) (lf 48933972369429)) (lf 66527500640313) (lf 963865988708352046)) (node (node (lf 11745452199) (lf 105012755988492) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357895706) (lf 118756651761676) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249018081) (lf 963880284506996808))) (node (node (node (lf 1122313) (lf 819750795330633774) (lf 1122313) (lf 1122313)) (node (lf 8412634141899923931268) (lf 1004413778987139114) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 107763548586026) (lf 16443547845) (lf 16443547845)) (lf 3162451)) (node (node (lf 14161191059) (lf 8043699250522946633782) (lf 14161191059) (lf 14161191059)) (node (lf 59929625468997) (lf 14966931530) (lf 59929625468997) (lf 59929625468997)) (node (lf 140753663541484) (lf 115462277578826) (lf 140753663541484) (lf 140753663541484)) (lf 3416479)) (node (node (lf 1826971) (lf 8265123241897275113548) (lf 1826971) (lf 1826971)) (node (lf 64327135043605) (lf 1098953083654176776) (lf 64327135043605) (lf 64327135043605)) (lf 16846332141) (lf 131952334995508)) (node (node (lf 92487031301390908245950482) (lf 9396019212) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1567303803656110156) (lf 7231925398996240449556) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3457297) (lf 113262784577614)))) (node (node (node (node (lf 1106053) (lf 1008926176385433690) (lf 1106053) (lf 1106053)) (node (lf 135801968418983) (lf 1004413777510744084) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843297) (lf 11140382756) (lf 1843297) (lf 1843297)) (lf 3408175)) (node (node (lf 11476787339) (lf 100061195714612) (lf 11476787339) (lf 11476787339)) (node (lf 1646665) (lf 990896933328093234) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 129754318340146) (lf 7315742763) (lf 7315742763)) (lf 3293533)) (node (node (lf 1237139) (lf 1117002666804314176) (lf 1237139) (lf 1237139)) (node (lf 1695823) (lf 15839518828) (lf 1695823) (lf 1695823)) (node (lf 112434528969722038816768052) (lf 134156257230956) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 927831143100301328)) (node (node (lf 10847144912193109418018) (lf 860264503768612872) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1777753) (lf 972854491231846412) (lf 1777753) (lf 1777753)) (lf 974959) (lf 119859854393402))) (node (node (node (lf 1409359877) (lf 819734301314039824) (lf 1409359877) (lf 1409359877)) (node (lf 516151) (lf 107764957872164) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 107759119400996) (lf 1892581) (lf 1892581)) (lf 3440961)) (node (node (lf 1140973575) (lf 963880277192015924) (lf 1140973575) (lf 1140973575)) (node (lf 118760746303684) (lf 134153237332024) (lf 118760746303684) (lf 118760746303684)) (node (lf 13429734148749317144652) (lf 7453376426261984362564) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3211625)) (node (node (lf 14496727176) (lf 1008926169741606976) (lf 14496727176) (lf 14496727176)) (node (lf 102158438002440724053245970) (lf 1099008066416705644) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577781975) (lf 878301994572759086)) (node (node (lf 1053937981793255562) (lf 12818907144) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 136903762043081) (lf 1062926485121597452) (lf 136903762043081) (lf 136903762043081)) (lf 1958079) (lf 119859854393408))) (node (node (node (lf 2617319431) (lf 8265060158517142978576) (lf 2617319431) (lf 2617319431)) (node (lf 1728707) (lf 1004413778718703654) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1062968266563715108) (lf 7315726437) (lf 7315726437)) (lf 3342663)) (node (node (lf 1224996691971784716) (lf 1008926169741606964) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 8634058124478226456770) (lf 1099000917779185732) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943823) (lf 972885278631592004) (lf 16040943823) (lf 16040943823)) (lf 3178869)) (node (node (lf 120956615032972) (lf 9150593976835685220424) (lf 120956615032972) (lf 120956615032972)) (node (lf 64327135158341) (lf 74770549080072) (lf 64327135158341) (lf 64327135158341)) (lf 141303956283609) (lf 1008901984982138926)) (node (node (lf 16040452263) (lf 1004396184787566604) (lf 16040452263) (lf 16040452263)) (node (lf 8191345281055680184474) (lf 134149814779916) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3219847) (lf 927853684363739212))) (node (node (node (lf 1188989885118226436) (lf 95663149285422) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 47834058006599) (lf 1004418177033715754) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 115460130095146) (lf 6912794663) (lf 6912794663)) (lf 3293523)) (node (node (lf 14161240211) (lf 9150548930943806783542) (lf 14161240211) (lf 14161240211)) (node (lf 12249124504285601103884) (lf 1062972121162809418) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7852679219) (lf 134153975529546) (lf 7852679219) (lf 7852679219)) (lf 3473791)) (node (node (lf 1564815) (lf 963883575726997582) (lf 1564815) (lf 1564815)) (node (lf 65426915254343) (lf 108860778528776) (lf 65426915254343) (lf 65426915254343)) (lf 2056429) (lf 918841538581725238)) (node (node (lf 133052920774802) (lf 972882532268441612) (lf 133052920774802) (lf 133052920774802)) (node (lf 14832853197) (lf 9932570644) (lf 14832853197) (lf 14832853197)) (lf 3195157) (lf 1008919577168183374)))) (node (node (node (node (lf 1597573) (lf 1080987066810892384) (lf 1597573) (lf 1597573)) (node (lf 1107989974220062870) (lf 1004418175557320724) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12987084341976450695200) (lf 972870983906312228) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3309875)) (node (node (lf 13624500363) (lf 136347495383092) (lf 13624500363) (lf 13624500363)) (node (lf 57730333745223) (lf 1098983324385181746) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 972885277557686328) (lf 15906726091) (lf 15906726091)) (lf 3440993)) (node (node (lf 12282159251) (lf 981896874993221696) (lf 12282159251) (lf 12282159251)) (node (lf 1071978770998051014) (lf 1004421478253002834) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16712114405) (lf 963859940119330832)) (node (node (lf 11745419399) (lf 105012487553032) (lf 11745419399) (lf 11745419399)) (node (lf 53332287348809) (lf 6567806579146423091212) (lf 53332287348809) (lf 53332287348809)) (lf 2105591) (lf 131954482479162))) (node (node (node (lf 2483134469) (lf 1008885487811117072) (lf 2483134469) (lf 2483134469)) (node (lf 1441187619047669792) (lf 122609103093796) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1876131) (lf 13288128548) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 9731956875) (lf 981896874993221684) (lf 9731956875) (lf 9731956875)) (node (lf 118760746303624) (lf 13154902084) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175177957) (lf 8117459212916736180292) (lf 16175177957) (lf 16175177957)) (lf 3342697)) (node (node (lf 1269899) (lf 918844280784126024) (lf 1269899) (lf 1269899)) (node (lf 1089990970954113218) (lf 7305541231908302716936) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2039929) (lf 900815593925050414)) (node (node (lf 7315218469) (lf 1004418174752014344) (lf 7315218469) (lf 7315218469)) (node (lf 16711950553) (lf 8117450174931155845132) (lf 16711950553) (lf 16711950553)) (lf 8658034753) (lf 131954482479168))) (node (node (node (lf 10134560903) (lf 8265105194513416765456) (lf 10134560903) (lf 10134560903)) (node (lf 97926681079912863791333380) (lf 1004418176765280294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 107763280150566) (lf 7852630117) (lf 7852630117)) (lf 3244363)) (node (node (lf 9731940489) (lf 1117024657037197364) (lf 9731940489) (lf 9731940489)) (node (lf 8634058124478159274122) (lf 14966898758) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 115462009143366) (lf 16040714415) (lf 16040714415)) (lf 3342709)) (node (node (lf 778273) (lf 963882476215369804) (lf 778273) (lf 778273)) (node (lf 64327672078421) (lf 1062924286098178056) (lf 64327672078421) (lf 64327672078421)) (lf 136905708437720) (lf 1116988376039227438)) (node (node (lf 1433745) (lf 122604942196748) (lf 1433745) (lf 1433745)) (node (lf 1810525) (lf 1062926485121990668) (lf 1810525) (lf 1810525)) (lf 3482023) (lf 963882483530252364))) (node (node (node (lf 13490004101) (lf 8265042160611307880494) (lf 13490004101) (lf 13490004101)) (node (lf 98531217821732469624815622) (lf 1062972119015325738) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 129753781469226) (lf 16577781927) (lf 16577781927)) (lf 3424599)) (node (node (lf 46732801122323) (lf 123151745286202) (lf 46732801122323) (lf 46732801122323)) (node (lf 130306960629963) (lf 14093639762) (lf 130306960629963) (lf 130306960629963)) (node (lf 16443662547) (lf 120960372670546) (lf 16443662547) (lf 16443662547)) (lf 783715955024183312)) (node (node (lf 6510092321) (lf 8265123242996786741326) (lf 6510092321) (lf 6510092321)) (node (lf 119311441748167) (lf 118756383326216) (lf 119311441748167) (lf 119311441748167)) (lf 2105589) (lf 981891933365026870)) (node (node (lf 64325255864371) (lf 1062972117002059788) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101305037) (lf 9002893894868871446548) (lf 15101305037) (lf 15101305037)) (lf 3359007) (lf 1117005970372755534)))) (node (node (node (node (lf 1597575) (lf 783705505637187600) (lf 1597575) (lf 1597575)) (node (lf 66524816023607) (lf 1062954525352886292) (lf 66524816023607) (lf 66524816023607)) (node (lf 140752589668568) (lf 11945787428) (lf 140752589668568) (lf 140752589668568)) (lf 3277113)) (node (node (lf 5167521805) (lf 5637668916) (lf 5167521805) (lf 5167521805)) (node (lf 48933166948361) (lf 108864469516344) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846250187) (lf 14496235576) (lf 16846250187) (lf 16846250187)) (lf 3539297)) (node (node (lf 10134659209) (lf 113255335444544) (lf 10134659209) (lf 10134659209)) (node (lf 8781650092016033906830) (lf 118760074444888) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8121147447) (lf 1008895936393117712)) (node (node (lf 8486322024707295297670) (lf 801715506838388744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 66526963769429) (lf 93467883945996) (lf 66526963769429) (lf 66526963769429)) (lf 2056439) (lf 112161125400640))) (node (node (node (lf 4630814725) (lf 981863889644290064) (lf 4630814725) (lf 4630814725)) (node (lf 1597507) (lf 122609640030244) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 13556596772) (lf 1892515) (lf 1892515)) (lf 3260741)) (node (node (lf 11745222795) (lf 981897974504865844) (lf 11745222795) (lf 11745222795)) (node (lf 58829174300683) (lf 1004418178778546244) (lf 58829174300683) (lf 58829174300683)) (node (lf 1080994218402152652) (lf 8707773037675025088580) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3260781)) (node (node (lf 10403094669) (lf 8265069196502723313736) (lf 10403094669) (lf 10403094669)) (node (lf 8929206034056095482002) (lf 666607514057605128) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 70926621122617) (lf 927837191689322542)) (node (node (lf 164933992267812) (lf 1062954524547579912) (lf 164933992267812) (lf 164933992267812)) (node (lf 51133398278219) (lf 111060070252556) (lf 51133398278219) (lf 51133398278219)) (lf 2105593) (lf 918844288233209928))) (node (node (node (lf 13355835527) (lf 95661807009838) (lf 13355835527) (lf 13355835527)) (node (lf 125907571875973) (lf 860285396771553322) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 134151559610406) (lf 7852564517) (lf 7852564517)) (lf 3359055)) (node (node (lf 5570207763) (lf 1008906378532094006) (lf 5570207763) (lf 5570207763)) (node (lf 42336231399437) (lf 108864469794886) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200723048) (lf 134153707094086) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3506553)) (node (node (lf 86441664369572614215221262) (lf 1117004865827668044) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 64327403610133) (lf 7969795155348894924808) (lf 64327403610133) (lf 64327403610133)) (lf 8255135803) (lf 109964249595956)) (node (node (lf 16107552912) (lf 1004411577950584844) (lf 16107552912) (lf 16107552912)) (node (lf 53332555767885) (lf 9932406804) (lf 53332555767885) (lf 53332555767885)) (lf 3293449) (lf 1080976071694614604))) (node (node (node (lf 1646729) (lf 927837186387722286) (lf 1646729) (lf 1646729)) (node (lf 127008023060679) (lf 882810542271004722) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 1062942977796407338) (lf 66528037642313) (lf 66528037642313)) (lf 3277145)) (node (node (lf 10182981059645083369476) (lf 1008919572671742010) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 121509793800333) (lf 14764728412) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846315731) (lf 14496366680) (lf 16846315731) (lf 16846315731)) (lf 878301992559493136)) (node (node (lf 352291) (lf 1117010363385823316) (lf 352291) (lf 352291)) (node (lf 119311441649815) (lf 1062924286098735112) (lf 119311441649815) (lf 119311441649815)) (lf 2007277) (lf 10939269178)) (node (node (lf 31339638464533) (lf 1004393986301149204) (lf 31339638464533) (lf 31339638464533)) (node (lf 794719) (lf 111060607123476) (lf 794719) (lf 794719)) (lf 3195173) (lf 131952334995540))))) (node (node (node (node (node (lf 155655) (lf 1080981571400237142) (lf 155655) (lf 155655)) (node (lf 31339772796967) (lf 882786897200971796) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827035) (lf 129752305074196) (lf 1827035) (lf 1827035)) (lf 3162407)) (node (node (lf 10403029131) (lf 9150593962542034059310) (lf 10403029131) (lf 10403029131)) (node (lf 8486430125394151096454) (lf 14966734898) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860028488) (lf 9002902918560800620594) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3178845)) (node (node (lf 1237015) (lf 963880277192015936) (lf 1237015) (lf 1237015)) (node (lf 1062970472097464460) (lf 15838576703) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13724918087124272316500) (lf 134155183489116) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 900827137522073616)) (node (node (lf 6778429477) (lf 9150566962934502342742) (lf 6778429477) (lf 6778429477)) (node (lf 9076798002144061571222) (lf 882782497342259212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1056863) (lf 113262784528442))) (node (node (node (lf 7158066364012550996100) (lf 981863889644191760) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11585104751532957843482) (lf 105015306240036) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942183) (lf 129749620293668) (lf 942183) (lf 942183)) (lf 3350935)) (node (node (lf 13758472325) (lf 136347495432244) (lf 13758472325) (lf 13758472325)) (node (lf 110514274869385) (lf 120952655151160) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722712141) (lf 1062968266563715128) (lf 62129722712141) (lf 62129722712141)) (lf 3309923)) (node (node (lf 118757323341960) (lf 136347495596096) (lf 118757323341960) (lf 118757323341960)) (node (lf 63228026183699) (lf 129755190755432) (lf 63228026183699) (lf 63228026183699)) (lf 16712130743) (lf 1116999919636250640)) (node (node (lf 129204361715851) (lf 891817738707189768) (lf 129204361715851) (lf 129204361715851)) (node (lf 123709622509769) (lf 9395699724) (lf 123709622509769) (lf 123709622509769)) (lf 2023647) (lf 13086916672))) (node (node (node (lf 13221601413) (lf 8265042144118633463824) (lf 13221601413) (lf 13221601413)) (node (lf 1614019) (lf 134155384815652) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 15838576676) (lf 1990819) (lf 1990819)) (lf 3227975)) (node (node (lf 7600842263877932630150) (lf 123151745450036) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 99740291233317385788735498) (lf 107759119622212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 129755526299716) (lf 16175194347) (lf 16175194347)) (lf 3482023)) (node (node (lf 14832279693) (lf 9150548940839411433544) (lf 14832279693) (lf 14832279693)) (node (lf 51132995625029) (lf 9002677715489687502856) (lf 51132995625029) (lf 51132995625029)) (lf 113643749955258445950812216) (lf 963877534318641198)) (node (node (lf 11745452175) (lf 122604942032908) (lf 11745452175) (lf 11745452175)) (node (lf 121510733439179) (lf 120955675049996) (lf 121510733439179) (lf 121510733439179)) (lf 17248952545) (lf 1008916280780783688))) (node (node (node (lf 9740205138888510980100) (lf 9150404811357684154414) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1026930679425286276) (lf 12819185706) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 108863060230186) (lf 1892455) (lf 1892455)) (lf 3195219)) (node (node (lf 12013723795) (lf 8265060179407863906358) (lf 12013723795) (lf 12013723795)) (node (lf 51132458639373) (lf 1004418179181199434) (lf 51132458639373) (lf 51132458639373)) (node (lf 1990771) (lf 118760812511306) (lf 1990771) (lf 1990771)) (lf 3359103)) (node (node (lf 1237135) (lf 9150566957436944203852) (lf 1237135) (lf 1237135)) (node (lf 102762974726248130400632900) (lf 7305793433487435923464) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846332125) (lf 100066497396790)) (node (node (lf 100067571941522) (lf 14966423564) (lf 100067571941522) (lf 100067571941522)) (node (lf 1567305453124878412) (lf 7305712375291212873748) (lf 1567305453124878412) (lf 1567305453124878412)) (lf 3490065) (lf 963883583041880142)))) (node (node (node (node (lf 1138821) (lf 1080983768276009050) (lf 1138821) (lf 1138821)) (node (lf 855784546461073558) (lf 12819005460) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12987084341976450695256) (lf 882798990016725028) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3457327)) (node (node (lf 13624270987) (lf 1008906378532012084) (lf 13624270987) (lf 13624270987)) (node (lf 48933166964805) (lf 105015306682418) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181262891) (lf 134152364916786) (lf 7181262891) (lf 7181262891)) (lf 3318163)) (node (node (lf 1237127) (lf 927853678659469376) (lf 1237127) (lf 1237127)) (node (lf 12322920488879339945998) (lf 16376127604) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724904574675183108148) (lf 8707854110164899299410) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 927848735286345744)) (node (node (lf 10847144907794593103878) (lf 1004379691844468744) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53332287348821) (lf 76972793561100) (lf 53332287348821) (lf 53332287348821)) (lf 909407) (lf 123156241842234))) (node (node (node (lf 2483101701) (lf 8264961079325340647440) (lf 2483101701) (lf 2483101701)) (node (lf 516143) (lf 122608700391460) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 1062957271447273508) (lf 1925349) (lf 1925349)) (lf 3473729)) (node (node (lf 3154255887) (lf 1008916274136809524) (lf 3154255887) (lf 3154255887)) (node (lf 972888033719779464) (lf 134155384815672) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177963) (lf 108864805060676) (lf 16175177963) (lf 16175177963)) (lf 3228009)) (node (node (lf 6107127827) (lf 1117012562409111616) (lf 6107127827) (lf 6107127827)) (node (lf 102158438020455122562727954) (lf 5460866824533992112136) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577781943) (lf 95668450836526)) (node (node (lf 128654337392778) (lf 9127583752) (lf 128654337392778) (lf 128654337392778)) (node (lf 14564384969) (lf 1098955282677432332) (lf 14564384969) (lf 14564384969)) (lf 9445859000902036996286) (lf 123156241842240))) (node (node (node (lf 4764803079) (lf 8265069165716397735952) (lf 4764803079) (lf 4764803079)) (node (lf 1613893) (lf 12819152934) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 129749620686884) (lf 7852597349) (lf 7852597349)) (lf 3457353)) (node (node (lf 1224996691971784712) (lf 1117012562409111604) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8043708269824413548682) (lf 1004413780866187334) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943791) (lf 8707854102468317904964) (lf 16040943791) (lf 16040943791)) (lf 3195253)) (node (node (lf 270363) (lf 9150666034429723279432) (lf 270363) (lf 270363)) (node (lf 46734814781461) (lf 882780298319003656) (lf 46734814781461) (lf 46734814781461)) (lf 1153058410315284696) (lf 1008913530592428078)) (node (node (lf 16040452239) (lf 860285394758287372) (lf 16040452239) (lf 16040452239)) (node (lf 9224371956933029675162) (lf 972854492306014220) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3285391) (lf 927853686511222860))) (node (node (node (lf 1122439) (lf 1116988373153087534) (lf 1122439) (lf 1122439)) (node (lf 98531217821735768226848834) (lf 990896932791222314) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 118758665027626) (lf 16040911047) (lf 16040911047)) (lf 3342675)) (node (node (lf 14161436819) (lf 9150593966940080570422) (lf 14161436819) (lf 14161436819)) (node (lf 121509793849541) (lf 1099000918181838922) (lf 121509793849541) (lf 121509793849541)) (node (lf 7718199347) (lf 8117513259410799607882) (lf 7718199347) (lf 7718199347)) (lf 3506559)) (node (node (lf 999903581216882830) (lf 981897974504915022) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 103367511432038939215151174) (lf 7969885227341442498568) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056413) (lf 927848737836482614)) (node (node (lf 1089971177395601554) (lf 990896930777956364) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14832853197) (lf 972858889278521364) (lf 14832853197) (lf 14832853197)) (lf 3277077) (lf 1008919579315667022)))) (node (node (node (node (lf 1138823) (lf 1080987068958376032) (lf 1138823) (lf 1138823)) (node (lf 9076653868811560468630) (lf 990873288258060308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450662432) (lf 93465468026916) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3424567)) (node (node (lf 7453250302387237781643) (lf 109955995140148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 48933166964745) (lf 1099000916571226162) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 13288128568) (lf 15906726059) (lf 15906726059)) (lf 3473761)) (node (node (lf 14429642899) (lf 1008918473160097856) (lf 14429642899) (lf 14429642899)) (node (lf 999912930287337614) (lf 115461539561554) (lf 999912930287337614) (lf 999912930287337614)) (lf 136355885498596) (lf 963877532305375248)) (node (node (lf 15503581351) (lf 122604673597448) (lf 15503581351) (lf 15503581351)) (node (lf 66526963769431) (lf 765688906225369100) (lf 66526963769431) (lf 66526963769431)) (lf 2105583) (lf 136352529055802))) (node (node (node (lf 4630618117) (lf 900799095143661584) (lf 4630618117) (lf 4630618117)) (node (lf 1441222253865320504) (lf 1564708) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1925351) (lf 972886377069330468) (lf 1925351) (lf 1925351)) (lf 3178821)) (node (node (lf 9731956871) (lf 1008918473160097844) (lf 9731956871) (lf 9731956871)) (node (lf 118760746287240) (lf 13154115652) (lf 118760746287240) (lf 118760746287240)) (node (lf 132507057823949) (lf 111063828348996) (lf 132507057823949) (lf 132507057823949)) (lf 3178861)) (node (node (lf 1794203) (lf 7896125307828606435400) (lf 1794203) (lf 1794203)) (node (lf 981902380672499858) (lf 7453115184498247565320) (lf 981902380672499858) (lf 981902380672499858)) (lf 66528440393833) (lf 900827139535339566)) (node (node (lf 7315218445) (lf 972882532000006152) (lf 7315218445) (lf 7315218445)) (node (lf 16711885001) (lf 8707745985290935238668) (lf 16711885001) (lf 16711885001)) (lf 8657969249) (lf 136350381572160))) (node (node (node (lf 11208302727) (lf 8265123208911926280208) (lf 11208302727) (lf 11208302727)) (node (lf 97926681115941660810297348) (lf 1004421475300212774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 108862791794726) (lf 7315693637) (lf 7315693637)) (lf 3260747)) (node (node (lf 79724123619464) (lf 900819985864589366) (lf 79724123619464) (lf 79724123619464)) (node (lf 1679437) (lf 1004418178912763974) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 118760544075846) (lf 1974385) (lf 1974385)) (lf 3252619)) (node (node (lf 221199) (lf 981896874993287244) (lf 221199) (lf 221199)) (node (lf 51133264076821) (lf 1098953083654012936) (lf 51133264076821) (lf 51133264076821)) (lf 140754200477912) (lf 1116999921649516590)) (node (node (lf 1974447) (lf 882810539720867852) (lf 1974447) (lf 1974447)) (node (lf 53332555817045) (lf 1098955282677825548) (lf 53332555817045) (lf 53332555817045)) (lf 3383707) (lf 981896882039767116))) (node (node (node (lf 1187977) (lf 9150485876150976970798) (lf 1187977) (lf 1187977)) (node (lf 98531217821735768159698950) (lf 1098983323848310826) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 134151828045866) (lf 15503777959) (lf 15503777959)) (lf 3490135)) (node (node (lf 1243022085866012676) (lf 112155823800378) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 121509793849485) (lf 14966997074) (lf 121509793849485) (lf 121509793849485)) (node (lf 16443662515) (lf 14093713490) (lf 16443662515) (lf 16443662515)) (lf 878297594512916496)) (node (node (lf 1335331) (lf 8855446074954330406990) (lf 1335331) (lf 1335331)) (node (lf 135804250415315) (lf 9127657480) (lf 135804250415315) (lf 135804250415315)) (lf 17248919773) (lf 1008913531129298998)) (node (node (lf 29140480991253) (lf 1098983321835044876) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843421) (lf 108861583835156) (lf 1843421) (lf 1843421)) (lf 3490079) (lf 117660831105108)))) (node (node (node (node (lf 1204363) (lf 819734300642934800) (lf 1204363) (lf 1204363)) (node (lf 66524816023605) (lf 1098983322371915796) (lf 66524816023605) (lf 66524816023605)) (node (lf 843877) (lf 97863514603556) (lf 843877) (lf 843877)) (lf 3359035)) (node (node (lf 9731940491) (lf 117653516058676) (lf 9731940491) (lf 9731940491)) (node (lf 57729259970569) (lf 122608834625592) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 14764703800) (lf 16846250155) (lf 16846250155)) (lf 3162467)) (node (node (lf 14563860629) (lf 981897974504865856) (lf 14563860629) (lf 14563860629)) (node (lf 1728595) (lf 1099000919121363032) (lf 1728595) (lf 1728595)) (lf 7986667575) (lf 1008913528579162128)) (node (node (lf 1368201) (lf 105012487716872) (lf 1368201) (lf 1368201)) (node (lf 66526426865737) (lf 7969759128750899150860) (lf 66526426865737) (lf 66526426865737)) (lf 2056431) (lf 112163272884288))) (node (node (node (lf 9463472261) (lf 1116971880478670864) (lf 9463472261) (lf 9463472261)) (node (lf 565315) (lf 122610311200804) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 14093533220) (lf 1990891) (lf 1990891)) (lf 3293509)) (node (node (lf 13892706443) (lf 1008919572671742004) (lf 13892706443) (lf 13892706443)) (node (lf 99740291233317385855918146) (lf 972885284470063172) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1957999) (lf 115461874925636) (lf 1957999) (lf 1957999)) (lf 3285391)) (node (node (lf 1269909) (lf 963880277192114248) (lf 1269909) (lf 1269909)) (node (lf 51133264076883) (lf 6567707497755597504520) (lf 51133264076883) (lf 51133264076883)) (lf 66528306077785) (lf 927848737299611694)) (node (node (lf 1433647) (lf 1098983321566609416) (lf 1433647) (lf 1433647)) (node (lf 67626206978123) (lf 8117477196528920117260) (lf 67626206978123) (lf 67626206978123)) (lf 2105585) (lf 927851485340483656))) (node (node (node (lf 11208417415) (lf 95663149187118) (lf 11208417415) (lf 11208417415)) (node (lf 125907840311429) (lf 122606955462698) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778560549) (lf 8117369126630537445418) (lf 6778560549) (lf 6778560549)) (lf 3408207)) (node (node (lf 10134659219) (lf 1080963973643763766) (lf 10134659219) (lf 10134659219)) (node (lf 59929625469003) (lf 1098987173548294214) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200706664) (lf 8117513257211776352326) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3539321)) (node (node (lf 1269911) (lf 8043744298613848326220) (lf 1269911) (lf 1269911)) (node (lf 64327672045637) (lf 9002812823478508863496) (lf 64327672045637) (lf 64327672045637)) (lf 2056435) (lf 112161125400628)) (node (node (lf 1466419) (lf 909832137485139980) (lf 1466419) (lf 1466419)) (node (lf 12839366271999406669900) (lf 81370840072212) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 3326217) (lf 1080976073842098252))) (node (node (node (lf 2885787659) (lf 963865983540953134) (lf 2885787659) (lf 2885787659)) (node (lf 127008023109831) (lf 882803389875388466) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044900) (lf 11945836594) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359067)) (node (node (lf 10182981059645083369476) (lf 123151745450042) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 130305886822541) (lf 14967079004) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315699) (lf 129756868477016) (lf 16846315699) (lf 16846315699)) (lf 89619861815312)) (node (node (lf 417827) (lf 1008926169741606996) (lf 417827) (lf 417827)) (node (lf 135804250415255) (lf 666609713080860684) (lf 135804250415255) (lf 135804250415255)) (lf 2007261) (lf 13086752826)) (node (node (lf 64325255864357) (lf 860280997248581652) (lf 64325255864357) (lf 64325255864357)) (node (lf 778331) (lf 115458653700116) (lf 778331) (lf 778331)) (lf 3227941) (lf 131954482479188))))))
set_option maxRecDepth 524288 in
private def p19869 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e313800a8c0b189c30245df8c4e177a2e8c68f0ba11a36347868c8cdb1a3c33646c58d8e1b12330c6c70cc1193e363864e8c1f1b1c30746758db619d2340c6e50d01196e372865a8c431b9431046098dca1822352c6e90d49174e37485d28cff1ba433f465d8dd2197230fc6e90c3d1afe35f86d08d171afc345467d8d7e19f230ec6bf0c391a2636b86888cab1b5c32a467b8dc619ea34fc6e10d3d172637085c88ccb1b8433245918dda1642373c6f10b211aa637585908d4f1bbc2c846a58dce1642215c6a508551a8e351842a8d431a84215469f8d3e10aa2fcc6a9085517de353842a82bb17dc0ae45f58bf205722e9c5f502b9002e2e9800a8ba3174400545c98b92002a6dac0490c8508961158224844f08ac113436f88020dba1b8c40106e10dce20083728623100c18842c184860b02162c24305890afe12182be865f0914197440f87fa103a208c3fd082106b60c181ac8d5b091c356413b880e04ea209c1750825099e12382669a73101c69c441d880a1072134c24704d1363e2048d8e9b3309346cc4d8182e6360268ac5bb1a2935e61258d78845b14041164d6b849635aa6afc22b1abd35ce1258d729aab09046aa4d45808e351269dc2471a7534761f88d1c83a708cc0e9431d88160c720d4c183035106ae0c181aa96ff092c5bf4265848e09921e5c40707950986123826085ab092c16a42cf84960b3a166c24b05990c5e2058316862b102c18a431b88160c6a108c231042108561188214842f08c410b4335849a0cd20cec181033906be0c181ae83cf06140f34337849a0cda144c24905110e2e204838a871310241c4438788120e1a109c231042507be0c281ee83d306140f441ed830a07b20d8c18303610a2e124828a850f0924143428384920a0a142c24905090b4612582d085a7092c169433b849a0cea1c2c4090709175e26585d687a7101c1e943cf880e0f3a1e6c40707990f4620383d08833101420c441b880a106a6d6c2491b5909f61d7827c9b2f09346cb4bbf83062efa69fc4091a7d07ae0c281ea9a8f08c46a346778092348230cc6190d3619da30bc6db0c2d36ce06d8d86835b071c04681ac9b6317c4369447588ea1542356c4630d5936be25784b5089104ee09d8d3883a316bc0e8816e9b5b018c23b828a8183030405e802684af08fc12b4dab8462149c088821288270ff42dd84129b5336942724339849a0ce213ec11304f919ce2d9840107860c8433f86810dd21b9434886731b0a05441b843c38262157419083c2882f0ff420b42678086099a6d3c409080a0ee26d2c4c9098e1122107c2310222083a6d1c6950db31b6c36c4da18b2a16742c14d87847e00ec07e8d8704ad0ce6280833884fb1024296827d0711367e5108b1b069e2b3219cc0ef067109a602382689b3b057c0924d9b82d604926ccc0e50675365e2038409066911c623a84710b5d07960bf81e49b2b093407283389abb16fc6ae4d93849a0ce26c8c469009e120c670c0690d66177634785dc97a702bc0e14bbf894202540d74bb788a2120a267c4d3099e112220ec5c708392ed65da8ccd053232ca5dac29f052633825d8cbb1176e2ed416d8bd2976f2ec45df82d9176d2f0614f845104ad2efe16f8bb197822efc1728bb09b1f044c1c34ccf85c20b746674d8d88ae096231fc68f0c7d362e0af812a9b1334f407e45f18d1e17c26c3c6410be7189c2f94d85873a104a6c1c4c3045e02bc0e04d8187fa16dc20a4d7f8abe16f42d74d7d8492102c204828a8c271b84309433d8176035a116c0ef0679082e116820a9a2b08a468a4d7b806209526bcc08b059d35de314860b8dd2182a6bac1130255157e2b0855f089135ce04582d09ae335bc6638d6d196d35be6b782dd05b62f2a6b7cceb05d22ef26b6c2e305b62eca18cc40b018a0c626b5c08b05a535a65b48b7905d22ce26b3cd67198e0b9c5e54d6785ca0bac5d94d65978e34141748cc29ac70ff40ba8d15082a358631886998d361a626afc55d026208926aec4c70b5d07ae28080ef03d5356e0fd8d5986ca036c07f4d5788a606226aac46d00a209d26a9c5fd0bb71b8c2ed4559809e01a22aac5590b2a15526a8c5bf0b05353e2e586369a9b0d8c2874d4b807e03540544d498c761aee36b86ba8b9f173c368850e9a8f14c408d82128ca3194437086369a8b1114218826985fa09a26a1c3511a83037407f4d3f8a62046c1c34d3d8c0217be35f85ee9a77011c1324d398ac60f3a69bc405083934d612584a1012a0b42070c089038a06b206fc0e101be05ba18cc4d50631098e12382629a6704440924d3188160c62325c68f0c9534be2c884dd0dce1ba43604d2d8dc21942321c24704d1172e2e586429a570bfc6234d21848e3482694c11302dd19ae2e7866a9a4f11a413946ad85f609a22e6c5cd0d59349624184270a0d19162e686449a47091c1334d2188ca09a2303c6e10c0d347e06885e58d2e046636385e4822f045c08c8026821b043c08680269a3b158c09b83ce9a3702bc06745d7880e0b2418c423b845208ea2eac4c30b6e0ffc0578173082a1a4434b85d70baa19fc2f286c5078a033417184da9a3304440954b6f85220a7c14d8b6e9a2f016c02f816e96ff011c68b4b2f9a322cbc015802f16fd2cbe68c8b3d006a2cba68cc02d006600e45984d1785e609a268ac1750471) (ReplayFast.packedGroup 6 0x190c130800d001e004401480490086011c0ce84370872119c0d889c506360b424e2c23103de27144f882430102283c4d68ad1051a28dc027823103de05e451985cb0b9209d406e80db06d2364c5444a338bb2027403349f194c606cc51949c593e2270c4ed89cf13be26344e289cb048205fc0fb80db009e020c34785d10c0539ee11882331cf311dc031819c9cef00e40fe8e5a9ceb10dc00b819c9ce712546b54e718c0a0622737c46904dd39b61ba8e6b80b20a22734c083091e0b12733c53f06ba1432732c46504d1142630086bf0a11398e17f86429cc308c40f542658086099272ec0470c8539161198e5c914f08cc453461589da036c73081e51c8a1852730c21d1b6303f46d8850c9cbf13dc0f44e5d811206a272dc0fd1a7a1a3a72cc46305f6098272bc29908d2013c13a4e5588ca099a729c0391c8d39461488469176d393e272823303b939361ba8d949c971194724c2ab04cd391e6c481889c8b17c407e4e438d7e1802720c5b91c7f05c46ea44fb89fe13ea71ecbed194a080c6104e3b88ca34ea71cc113083216541c44e378b9217ac07e4d678166359a709c1730162384c20b4e3580d2354c0c440b5816a02dc0134e338b7638c26fbc1731bed38c60b984169c5f046c1c54e2d8a36151a715cbb10dc232ec1748cf081d303b4074816e9c53064c0e94e01836213347004e2789aa031418d4e09821638226e8c1a31ba138961138e23047536e60ba81a30aba04c46dc82271c4718843154e218112387e24b81b09aef35dc0e04e1d82ea36e2254c3ed095120c610c88309c3713dc28b4df18d4a37c270cc5e50199385670a813903cd38560f58e1503d1385e24f81ae9c2b13fc1e74e13861e384633086969c1f07846af461b8216186a706c0e303cd382e08983888c371004115851f03c2082c30d86e69b07068c6c14e098a3e082a2e9c11317a5077e115861f0ba6089408381df0425381e2e686389c0b010402a80269c07010c1314e01894234c2164c563059137fe2e38d849bfb12e42724dfb885e10fc28b4df98b3e1392349c6810d2537de05880cc9beb379412b4133826604d40134df38956136a32fc6810cbd37c636084da9bdf119428b48d5898602bc34886970c1604643628d8311aa03322eac1310aba17526e7c5290b5d36ee15d8d67898a0c3a27dc4fb0b5d34a626281c091ab06dc26d48d38906233e2e685fc919313b434f48c18c621a6420b48b9815e0332458c5c70835229e24b81aa87ef1194691409b8136076c1fb482b881234a21fbc09b1056171c1fb486182e202746ea482b90562184469464f8c9e1a5a44ac1051b9d218645385bb02e636e43188699082e0e3431385e7013616fc43088c101623754067809d00ca359c45c88b109720ad4272826b097e0c42430c09b02e6229c6dc86290c3e36dc1ea85bb112a22e404e8dd703ae218244ac895013612a446781d70aba04c443081a3044d026e04d80b98b820fda04dc8d3114e05d46db809b1b7622e204dc8d511a616dc45381751b8218c434c84170c52182c44a809b014a02e46b388b100f6035a04dc8d511a620ac45381751b6e0f542db809b118212a446783d7119112a62b181370591026e6e0862f0d8a18c431385e7098202c418884db09ba375406784a901361bb219ec0a500f60cf26f6c1751b6d35ee6bd84da9bd70ae41874de9808e098a1fac5c107e9379e0c48de58c0a19026f1c5e5082d378630585e09bbf157415d83c49bbb02cc1884ddb8222084a6ecc0b106220a6426e4dd7815e375611d8dbd0199374e36584da973b06e45ce4dd1826215741134b9f973e06e463c4dcf8206009a6e6c167024d372e08882149b93118c1304dc79b7a08ea1fbc3f708350fd61fa841a9b8b04dc1e84dc388ee0a22164c2c907a116160b980b10982136c36486990bce189c20b80cf06220e34032826b055d137e13c831689b3137c2c284d89b8316e411d40b9815602e443084c31b7f068c0e04dbd8bce18c20ddc1750b7608ec3158609037606f41758db69b770f744644db98b7608ea6dbc5bb0476358420a4d918ac60f426c6c4c104da0c42365c6330d9536161d98d369af7357420b4d67873623226b2c14b0835358e20a8d5d8d321b220e1c4c50385356e335863c9aaf059c0954d4d8bca033a02ac05300aa05ba68fcd1f1b0117a606684db0bd21b2a693c4cb0635349635f842a999f132c2724bd384f20e225e0c0b1019d1bc6077850103d9074611981d08ddf113c69245d587b21752339c51b0ce51bb614c8d908dd716cc6c246e988aa3532372c2291ac51b8e6b38d6487870ffc1e146e185c6333a36dc031178115862b08d5c8daf08bc5e946d1847e3632363c23f1af51a6e1208d268d1f05e46ab46718076356a070c18301c1078e0bf81e2838308bc0e042c784860b1a31ac1711a3510561fe841484df09041374275848209d20c8c17b032106360bd818c831f05ec0c741c3845e070a161c2430585088e1158222831305e40c44239845208e211bc229046d08d6114823484ab08fc12a4253847e094a12cc23f04b10cb6122832c84e309041384273848209ca13bc24104ed0ca612283288657091419543c587fe0f12187c403061d17d631a85f48c6718d4319461b8c6a186a2f4c6350bd1057634d815c8cc71a6c33846278d36198a2f3c69b0bcd)) (q (ReplayFast.packedGroup 6 0x15045c249cb9386037453349c3840608045c249ad935a03745c88e77175d26b668681b918912636602898d1347344c62881b917ad2636217844b085a00a44c68c4f16fa2f5410189ad09d60374014800f001a0cb4197836907760a241698ce319e6013c04089a2931b26345e449ad9ce219ba4d1c20302f203741228e36931b06e4622461382260e122ebc5311c5d13be1e38d9883cb117c0f1c03d0311069651b89ad034a29f44eb8a05007207dc06d81e3157e26340f285fb145a06220f2c05702da08cc303861303ca109c27384ef03222aec025804d00a2268c558803f01aa0aa41ba81dd066a364c14285d715a126364d68a7d00ae081c54c41e3871a05a409441a5946e26b402b8169007a117c4ff89cf138607dc06d81a51396274c10381890bf6181c30981e5084e139c277819113d2012c0268051131a276c094823305520dd41448d93086e007c0d841a583ee2b7c06d81f708be00f41a7836106b60d944f489ef13da27dc27a89d300ae081c0c485fb0c0e184c69681e503c610a4213818d03220694025804d00a226344ed82a906ea0a1419a830d07760f1c16389de93ff283c4ff8a0106c20d94546857f152927fe50789ff140628741b08a18943b283c4ff8a0314322c841b2857f1651280e50e805708d6117c01e8a03040e07c40c485fb0c0e184c0c68191000e068c0f14a1d86c20d94587857f0afa06d459149ff9c8a27fc1b0836514de15fc53b4a0f9c8a283c4ff8e4515d22972507ca85143a283c50f8adf88be00f456f4a9388be00f46f34a1f83f207dc50f4a1d836a15f450e8a9315d3117c01e81f715bf062406d8d88958b036c07b46df8c661b7a55ac6410be603e2556c3bd065d299e2f980fc935b28dc5168ac514ce26b47308a19162e2ab401e8ab4955b398458b834f01ba00f45568e4695bb0044568c01f01512b2e00b80a8955b08c40fe81e909ee2ab255ac20315692b164d68ac4956b06241a880dd1b112aa6275850e94cf08c47064a619ce21b52527c057031606824d6c2311c1a26b24f9c5410a1926b65078ab5135a00f43478e6115e6180c2f880dd069e03fa4d6c231040607a427b8b0e934f0be473949958c0a1a3a02bca4f00ae265454249918532156202bca37149e264402b89e300cf06cc5334057946e019c527899100ae0bfc58481b514cd07d62a2848280cf293c0cf8aa9156a293c51b8b0108a6015c16b8e7b134e09544d686410c0a293c4c88aa9146e2c042298e7b00ce1a3c53081f5036a27ca554ca4f033e28dc01789ac953b16b42cd8e4e951f11a42404a7189ea364a522c1891bca0952520c1ff03111a6e018869a934f0a4414f89a6932308c411981ab1cea06a202bc057132228b6520845308a228b2520cac508be29024c8ca4f00ae2642514c42d086e12f24dcc4951ae5267e1e38334932326440fa899f0afa29045228acb01361504514499f932207d473d859b0b5229c44cf8add15be154473d809b0a822a724cfc9951552267c5948a8f007a062430185f10bba18fc5688293051e26e458e81231ab22862568c25706ca0d6450c8b1d024615644dc4acb8b3616a42a849bf86ca36ca4dec03d137a06224cfc291007a166c2d485510136067c51389bf0a82267a554c59b0b522b145658a990aa22a262a0809a94f700e471a4a718afa2642531c299144f013c71a41f5932a298c5138a2903ea15f45224a6394c629c40f8857d155929c64ca857d1529298e4ca81f903fe29ea519c8cf08fd26f62fe85cd1ca126ae6fa8188932326444d549b7869e361a4d5c233132a289c54989ab086e06d451949ab846208cc0ce8017036a2a224cac231046607a40f38439003206724c8c991158a2904593819f137239ec56e8293007a265457482db0d8e1904302818903e22aa24cdc0890361265653181b514e126464c889951336067c4de499b933626dc0cf89aa936f298c0cf89b693370ae42d185ad046208cc4cd84370946067400b81a8933708cc0da81ab033e266a4cac991033e26524c8c9911cf62b424c8c991146d2bae0188aea93232ad4033829913221b1a033c02f08d20a6402782330c8218e42ef85cd00ce120406484d703b92646017899116120ba4575868f03ee06d44ff814513952bae14c8a73809e354a4f9c68f036607dc4f98145143926464c88a6315d60b7472289f294c708cc4e2c4a1012a06c24c8c2e905b62644044809513bd264611981a88d3719042ef806880af293c73d823104662644216844b085e10c42328463033a012c00b801900ae06c44e28e810d36291459581b514ed1a6e11881ef046606c434d8a2714ba06d4549469b95a22c0412084ed02fe0a3411981b108d23a0c2e5869f1cfa1a6c539830d09160b445314e838bf628dc01781f90d1d39f623482411cf93a065278991046608c4216819d001a098a73fce430dd139f62e5869f0d36123c246830d05a22baa4e2c9bd132a26de0da899a9367233c2404991949e271473f89b70b5239ec0b4838d071208c41198643001a00440248043033a26444d384391b2626cc1b5834512a926de5278e7f136e05a413082ab1cf926de0cf89b69cff01940b48e7d8c86012409249c5938a293a469c45311a61a3a6a9cd5300d1396e20180b302b92a260d48a5c946706ac52e49f181b607dc72d49c59cf616b40b682310466) (q (ReplayFast.packedGroup 6 0x95c31c85cd090614d45948da6857b03d413ac145142509ce20484071b2e0cdc21880111a4509a60008256845b0dac57b40f581ea09a4116827303fa2a6c50c834f154909ce11682690072114c07a89f304e609d453189a484eb286401c8453069e0a4451389b484e708b450c826908a627cc202840904ea0d6c1a78b15137a14d4139427581ea2ae2139c07d077108b613480f5045a2b341018acd0b32169c2a88a89153508b6134803908a603d407989f30bde1014204840708160d941ad8d9f163e093411683371b2e2a5c06c801f09ce10fc0fb82d515de26f429a83b904e601f44e0427388a605e4120804f031217ec2e585c90d3e0af4139426981ea09a45178365148d09a61348a19147909a607a834f145d03d607a84311b2e119457b8351162503d607a8e4915f60d741a28af714322c4a07ac9f3147e09a44d880f3165e2ac41278a3b009e0a641ea82410bde05e422985590dda17642ef85db0b961ad42fe827304ea12040c483930a3616c410181fd01ea151c2e486dd0cc60d9c191869f057a15fc5774a3f949628fc57f4a4b94322bfc524c3631625192e139864b0c0528fe1a58af6941705ac09349f3881610245298dad15a9277622981fd1cee001c53d49c98072277207ec0dd068a03f24ccc3510a1917be4cc846b08d217bc50581fd149117b62ed85ec935700e406e8e46935318ec4cac6bb095917be234846b0bde295c4ca8981139229544d489ab067e0d041a18a3f1496399452c49ab88d611a452a89a9149226545058a131302272402285ef14ae107c21389ab14962c8c5268a7714b227cc36686d50cca18140c48003065e0ef40a38a3e94ef05ac2328d2300fa04aa4d5c03d053626aa52ac995141e284a4cac16b0bde03cc09445ef8bde26544cc49a98812102c52a8dad15ad266623584691302284c0a289c8932b03cc6cd45ef93322a542348a7715ae048c4ca89a91502037420f80fd0bde18f454f8a4b1446095a4f9c41f084e27ca54fc2ab0b32169c7258ace935311a4235834f06a2292c7258a58933326644ca89a9150300e450549a9933226542d384690b32366c53b8a8100fa282c4f88da70aa228647258ad7069e292a4ccc46b08d2107c2338a0b0246266401781890c06177456a840908160a0c6be828d009601a24ccc409081626a46d68998949310242058a9f1b5a29224e4c4090816272259ac03d1355282e204840b141526461a382d913212cae03e82b09653048c1584b27880e102c04582d4964b011c6914b23880e102c1798d7895830a541488ac093c326044f349cd939a2afc4f04b2182e6347a34dc69b0d8d2bb657683bd163126064c08a3a963b13ac2864a75837206cc53a498193022afc0d98a6a95c30a7c363498193022b845864b0f83fe026a570c1b914752b6e28e86a4930316044c04a3188d61202511c29f05220a6c56a89b114ee2bea505c46b08d2288c6d68a3093fb05d42dd82391ac2104a193c5c9064e1a7a4c0c98114252656204840b08d611a44fe8dad141526065078af7132a2bfc4c0834916252b3e2a88da69303265457f8ae5077a26044ca8b05162615045514a4d8812102c2358469149a36b45674a778812102c53b4ad9816205cc559cde3019d292e204840b08d611a45258dad156526062cc85a70aa2260252dca0f15792606203898094af10242058a571b5a2b6252cc4090816296c6d68ae0947f1024205846b08d229646d68ada932b284c58e8995147e06e42be8b24932b2c3c50c85a116422c8c57b834713292c8e2be8ac9037228ba590c09906052c3e587857d15d92c7604c86770afa0c1a58bc4f701c7038c0f64b0f837228d2584c04708c6398a580cda30a912bce24582df077a0afa574c40908162ba22e7c5cf0c792ba602c82a705092b7e2318db495a30b7412c4abf880e102c04a84a105a92aee27b81ec95630bbc54cc40708160b3c166800f085e190a54ac409080e2812546c2e704b12a160b980b11ba929f60598d2894ef0aa44ff4a6f874a19ec31c4a67816613146bb4a5d8b6e3604516cd5d09b9287e3208a1d8bbe1562507c409080e283a50cc4f51b2d283e0728336940b093411649dd840606224e4c9dd1b5a2722501c4070816280624a82cc93ff016414249f78b8234da4f7c0631b8527b62e1855693d3381c24049df853611440fa49db889e399a0c7c051031d275e0d98b5a93a7274c0fc81fb1679274e59f82031695272e2e1854f138716942724995863e0f544ca49ad8ac60f2a4cac3cb077a0b844ab4991877a255a2f5c5f10da6143a196c49505a1097e25082d284bb011c021804908ca118c12f825d065a17ac4c88351179926462f58351189217ac1a881b91a1926360038068865b263419685eb8bd62e02337c46b009a063a2f5cc0703722f721b4c1f917d10cb6217844b085a00a4008800f001a26b42f58b5109d6037412281790406264459d866f065a0cbc1b483bb05120b4c59a8b3708d2122c2e7842a8cdf080c4ca866e932306e45bc45eb81ba112c4e189d3139610bc2168c1d03f617aa139c4690532013c13945eb9a8217ac332899093a710c40f6499189d60374196832f06d20eec14482d301fa17b42ed89d3132230e24e9c9d3053230d24e9c9350ab20b8c61949cf81ba272e1018e46938703744e18e471386272c27586d50a1a) (ReplayFast.packedGroup 6 0x330231dc3df0d1218ea60ac2d91779291622f803d14892f4601d803d17b92e365c68bd096e733dc66a829916e52eb65ce8c74973f16dc6b184da973b2e7c0da8b9c973f2e2c0db8c129693309c5d681b318c52cc65a48b30971b2e7c60a81b7171931360db81b918252d260db81b916912f4663c8bd103663132365cdc10d96356209dc13b065926de06e89b698fb115c2288c4e96ab114c22c845f19a12cce276850e928b0e4c4a24b31966606d45984b3b836631f24ebcb3b13ae2d525cfc1b5173d1406086812a81df14040774b4380722d0a6c4c4590311361e10e86e49afb0ebc6ba4cab824a04b408983b8984b32ac0dc8c249aef16dc6bb4d7b81d20cda6bbc4ab1af535ce0d18a7c96bf2d7c23e8a2c9abb16e411c4d598b72136a6a0c181034134a60ba8cbd8b76105c6b08e1c9763059c06b42af8492091c157489382be059c04b810c8dc32ec471586e105d60b9c65e48678de2175a340c3db0d011b7e36f8e2c90b7328429f8ca4907f3274680854119f920c60ba84168ba70ebc2e940ef81de0cea416c21f043a216a40fc21910cd193e327882d107d193e327821f043a207a327c83101350a8e32782a28787227c44988a10786227205dc0bb062d347e22c8a7a96eb2dd466b829919f934765ba8cc1053e33f2470c21f11c121ce1d0839710e5344e1d08397120d33ce043808502dd2d5e28d826d16ae0dca24dc49b0361338e15882b7075e0a2a65dc09102dd324600b8286842f041c10b4c87857633aa633c01b050d30ee03b8d188d03100c54b855d0d011aa625c85828d031a043544c33892212f24dac4d11369307e2898582983713d428b4c0b801a06725fdc3b513d92fae09b833a97cf031c0b743d187da0f425efccfd19820a4466b465f952e197c54d4bdb9942325c1488c9285db09441764bd787e237125dac5b3082d2df608d8216963f042c1b84b158b2e16942a849f393e62c7c5be8c5086d30da46248bdd03f630724e9c9d316292ebe5e4854117992e4659c8bc9053e2eca5bec1fb0406307a5bdc3db057632ea5b7ca2b18892d9e633829118c928ae5158c2887970f441e581391b252d7e2db841696b716dc2074b1f93e62f7a505ca0b163d2d5e0ac831096032ed45804b4f96a230a414f8c44969711a44694b47807a0962236c46d16f12cfe08d8214966f2de4684829919b511b6663829319b5063e236818e965f3194633829316b1274e4e98b4703ee2d7a416c82d04362082594c2fd04c52c7e61d8bdb03f6306a56bc5b315ad2c564e98b5695df2d445778c2896032dec5b78b6a95c305d45704aef852630d2327c64f082d2bae0168b4e95c316ec460c8c11a292b5e1d08b01082d2b460c98dca959f02240544ac1807e02a2558c059050d27a64f482548c2b080430a466387ae198a4f8c03913e126f622889bc94f707f453d4aad82e2375a339c3970ce526c60b989b0864700e41914aab806e2b422a3c34b0a8d2a3601b8a8c953f08bc72d4a9b816636ea54bc1311bbd2a060b888b894d705cc6db46eb87fa1baa36dc45f14d50eae1d58e3885930fb4164423f847e1b6a53cc0bb1a4d29de2038d1c94d700f412a4a6388d211ac62b4a5f88a22b8213ac35104e9296614e835b04ad295e1e382d283c711440f14a5587d622c2529c137079d29360fe820116ad292e0308284947f057c0a649e188de0a1a02ec05d02dd02de05b816e93ab28fc4ea89e1053233124eac9d516d128fe51f89d516cd28fe4f08cae94570a4461a4a2796722de40dc8b50943f036c729436986d207dc1018c8e86d30da46044a0b941607e40fb8bfa94172f9c1018c8693e727cc648820317d527ce0fc81f71815278614f829319b127565bb829116d9274627d81ec8c33042c28f821903c20dc430c8e08939f060412484770abd270626080b10c6218bc2f386270d8a376406749b5899a11224d8c0af1c323602372c5bb0dc9269605884c10621265e04481ae92f3165c2cf85828dbb16f42a74367868a0d741ad83671599198e1c783c30d26104213ac039139d09ce5778abf14f108b6155827281eb09d457d8a1915ee08b42ed89f304ea0a541b58a5304d6102450980f5127e067c15a45db81e62782116c22d1432176c4f98e6516462bfc3318af7077a2b92331caf70812101c1b5833f12f1176e13a8afa8a8f0374556422d93e609ac13a85471426283c529822d033e0aca116c5a70b32155c5608afb08122a8c2a2822d128d151e2a3819f14a5151e079827514150d9e50c8abc84eb09d455c89f306ce0a642a380f51476277455145478afa2c34509898114a628ec4f384650092348c0da8a6b01c210fc1db851686cf392c4d842758bb609d42a386630dba0d9c4f9829108a203d401d80dd131f2ad412b46dd8246284a2a3c9f308a200c42a389811426271c575818903e22c5c4e84547806227cc14884510a8d198e4f9829108a2263c4cb898100660c8c07a8df48bb709d451589d5037215f4555454781ea287c12b436784ea28644f58aa5130200cc4f9829108a203d412b86410c0a00cc51e832383fa062215eca19154909d613a82bd0afa27cc1488451007603d412b86410c0a290c0c481fd15550af64f9829108a2294c15e8323142600ec12b86410c0a28ec0c481fd036a297c04481c503510c8e51d829108a2093c13585ef007a)))) (q (q (ReplayFast.packedGroup 6 0x16162d885b3102d0ece16d8ce88567092c12689ac847b075c11e879f05661e6c2c2832584a21e9a159c325048e092403e83b3056516163cf87b50866110412384bd0956331a192c23d0f3e1c1418e87a30f6a091c3d885b7064a12ac2c243258e0a05cc260879b064a1ee41d5c3a116bd0c96382879b0bee1ea41268386847b1ed418e87a30e0a091c1248d6100ca0eac11e89d50f3508f6032823d076e0aba11ec28d0f6216dc0b984c10de608f43dc83f30f52146c1cb84171c261a5434886970cea197408c89a51bee013c040802b00d217643d385c902120c941b843f38492093408983af07090eae03283ab07660aba1d5c31d0f461ed43cd82490b820fcc20c83ab1b460e343d486c30f71358638287b5063a1e8c6b080b90f61358665a87ad016205cc06781190d2e36041eb87a6996b092c4a3431d89aa092412580c5063932c6124824b09960c725fcc24d07360e7c1c88819070e20125f8c5bb1c6635845ab4b7b848e09345fc825117e22dec3f587e707b60c846654b7b84a2091c125826d16f6200a5f8c2470492093465a8cb106962fc25fcc247049209343eb87cf0faa0c841368bf89caf132c18a4de19bee378453e4e118ee6175c3fb4deb83ae06c255dce231abd1bc655d86f101d634e22bbc3a10736249a1e4c5af0792373a2b5c5770ad616ba298c111042a11cc2988e6a854716dc23e83a10545363623985251cd5124e26589e083eb1b7c0fa44918922124c2d74be799e62f9a617c5bd0aad30b60fe835b0d412d565aa8bd5185e11346164c318a2614542244bf59b3e04a25dac4730a4a0a2a4dcc2f913712df648b839712252cd6228846b13d11a8622f8b3484bb098c12e8260870f044c29283b1070d17de05883951b1a38446dd43c38cfe0f0a2e8c173176912362988b7c83eb2fd4618417d88d607d203fc04f08d20914015844d02fa01fc24686a10bee19142e883251cad373e27e833a9b7b0f1c19d4db1876e2aa26a3c5271b95032e6de80ca90cf219c6a34a8d81b20cea341c35f151919863188627098202c46f580b10c6218bc2f386c5019a370c04c84a5060d0f162048dce82a70aec2ae8131152e0f1434181530cc20c3a36cc4eb01ba36c230dc2a71ca9032e065815301a115262d8862d0c5e1b64362861b0a911a4e0588e40882b0f6415d83c5882a1a4c1e245898b120892723c2f91c8d32ee0d4808d19753a3e26185b7145a36ea746c5b711aa36ea6dbc2ab1c05320e3cf879d004d0c2e1818db706152fd636f8c8303ee2fd2745c2e9188d358e0c18d62955301f40964a2394462c12530c45d14c22aa2744c0dd06a20cbe275832e9d0f36ec6b08d5c9d0b08cc26985ae87d317041f484189d0716fc2724e739ce60ab2740c46504c12f4e2cb859517a539ce7398642862f0c5418b85a502ce0e2a73ec59d0b261542354c5bf0d5139ee0248d229ab7116c6ad4e7586ea0f1c52b843f066939ce02182b492e714fc4b94e71806e0b0432882549cdf13842d7466d8cda1b4a736c2a91cd9123e20183ff0106123c16346879c561a1c1ef4e678996398e2e184e49cc314942a74e5b8c0617740004e4f854e098a723c08b008a02a2722c2f91c73022c0544e3784062cfa160c40307fe0b0271ac365040603ea1efc3ff07fa0f7a6adc34d04ae356c1ff840109d60ca2717c0191b2538b633e86489c57100c1ff848b057d389620184011cdd386633e83a4858302041604e0d9ab638261ff840101ba0caa343cd2d0d0d37d62e38cce9bcf013c1384de58a8a0a842434de389160b126efc2310a4e16ba12fc09504bd30660318c189bbb14942a84d17802600840544be59a2e067236fc6df040607e45f24c1988ee0a1a36fcbd903f6306227dc4fb03d113f627e84f90b5d13ce29485af09fa0e2a278c4f309e216ba11cc1710b6a1b7c11c41c38166070a460c5b902ea23026ecc5230a4211226ebc26b1c4d375624b89969ba7170c6d785210a2615426e1c4c109b52f4e13c8bd302ce0c6a6e0c1dd1a93031426a8d489b7716dc71846dd8b7a160a30dc58d09b901b628986dc80d7086430d400180da0004035467188b619c427685ea9b6f125416a4db388e616ba6d3c4631a45368e2e283b50831367e0828103046603040b781351129358e0c081d29a930c645df81d296af05c411d41df83be18a24e0c1710b72270411d46c3898216c423e84dd0d861b2433a8b569a7b091c12489d497af2f5c6024cdf8072062469e80f697f32fe466f836119612d5e3138b5699cf13d419a4c67887a319a668c4c10d9531f6024826298f3164c2ce85690aa12d7e2d88b5e98eb067c092414f834616e4261814f0382054c0ab8e24829f183430586210c52089c0a78dc08c2329f46b386270c21303e2cf859309ca077207ac0f5160926ae1da85c51a6d08de2dc8dd3046d040622f834f135503ee080800301f52f5e5f9829117ed29660168a5884eb117413a467387ae19ca5eac45f18f92eb62628ddc967f00bc34749478ac62f5a4a0c531167d0c9e1228326927f24fc4a0894d071e251a4a2c1b718c1094e2568d4904a5250649f839d128924fe4a08943072e24fa5cccb9d175a2f2c0d98c46970f2e1c0dc81b7181d2e1e5cc81b5170d2cee6278b3b17a9318e6318caf052a33124f0c05913c1318e147829b19b1309e5e28ce705ba) (ReplayFast.packedGroup 6 0x15741ff822b088a1a9434888310039103e2c2832507e615741ff822b00f21114124824d0ce60f5c20786910d4a147420a847d0a761dac2eb87c48a77091c12486fc882b11142e443f38aba0ffc11580790e2619cc1eb85d90a3a1054352869107e5105626084c30e1e0c7437b4325826215741ff822b00f211140b98dbb0d220c9428d866308290c962228dbb0d220ffc03c8249049a0c943fb85d70ee6147420ac6a50982130c3a187e4864b11146dd869107fe0f5c19284150a3a1a9426084c30fce0c743a34415888a36ec34881730ab61a9452e853b1d0e1eb411e872c864b11146dd869d0d2205cc124824d064a156c35285190716041c2fa80af016210522adc4c1098610563b7831d0e590c962228dbb0d2205cc28e86a50982130c192823d043a3a1a192c2490496093418b873e80ff1614115807904920934340807f0fa61f6c3ef87a90fae1c2c33983fd07ae15746c087570fa901fe03c824904960934192872700fe1ffc40b88110ce60c5c403407f864a1c9c18e8585045601e403f83ff0aba10542fb87810f2e164220ac55d07fe0c742c2822b00f21114124824b07b2103c34c84150c261a9a20ac51b0a3a1cb42ea85d880ff08ac03c8445048e0924125824d0ff220343a5875d0e360f741fe840f015e3a3c261817313621a4434b8b9f0c161a9408c82e305d207042ad80cf195a01fc65c43258b0a11141238415047a0c9426081530ff220343a5871b07ba05cc70989b1173e02646b644158b0a111420a81530ff22034408871b07ba103c0ba8e130d2e2e7c08c87c8864b205c40883250ea51a063bf87270eee1a043e184c1098a1d4a3e1c585088a054c3fc880d10220f745ad86970f2f1b146f9475d8492093428d851d0eb91dde2018585045601e42228249049a1f4c3ed87df0f521f5c33983d70aba1f543ab8b5a8d031dfc39384030b0a08ac03c8249049a08f434087d30fb61f7c3d487d70ce605d41eb855d0faa1bac3abc5d70d222b6c3b64681847a1dfc3938585088a10540a9880d102205d46bb41538d020f640a94681845601e42fb86810ff510562c584c1102e20440ba813108291c9e2c2822b00f211143f287ef0fe61fac1fe867307ae15743b7840f0a3a1a6435384c30e7e361c11e40798f2e111405c881900f21f843ab881b10020f745ad86910cfe1c9c125894710262a5c3bb4757849a1d5c53b88128eaf02e440c80790fc209243938a790fea20041ee8445003a104c348865d15361f0a393c7270172206403c87e110020f74222817308221a5c08c809d11721d5c18e8df70fe91f261718df68f47136c25286f280f30fe403c47778efe1fd203cc0b910320fb4399881b088a008c12387771b761c9c3bf80788eef1ddc34b86c5094a1ccc40d87a30172161426d473387f21cca136c26d19a90d361a68bcc8f8707643ab4309888a174434b811902e6091c12587c30e6e22e43d6809906121f223e1c4450ba21a743198e1d04790c2625c83088f73317c0fc8c7a8f5b05cc746476b8ed611f43bc477582e635322fbc249049a146c28e85f68edf0924126876f0bae1f9a2ecc249049a1762396c249049a1cb42eb87468ebb200c2eb87748c2712fc18a44458c260e341238249088a0ab43d687c6888b11141ca838f0eb91eb65fc87fa8f03130426187ef063a1d3a309c38d0c261e0239dc0b1015e1cea3c0c4450f5a0e441cc87808f5b1f0c1c989ab0f9511161c684450f591ec60ec871e8f5b1eb440287f7071a184c3e2839f135620223d6c7f7071a0e6c30987c48f370fe43ed475d8eba1f0a3a1c31d0e851e064d588008ebb0e34309c24704920ab2222c249049a184a108c52704210abe06e8cde846f005416b80230151061e123824b184d0096123824916020abc12382490eba00946598b6b185600bc0c38c95003a087c3768ccc804b0abc1248025186e1ee43d8875d1846007410f879b18950096157875d004a32240f881f903ee32a45f7857d194e06e40a28ba8804b0abc012875d046e075c0ed87370e0e1e0422284c50e2e1f023c0c01d03b61c1c0b88e1d046a1f1c3d6821f041a2fec3e54445815e007431886290bce182c0e081b3150108de15780250eba1f24222831d047a07540c987c10e0e1eb434984c1037208da222c2af004a111461d8706888b03240ee4025888a00940f78c890ed61d740f087808f732d4c5b182af0eba111401281f103da2d723d8c031007a2d4a3d6c219043e1dac6a387ca8f53130c260873b8e760c743e747a3898613043fa831d0ead1e7e6a782568f371144376470582e21c1406780ab19611c1631a8bc10e7d10ee1fc8300864b0f6432f401d803a1c141238249049602ec3d1843b0f3e251c3d682bb064a32da21dc2490e0a092c05d830b87da008c12383f900f30294185401d803a1e6c382877f048e10ec03c8ce287db0fb4159477f8492092c05d4705847a077400e8015004a008c3828c8307f2007400a802500461c14641873389721dda382c7a901721ec4382823d0e6602746f081a30efd1ed60b980cc8f531c5c3d147a78b8615423bbc24704960c0238bc2490496395a37ec07b056108f60ea823c8de7091c12580a507f20c22361c4bd1ae117de3bb85d71009176637e85d70e2d0fce2d9840f07420e5c38383f30e2d1726516840e8b0b161440c85b71035)) (q (ReplayFast.packedGroup 6 0x179c1ea8233003610f40c183210156358c25f85ab0d9613742558b9d0f9a02640a080d100ca0a840b787bf056a0a2c1c18a7705650c860b985bb019237b470e8cbd071a0c5c31786c50c62179c1ea81831c82033c430809900ca1f345cc8b9d09b20a843df82b705e2251c159c2b307ae1fa218ec31d03ae02c42dd822902e60ff41198185030637b470e8cbd1c7e18c404c85e70c4e2e645e0857d00ca1d941b4813f0642358c25f85ab061e05bc15c8107128e05741e0880e8643059c1c6812a863b092c0eb87f0862f18c431385e707aa1a4c4e08cd10cc22f044d282eb00ca09ac15a87ba849b0934123824b0fda075c40a81d50f5e1c740b884c103061a4c62686ca8617060c184cd05188606d463842ed87ba1c42164c5bf1bf907ce60e8c2103e62f72159c7110cc21f8a128c1711ab909361fa824703aa091c68b81d704a1092e06284d51ac5091e123824d0e9a17046b24247848e092c128c443086a12f4176424d8e62091c12687388497091c39c873104961d34126cded07ba1d02125c24b0b0222c2125c2ed048e076c68b424785661cc4394824d046a18c434c80b90e9a091c128824b0e69094639882511c660b22128c39b0e81091e05c874d0e520934398875104a21cd4123874084a31d44394824d0e620acc11a862f0d8a094425283090e7a0cf40c08dc0861313046ac425184a20bb60c18b988593076c37a425184a21cc405286f505661ca412682350c52187c31885e7030a1cbc0a08099030237dc39e82c90e92383c395848d0e8a198c3a042bb8b7e333a159c73102ea0942136c1db0979094605c874c849b1cc40c0821f04321d546a3872a84970604105c07d034107860f085890415092600a8105112a02d404f80d6848f0e6c46040b3816638ca11ec37513dd06c600a85c31b51061e2a5854d0b5d054e21289a880ff27bc29840798076263a012c45b04ad008e3328546803b147c2074015847a0aec2228023002a032411e8079004a019400e80a9030e09b200ec23d04921ccc00e8171088a01fa03cc23d003a05c4124844500f201fe65e881680f31ccc11e80c900460054054807907aa0c24032826d02a601fc032801d088a008c220824703ae06c438285e30232196c34b8e330ff602741288b8705d9054e00a80230152054a03cc23d05660c2400a80c9004602a403c84330882091c125824d00ca048c1c3826d0dc212f400e807f088a1c5c5f88b7b0ff509b600e8171088a1f6c39d8d4d1c65092618580b9003a05c42228cbd0192135c21980230882091c00a824b04921f6c05486c28493032426b83ed101a01e41268387100a01fc12487fb0642077418e826d0fdd0c2e11e82bb85761c7c03b83099a7a01fa15dc01d088a34a211ec9ab00f101fe03f853b00fe01e400e844500ee00941da8d290f8d01fe03f801d00f208f41da87c7088a2fc4383423d803a1114012806500f208f44d587c6847b1c1c0b884450b76105c11e86970f82046418e86350e6d08f60588ab2846f2cc44eb40bb8b860772059c5e50c6901e603c807f848e0924595407980f208dc3bf830a80f302e405d807900fe1f1c3de870707f20c2203fc0bb00fe1e14059807f0e02092c4a380b900fe091c12482bb047a02644ea80650f121e443c6879507ae2c8215dc0bb00fe12e43c2423d88661104123824b097a0fe41814237817601fc3c240bb817608f4123824b049a32dc672834f068e2ff40a48ce8817732d405d871700fe1e1c03f82bb0f1902ee05d807f0f2902ee05d82d702a710cc220824704961b0a05dc2d7004600540548153046e15ec03f8249049602ec4a3824b0f1a1e1c2558c86846f01fc11e8153046e092412580bb128e051c3c687870496093415d8ced17fa0d446724153856608f403f878d07b6054c18b8247049609346778ccb05b6343a18bc23d00fe0acc3c683db06421e2c255824b062e33c20a9c2d702a50c5e124824b049a0aec18b8786847b1e2403fccb500fd08ee1bf853284572ecc1a68bc280ff02e403f41538866110425e407f80f201fc0a987f9101a16cc11587d709721c5c3f5823b0de61c6a11dc4451c621a4434e860b0c662d5c11e8d730e9508ae1ee8ded0039054e0a9807f04560074192844508261a4433f83f3152e1c5c11d43f3864a01e42228249049a1f4c33987d50bae10543b6432587ae0f643e9423b80f211143f286730ab5054e115807f0fb608ec03c85b50ff60f6c38b87ef152e054c34284c50c661d3c5ab87b084771f6c3fd83db047a1d3c38b865f0fdd08ae399807e8167091c125843a80ff01e4124824b049a161403f80b30ffe205c408867307ae201c2eb8779045608ec11e8753098a0c5c3f9423b888a1052115c249049a19cc40385d70ef214742ae83fd07ae08ac12586a50d221bac0b9831706161c8a059c07f0b0a1114192880d01661fac18e877f0e961eb438d40b387e6182c26080b3088a20c434e863302ea08ea059c23d0e9602cc6df43f38982111434886c11b761e8c38d43258b0a08ac03c83ff0aba0c942fb87810d4a1644360860f07e60b5c3cd87ef048e092c18084a51b85103e1908b1e87e70c743bf874f1b061c7a192c58500f2111419283f30efe103c26084c30fca1cfc33983d7047a156e3b78415843a27f2207c58500f20924126840f082a146c28e8e10882b) (q (ReplayFast.packedGroup 6 0x1ac1ea8165029e05340528099080a101c10881d912fd08460ea806b07aa05940a7814d014a0264202840b077a0efc1e081df03ea0842111c6250bce37da108c89d040608260fe82bd155d07d62dd81f511762a1441241f583fa07dc68a86310c52179c30f8d5f11f637dc41941df90a6231c0fe81f711fe248c11281711c4608d20ecc407081625bc42880b1037624820eac14f1425070e2298cde838300e446941778aa20ee20aec14f1492284a0acc39912f5054627384eb09da365c545414f828a176a035c14f080a05dc45b8407081207045028151080a05dc0a7896500d6102c0ae8d7915da05640da81d5077a070c53241d5880e10245028a6d038702240eb81a8838305441ea85a10b32160c203840919ce0544202840702ee053c4b281c102bb05740e18abf14ea290c0db8a2483872bb40dc8158838310142038177029e25942058d7902b207041de8a8b028a07dc50a41c1950605140fb8a0c82bb27d44e389eb036a0ef44e641518afa05420acca35077a28f20a8c40502ee053c0358151122e10142d3821f0f4e25aa0a8c40502ee053c2038965038210244b083fb0b4e05740ac81510216239c48b88f9046a15740ef415d880a05dc0a7840712ca05740e0c13111f105760a7840502ee01ac48b815d02e2076c426415d84521014205895307f608d43188a9f02ba21ec05881d91099053e551806b02ee169c203814f03860f5c488821f043225740e088e28387169c2038915043e08644b388e503831e9c6a3818b01e9053e45a83d7116501ae0bb814f00d605dc204840707ae257c242891480d710242d384070816256c4aa895712a222cc48888f70b6e13042ae8db900d621e456888e2829f10144b489170b72101420589530982101c4b2840912c2169c45b88f90aba01ac0a788e715a221ea0d1c43f086212f20bbc17715ca0b6455c81a302ee2b941708b0913cd05de5018176837b003456541a382ee2c3416f8ae482ef101c2058d79153205dc56482eb13b105de17282e713e905d628f8b1e82af138c737412f896212dc1bf40d1896612ec22040c988b60d7c17285cf0da1004e00986f9002603443ad80c90b7602e43b140c996ae18a430f801b015e1d646e88761095221843af4013842204bc0c281810192004c0ab833d043e083c3bd4157840a086c0bb4013830a10d40c0801302ae1e9c0d0855500fa36340918a0b13e6348c0fa82910f3208643b440c9803608442df80c9017205d40d186ff0efa091c3c741bb8b7638fa0bac2110b7e032406884cb025e05d41648d1682eb06140c18b95174607e45c140c9842203446678175042204bc25280b9097203240dd809d0fb106ee00d80af03063874314862b0c16187c304809d0f06068c0de81c10b16088c0fc8c7682eb0844097801b030a060c38185bf02ea02e425c85810dfe1c7438481a303760bb43dc41758e06084406881c302ea37d438e41c38e0604bc11a86290c3e006c0df86ff1ba21c6460783f10b0505de3bd82190f6d04be22384350a2e084406885c30afa333a068c01b01a2135c10440d189b202e400d80d10e1a1c743818e1d0c62189c6b382b90036251c37f8db90e31034600d84dd01a21fb43c781a30c2229f415c860d128e18846e8880a81a3006c05781830b762ab404c80d110c21f3425c8b9881a3006c2dd8aad1c3a18c42f38635005618a430586271bda34a42628d67175a29f40e182e1010203441df84da81a30a5c02782431c3a18cc2dd817307fa006c057822f02ee1b9c1b68d550c9a191c00586551cd204bc1eb80d103aa1dc226ec01b0f421df40d1861114fa0ae430689470c4237443d544db9ace2eb453e82971cd2287432c44d981721fc440a801b0f661e4c70e81a314cd049e086812680c322b4457838f11550176030805c899f04cc0a644c38b2637e2246c0c3004d028e04f80a3021909b6045804705e602a4231849504d9121e4338c19128109260818248890b0e3c694446f890e107c242444988de36ca00ac01517e9111600a8c30826700540994443802a374a220c0151bb110ee00a8d9e886700542804415802a224a209c015136902d600a80b4881f005444a43f5802a133a1f9c0151c090fb600a8dae87a300546d24387802a35fa1c1c0150abd043600a810c822f005408b4027802a009a1bfc01508910d365e98d84867b06140c0820f0ecd0c9616e8e70864305d4743431d88a6290218bc5bb10610c3e2b183d08617116c34142b388a60c8a036c52100d909360448e16818300540df801b0181092e22b84ac848f16ec556421787f20c1a068c3fd003608bc0c281810b763874318862902ba03443524211803608260df81dc83c3076c3ee41d58c52182c318822f015e05c436b820902b9055e0c281810421034628c8216819302743ce401b849a091c00d81d50e06075c39086ff04961c342608175030a060465e8e1d0c5a18c431486170c4e187c06486fb091a1c541cb8d470e490326125870d0192055c0ac86f904320782064c30f0572251c37c8e0f0e31006e00d824d048e092c0eb87b30f4202c426081730306034425284ab173a1e7404c83f9019a0c2c2f0865d0191034605884c10b6e05cc26d8b9f0d92189c064c30f0572251c3d583d70f49006e1268247063a05cc2dd824b019237b470e8cbd071a0c5c31786c50c62) (ReplayFast.packedGroup 6 0x6d40dc8ba08aaf154472585568c1f07fc350425388ae0d7c129460d96b206d45a840df821a009c06f81288c1306e45dc45f7916e27f444c45f589da31222f7c1b9189517ae5c781b7182d178e5a48945170a06d45cb45db927237b448045d9833616620d5c1ab035210dc6484599895e12d41c185988963062c02b856d0961175e4808ae11271137626e843b887607fc60445d58a5e376a024c0491b4d173e04881ae8b9316a40b483888947167425145c59926150466445c18b7e14a40bb447588ea1544293819c8947128c2974529870e0a2429483ec8b7308bc6c945af8ada161202ec05d0511145e1168517085a14ca2d5c1f50451169e1e583348b4312bc2df84b50ada166629781768b270f14296837e889311244984591888a2c522c5cd0d0a8234222c4c0e91b2516161c382868a5f14bc295837e8ad70dec6d64563835e10fc0f7449d893a05da1b6cbb917660a445e440f186da03c22b0c56d0af205da2afc8d7043624322aec0370989156e2f580fe8aa7045c525454f96ce31ca2a6c375050914ee22085508a3b047c0b74519975e2e9a280c2b106fa0ada27ec53305d913ee69a8d708127024c19644f3876e14ca278c4270901137621d8bdc89b70d9410186a089b3150418e88cf08dd077e22081de85ff011c17f80a8898b11444f444b7824205ba11ac235015112c60fa819c895327b42aa846108811246099816e890b0e0c2c14471821a04a2224c21b11b9111e10e809a887707f41008c48885711744e4440b9c5a0e8a204c67d07450fee1fd8409177606cc6344409836a06e45cd440789d6151a0ddc4550916090c1de84eb0d4610ac32a866b037507560ea83a10732232a202c40503fa07c45f4440597da07dc63f43fb971230e40db8c1087e70e5444f40d798c62f7a05ac0b501ad0f9e1198113048e20ac092807302650f3e152823c8793117c5a343c18182074a1d4c1c51389017e02f805b02dd0e4e14f86a085a300cc6a142cf92820ce2035c2d1059e12741e7405d80d601721c3c06b0891055e0358156830f01ac0c3436d80d613ea1b5c06b17cd0d9e0358490868701ac1e4433d80d6373a176c06b0ad50056035801485d701ac65d42bd80d63a1214bc06b1af509ce03584f2849701ac4e8424780d610ea11ac06b19e508be03584fc845b01ac278422980d62f92113c06b1bbd02de03580b681d301ac074422380d60fca02ac06b00a9074603581d083f701ac2b041f580d611c20efc06b070d037e03580de82ef01ac2d7416f80d605ba0a8ca3f0251053e220855281eb0c6470040a58b8a0ea4730406b814a288c03540a5814a2bec035814f160a114409181de814b2c14035829b014a28ec111806a814b01ac12781fb06820292035c14f00d62bfc55c80430d5a2ae40358aff044e0bbc0bb80f516262c345728afb08aa122c0fa815115ed05de55c80f5029e166420284090b4e0aac0bb41f581ea2ae4589814f15d22b541b58343160a0e3407a8b130b3210242d3853f0a9e25f20a8c14f15d22b5412081f5141e2a541168a1302a22a1c57d817f160a17bc69289da844f2ae42cc80f50b4e089c2a781f5160a08a4589853f013508a655c8afb044f36dc0a741d5915e0e5c45640fd872a25f207acab91432053c7258af715f6053c5748ad5029e01ac57f8e650086119469189e7130200cc07a828d03ea075432685f301f908960038cde829f053c6cd422383ea1a82109cd53167d077e50981f5136e2bdc50c8a951626077c5434211873a0e4c4654209918e0e5c46141fb86ce07ec5668a210682283c58d41fb86ce0d641a18a5b1411077e22d81de83f310e428b41f5954607d40358aff0afe07e4523820113f507e60fe81ff144107d60fa806b15fe03cc4c081f903fe051c4fc41f981e626040358aff028e271a0fac06b0afe2bfa0efc1fb137d059622f81fd02c9076658b814c83ab0dac6aa41bb9bc60024197416b88ba07e4599416595262d1a0aec1fb0ce104c6228803b04b1029650c8af680d705ac57280a502ba05ac0ea806b07aa05940a7814d05ae102c55f89b9164e2c8c21f8d97026228ec0dd80dd14da06d458c41bb8076117c5a386410be603fc1018273036a2cb2098cacd157a09d451740a582d607541ea8165029e053450c80a506960d845738b23157902961ea8165029e05340b5806b014a0be457240a587aa05940a7814d03aa01ac0528099081606ec0ec8a3b03ea2c3404c81d9081606d4479883b123a15740988223044d06ee0b581d500d60f540b2814f029a029404c82d7080a101c205885312e225fc1f3868b11fe248c35e855d02621a4c0ef8a3514862c9c5918489049628ba0b5ca3b03aa08441ab834b00d60f540b2814f029a029404c81bb041205ac20284090b4e101c47a892d1252228c0fe81f71abe188c33a801d04262372104c357069601ac0b584050812169c2038209105221540fe88350c3220bc109c213140a2a92104c5ab080a05c411280b10d2638fc06685b5023218bc11a81fd04122342112c405080e102c4ba88bf03fa07dc47e8abb0469082625c8e63013506ee0ea821106ae01ac1ea8165029e0534052840707ae06ec41381fd15c220f20ddc3d703aa0d5c203840b037622f40fe8ae1123d06ee1ea8165029e053404c80b103760f5c0ea834b06c6101c10488a08423))))) (q (q (q (ReplayFast.packedGroup 6 0x18603086ea844701dc009822308651ce60e281a082c7057c0b182ea8d27125439c437f86fe0fd434943cd89d6266211ac167079a08d401f8dcc8e93035c55886fe8e8f0bc46e4474582ce04a23a1c849108a0e5c423474188ca2c9239fc0e7050d1cf672d82b28e77080c530473988c60bc425e473788c6392239ac52709391cce03b81dc8197032c12844df891a137a38fc71f08b23422398c0130022006456e84ce84230984131842d0421121621b842f1bf61212356c1dd03960682078c6ad01e106460c8816e8e5f39f42c1450988ba07fc28481888e5b39ac3914041808204a2394c1610e511cae73982608e1719cc0f6801f00a515262a482508ab713b406d855a8aa3154427285210a4604ba23cc1b918410ece310842a8723331c65b82df1985056617283b281fb056449f80fd0721023608281030306009c099808c873f39e41cf819c80a7014c063438388f20e0a2c6c58d15ad1c26384870a8b13312468681b91799158e6828bc70372310a27ec299177106461bc8588814711ac0c8407780ee293c051438f8372316a124cded1131082622486d904120e741c740a380ee028a05bc42d0ac502d60d18a2909f9028e6a080a3020a040c12480b5021e04f405b47298b9e074a393c38705111c8622c87208e4b238c4ae821d12211b4663b81b5189117ae2328e7a8ac7062c02b8d331b3a08a20fcc9411a8e0ee2073c42d03f1024604880e70ac50e2e368838a888f086410f88f0880b111c44843fb822604a20f9c40503e508061008a88846f17ac11b829907f51c8e4f781a08e431c7c627845518a11c7e229844f089a314a308c8a50dca23421f9c3f3112d152623e85488bd72cec2f5861116751c766228d09036a31ca1e5c3cb02751c6e5c58bcd04062e021e6c045046901ae03583cc8c331864614422f845e14ca15ec44508820af2388c7111145104e04784128b3303741a58e52866717744c64231846216620ddc2df037504e609c833288f3134423c4693817a1a4a0f0c1e100251c6600981db0ff914a62ca85288a2f165428b45998b7e16620ddc3490375094e17282528e2f39e415a4197832e074a38acadd03dd1c4e0c981dc8df7073c0ee43db87b61bec46346f783262502368c5950ded0e3e1c786d08e2305cc41045c5813616b641f885b0a861514685427b8b8a33120b6c16d0b5a34c209ac27b09a20c5204bc135012d1c26384836306922ffa387c64303ea302a386c70d006700cc01c8b8a8e1b2f7401a8b808e171c2467a835118051c266048cfb0696341a31ac63505611c1e018803b16791c164f78d3f1cf11c0e1ba83388e030dd46d646ff9a3a1bfc14d82a116d11bfe662829d16ed123605f848c8c43390c285439f80b60c6a09dc13b14010e461cf8391131111e613f847887970cd46c9862107951bf61178d948df723141ec88b287b70f6c45a83d7116d0f6e1ee83db119905660ac893e8cb7196c61446f9806e2e2a37bc59d0b4a16a42c9415981fa056237ac40f02491bce2638e628dd722bc69488968dcf05246d046d98dce1b6410f821911d11b9e36c88db0436249a360c8af129a087c484404d809a11ac36044498892026c451821d111d1b864b5839912c11b6604d889d043a2232139c11304e50236046851c8da323b410c892a8893112410c821f11dd14be2978dca8d93013c68f455f8abe1b2404d46cb836a2f8a364c88b043a225a2ffc9950bfd043605380a102191b1667c834f180d16465e1834f17010d0e1bb834288db11b459781b515dd13262b48186898f076c00984c709921642361c08f05a509560a4897882a709540a984c48d83338424046bd96ca080c5a046ad845e0cd2108c00d0511082604d821104111a9e63e812c8d4b30945d546a3927e1a764868d2912991a4e0d381d28413082404d46858a5e0852341c3bb1519031626a80c48d03310467f81b518dd031606281d28a6705dc1c38532859f0b3c0f5451181ce07ba204c63d0a7e1022285c5110846142a24dc0890393072424d467f98c2328c0da8c208ce7039c0f6467197920a445dc4663990a32041488c8a8bdf2f3c2f78d108cb70a6c6224625987e0d3c5ee45778aee196c312465f988a2f240dc8d088cbb070460342e3987a0b8c62345f58bea307232dc2e7182918d618c8dac894705040b740eb8b4a128a073c0e701d518ce52b843f1b79126624c82d2893b16f42a8449989321272317c3c7066d18965d982e1196d14ee2de853a89f7389c27d459f8b7a1892209c413063515c62cf831a86cf11842b883670979154e633855282bb0d940ae462b808e2ca2097c62b025d0d361d3834c8c57076c009433b878e0bbc21782d3003e01ee218833a80eb01d4038807b0026009a0fac18b03e918a61a886d8838311ac0e044fb85ae13ea2ecc4dd1c7915de6748bc705ba330a2afc55f04322382075c0eb02dd05660ac898487db15dc486839d12090e6e206893f01fb0e6c1d080fc878b14946174383896a16fc1f68383078906062df818b00ae06042ec45938b2605da312c441029e15940bb40a3824a028c5d841f580ae07d20d8c9cb0a2a06c202ec38700b9188e14c8b508c43007c196461f94661a3a30ccbb303663192296c9370c3224ea23cc52d08f10cce1998d3884cb118c1324619872e24e230bc5951385184e01e8b348c23) (ReplayFast.packedGroup 6 0xffc20083fd092a1a4c0ed85bf00262c0c0a7853f02ba09b41f482cd04f2261a136c96b013a21620aec4630e55055616e8ab704da2c4422d82e102aa0d7c0ae42e785222c0a170c02913c909b61368ae2819b10041fe80cc85bb09b40148b1108c6279457182dd1cb22bf216ec3ff07fa0b8416086570d1639ec508836307c109b60148b1113ca09b43a38ab684db056c0aec58115f9056e1ff83fd06160b9c1af863a82ab0b741608651155503d622d850c804b0a440128d4f1c49033614d8409004900a603b80cd00520264252858f07fe05540ad858707fa02e44a3898b0bd2215a014c0cd01ea2c4424a826d1372269c27e8e471c8a0be425e80290346112c1f880b903ba03140c9871502ba2b0c36f8a0714fe0d8c2ad415d96220bfc1ec83b51436057454843d996220ff44e989a11326267430a88a2876b0ffc1fe829f047e18f431c86bf0d1617341f186ef0a822a9a17fc35f06ca285a0d6c2911c4903365848a39156e2c0c07a8a69162200f406681ad15c6123c32c8605063a2a820d6ca55134d033655b81db16220ff4066814b15fa0d7c42940cd8132075c0ad8155019a17843058ab709c6135c550803d16222c0c227858f07fa07fc2a0821f137a11ac5698a510dae018c23a888681eb38840eb8b11094a026403b80b9076a022417f8497156e06b407a84fd1c8e26bc508836514722c0c1018392876b163c201815502b6161c1fe884f0bd225da1cfc2db1c550cd61f583348623130c6a842c9876e155215ac19d1b3909ce4ea825d16e5087e2a08a330639086603b81bc836301dc0098105023a12420cec077002601cc038c06f092101b6399807110ca01b4438886d033a220c0d8838d1a5106c610f83c510fe0e5442f821915c1067610f83b5083901060898491008235d2038c05b043d01b610f83b700b601b42d285250a46082c1cf8dad033a01c415a406d80da038c10f406d843e0edc00d806d09c212d425784c880db01b40d8421f90da1ccc10f88831bfe16e210fc5b900fa22142da821f00ee20742e0838d072e21fc68a86e50c62189c139887907b2218444080ab026e0762139c5b90e6601dc40e8273056a21f413580b1062212fc16445c195c2087e436821f110916e643888850b720e341d089f7110516e605c88831a5221b210fc21f10bd16be0e681dc832f077426981968b57067c6e545a1967e00bc53944a986260e1a132c2ab04c9015e02b84a88a23015c288422380ae088a1c1c057070508d602b82348b3f015c385459380ae1c9a046c057011902d602b80b48123015c048422f80ae08ba2c2c0570b41160e02b86fc8687015c1a1453380ae14ca2b0c0570b71149e02b86728933015c24c44a380ae128a1b3c05706cd147602b8560899b015c2c944c980ae167a02ec05700b912de02b85ae8827015c28e438780ae12da1b5c0570b810cf602b858485db015c2d541df80ae077a02fc05700bd0a5e02b838682af015c0ab418780ae061a13ec0570679092e02b82ec845b015c14b422980ae092a0fdc057045907d602b822883b3015c41540e980ae03a202ac05700a9074602b81fa82ef015c0bb416f80ae05ba0c8c0570321038e24e8057185e132403b80130a2a144c1fa873280b7016c2be873480b7038c0888d471b5601dc1fc827d02c2016c63c80570b7a149c009822703ea07442c18413099a0dac0ec427d80ae16f4339827d183d038e39a8dab09ee01dc0f680e30afe1cc2342c0770e2518ce14d8c2c8b1b0eac23e858c8c4701dc41c449180ae124206fc057025a01cc06f42d98bb2397c0f94015822200520acc15919d60b6468245a385e638e2175c05705d510ce037812480cf37bc158405780ce015c2198e590c45166e15986010d7e07f42a083630a15062e2a08c0880af10cc03380570316168c2cd81a1008639546d385828677180435f83cc84ff080c199423380fa0ad20d2c2ef067505a60378073004d019e0b48233034a188c13f8067146d188e03b8a9c834b278c0a281a48ba713d472644a988c212a41e8818683a7074c06289e08b930dd453845bb887e0b4a2d4c3750b51097e1e3825e8a1b095c31c85cd0c7a1afc2868427176d16a6317801f1ce9164614f8b348acf301c3658bdc82cf059c5ee802d16a1120e2348295090514be724842d1cd90cee19d8643001e004431945298bf618042e586bf04ee109c374451788b229ec6504333807210ac72983330c0510f6101845509d60d4474486650d9a143a1bfc5a508790086010837e84fb168c13e44ff80ee2b3a268c4970359054e226815288e716a42944343868616e2174c2e90d8911161748590887b16a428b427d89fe19ca139c4cb04fa0ebc13c85d317a61724139812f0c2d104e22286dc862b0b4c20982cc850331143118c3484ff229c175416d8da234320b3c02f00722d1209ac1350b6616d44844135929a16ec48640f181e231142288c2881e3114c22f8cc4817f134418a828104fe04d4216816d08e634c421b847702ce10f434280bf02c201cc2b3852f004e16f46c880f08a5f14bc2b3c123185d14be21e8437085a04a429d8567030d04d605c84d11a6202fc0b3831504fe0a0409a843d081e0ee409444fd807e03547224457967213f45e4438383b6004c1c1429d853a115c34d443380ae062c105419b833614ba124c249116d)) (q (ReplayFast.packedGroup 6 0x370424282d481d7073c0aa86fa818f13dc0f481ed022a006400f857502b6128c075813b042a073437d8ccf018d03ae27b81ed003e07a408a815b0946061c56e857f030a03ac2328300830f071c0d4415b962e13dc2bf81ed002200640c284ce82ab132c063414d96de337c5eb40e38bca36ea010c57d0041021e0ed801307a1008601085a501c630ba010c0e3010e04fc28a813b0c2e008403b8103020a088c00981dd0882069c5cc40878042038c2bf81508043038c2898515028a021c0df8155003604ec291814d007e067c0108470829b038c0a2812c810f05042b485bd029a089c04382ed03ba03540d0414d8a26145403b8013029905560df801b07e9038e2b481870a96131c071414d87a20772012c0251be1051e0128d2e827715d42b481768273053451f8161056904be2de872e819b041424840a58222124203ac4e1096a076c00984950a3a11042b684cd0b0a16040eb80a5052e08bc73c8533027603341658139034201d473540cd892a0b4c00b820b0b25029628e8581092a029427c813b0636058469c86c2814b076c0098495096a15b42c084cd062a0f2c18d81611a72160c3988560810f021c2e181db0026144c28a83d109c9021e0ed8013010e144c25780578aca015a043c4e1010e075c2e181db08ea15440de40879cfa055c2908523025e15540d08029806e352a012c02915a6029404380cd15f228e45818aa1047e2adc0a3802515ea056c0aa4025810e2be411f8ab7004a174c2e48a1101b20d8473b4147960602940438af9047e2adc51c8453004a051c57a83750ba6172419c8a1101b207cc66f414782b6051a11fc0cd004a011c0ecc2a507ed029655089af010e2be458180a5005200945698a390552048c50882b30bf619940ec8af51cda0dd42e489ff01da12a405f40a5804a02944d78e4b156d06b601b80a882b70d3c706823e814b2be4043cb03010e02941ad803b08020ff414d8a6f029d029655b8087019a009420083fd1cca11940238afd06ae056c14683a50cf2190c5848b7f1a5a0b5c5858e2b15c5021e5088145019900a65818087005211a40d685cb0d56277c550402980522be2043c0a5156d00de0428087070d00a60528ab705ce09b42e586370c8e1954134802915ea029455b825f004a00dc2be8b0a806f009427a80cd073e00da134c26d0b9618dc0528ab705ce09a2136c0a504da2ada134c2d7014a2adc12fc6db147100de57182e501162bf41e38037133d0296052815b804a119459280cc814b0334023802508ca0a345818e25161234845bf864716160b5c0528ae28053056c57c80cd04be011c0128e4b07ee09a44d7828d0ca61914014425f84be2ada0adc15b067e0d140a3415b84be2adc0ad86690caa09a601280cd1cca2bf4232840316122dfc5858af315c5056e12f802508060ffc2008e0906560ca4003842704ee192433e8269051a28442f5815a84d310041fe83a484bf100c1ff840104f20d04147826906560ca4001825e84d3100c20086670cd6191431e826f04e2107c134427984f20d1c1a78147942203340a38afc84f309e431b85cb04d909e61ff840104f2382419583290006108c12b829105262be44dd8123142109e6333864504db06b4581425f800e108c3cf827083b30d3c704415d83b2041424640cd82ba2c2c06689e482bb15f4012415b852a2b1a0a7c29b08a2095a052c6551c5500de1bb8573093100a620184011bcd00960a78b1113ca00a40128037156e0d940ad40379622053c4f28029004a011c17e826314722c0c0ad840306ba2be46db82a5135e2b4c3258e36804b00a40a789e5004a2c2c588803715ea0ffc0ae8a38806f00a40a789e5006e2adc17e804708060ffc20083fd034a190c1318435014a25c44bf897b0662137a052c037156e00a40a789e505fa011c58182631622100c200825f12da0e9c052897315f1097e6a282fd008e098c1a68334806f00a45888025161611540a789e507fe28e401e826d15ea097c12c86371a5a0e7c57182f7006d097e1368af505ae0b6c571825f036a29a2136c3ff02bb10f40adc147142100a60128b0b15fa056c0148ab705ca0f7c345863d079228e2014cafd02b600945858b11029e27942018401008e0574508827904c628e41018b0300522be46db82a5135e2b4c71b804f0a5100a6014826d15a60a9c4d7427985ae0bcc3438ae284db14fc20083fd05420e8c33e867b0d621b3c377415d829e05144f2415b9622053c4f2836302ab0514508414f804a2c2c066c1b9147100de1e38956805310041fe82950a7e102c7124025962200a40aa814f156e116c14689e5064a2b8c01282f502b5009601b8b03004a2be41ac80cc804b0a3401b8d5b15ea116c1928ae3092a2c0c0ae8a11004a0d7c57e83c709de16a416686c31a4e068a0aec28d006e356c57a845b064a2b8c1b28b03004b00dc0128ad30b52056e0ad8afc829f055414680291622053c15582a513ca2c0c4d78ad31c4a193432386050caa057456f8a111c6e28e20aec2d705e20b04571414f82aa0a340148b1108020ff44f28af9029e0b5c17882fb15c62bf416083551c32195a0a7caf9005227940aa8b11029e2b8c040815d04da14fc581426d851a100c1ff840107fa0e8c33c867b1a5a1b3c16384210852141a0aec35d15be28420a7caf90052279423181551622) (q (ReplayFast.packedGroup 6 0x17646518611095617da007c26304c2003c21781ae816f004c08284c7016d04160098057016502de74184b5095e08fa03fc0b9122202dc03f893512b22b841c680cc816f01fc49a807d016e0124082407f817201fa082cd330e4901fe082895b12b20a3403b884b02e604744ae858d08fa0e841d58e8f098201b44a88e270e4a1c4c37b807f034104764888959041a25541ca8d28820b04143e880570de50416488895d017208544ac40fb86c203ea081c0d919bd024604881d701ae2754081812105d5024639989d5033e2dbc08181bf020a035c4ea81c717b6047407882cb031217ec303813319b2315c531818d040a081c3318091070d047606b811d13a904ce0c78c5905223152095c10506d9040e5b781050205047e26085b71c2504760fe812317ad04165ed89d501ae01dc0918037007e004c037802701b22dbc0788bd703fa0532081c54f0c3206cc33840fd8b7a15b414b8ddd0e59039e1418285087238ba054c077015103360248aa8816f01246d840b380420c4202dc04900b60b6204bc0490271019e024815080bf135c02640498092019c02f808f80421552033c0770092008424e82890dcd017e091811f02aa0682024c103020a02e403b801300be0194091807d00de047420781b1048e023c055848d128e019c024809701fa327432786d90892086c0598173019e046434b85d108220f5c49740979b1e0e246cc84391561012608e85950b3a169419e827d070a03f41bf8c9d0dce157c02480d680cf067c03b85ab041e14ac2cf405f80ee004c02f81110342066406680770026040c082848d0182017c68c80971afa066c6d681dd0b7e08c407380b700cd039e08186e71bb6095411440978206041405c8077002607e41dc819902660574243405f812e039c0d080b90772047c0aa813f1cf2047c03b80130826017c0fa840f085a10dc21c808f0716251c6cc40e7812e02e46ba80fd193a157c3918b74812f039c1c680b91afa08240d08273071a01dc0ee873904f2355c6c58103020a088c0a28271012d039e03b812b023e06840aa81dd1cf2039c25a84b91b6a0ac2073c1dd01ce052418840e781ce04fc0fa415580ee004c0aa412b834204ac139c1d70e2d04ae095810500ee077439c814500ee004c5c6841504e31a4c15b426d80ee004c25d84b3097204e408780a1014e04f408686f5092215b42bc807d0df6133429d83b884d30e3409640c984a610a406442358a823122119c5bd057902de21880b6830b0d240c2410f821e10ca018c0310b21089e03b8234807b003c16a402f807a00ba0b0c465183502460b08090843f0aa439f41e78b3a11ca0f0c28d0e91057e4d982b2816f10fc27b85d4811b225c4118a6b115d02160ed808d008e02a404284d703c201ac0de8041016e089c0f382331a7638ec63e81a90896310467e8cd71a02300464e803908d2087a046c08d001a098c130800f085e37ac5cc408d83ae02340af82eb04d90236006826909860aac0d081d700be023469985bf05d90236006808d173109b60068b9884d3089c11982379c061a9a05bc1d7083a36dc0d08dff18fa02dc130422783ae089c73c819f04223462113c1a10086393a0f3c227076e079a113c2270cee11940f3812d054e39ca113c2c903cf09b46db826d1d0201ac63e870d04220984131844b0862004411381e6835f06bc11b422784e209ca0f3ce7d162a14d445482690b7a089c0f389f30dda282a136ce810aa90996231856d09c613840eb85850e1d003613284e309c2118c0eb8643001a010c0d0818109610996231826108c636d4554846304c2118c619851d00ee068c514826503421c4c13642d5803e02241e0412f804204ba169cc9d06b62fb209ec0a108e204f40818222829f11440a742cd859a0b4a10dc21b105a207c04d421b90c6217410d886e85a7237c452821b12650b362238404857b145415e42cb859600f401a8bb285971be461440d18b7a03440bb42898026015c0ee40c381860c4c05f8288858313d42d3428b828a004c1604287850e0eb4145405582820152163c33b08550b0601f8470856b07fc2a08b4a82fb1c041ba8e79133e0c620a7c29b02fa381c0a7423189c208c2075c0eb05610a3e05c83b884ff01dc13b4279828a178a0c8c03d0e0d04de01d803915d503b651f812481a739fc215409f81da2faa035c0471a4205140358b090296011c27f85d9061202e41ed406b87e2084472e843100d609dc4a3406b826e034c04f819114a615c40354211854a3724108827919f20a9412e4211854a0dd41084279854a37a412e8261085a098c006828906ea2f0c0dc8c3e84ef011c2d142718762364a137c2a5025909b61d784f2833701dc009842d086e066a03ac4e300e9061e4cb8089087e061c293426984d210ec35e4269969a293459e4057888612bc25a843900ae14ea12fc46b043d08fe220824a845f0e5c6dd4215874234a2106c3b1078907b6227827e83d314fc01c82030856234c30084270d7e276a0e7c349163906b622c85ff085506a629686e1072a0e844b141a785ca310a017c02f168506563328406830b00e439d415b88360ee20acc159072105560ca8246822b00fc0d6401980ee15f400c40eb86f614ca063c9291a2624aa00cc4f7030a00842ba857f0de207b40f4801f00320454063815b094603ac09d820d0c2e) (ReplayFast.packedGroup 6 0x117c0cf8123174e2f245c98b8103fa0c8c23581010bf62f0c3038375031a081c06b40ed837e01d412780ed01222e9c038c06d00e103b603a824f1655035e19c8ba4816f07fc1af80f480eb01245c08011178a01d45e68b8b08561c6c1ae86010d7e2e9c2a1850a80eb2e2c0248b8100222f1400c8ba501b607dc03a8357006715fc5e3401180922ecc5c080331c962f2459c8b8b08a600445dc8457009e29ec5d34011974e2e040198bb303b200442e48bc301ba2f245c5805383fa070a019cb8b0066012438d403397922f340198053012701245c0403380922e042158bb30066180c2f882031a862f0c05b80d706ea115c04987371795035e19c89f11749024e05b8049170210ac2fd8bb30066180c2f882030c021afc6a18bc31772115c12084691b6e0b5c0498bbd05de2f1c069850b085211f40d6409388ba05e42458092816f0a340248b81085617ec5d980330c0617c4101845d1a862f0c0bc8363178e069472c8bbd1796090c24580b7079e0dd45c9833908d623245d240b7851a01245c08bb306c62f1c72c8bcb085617ec01986030be2080c22e8d43178606945de848b048605e45dc845708d2024e34f84ed01c22e92029cbcd176607a45e2805306a20d8c5e18bc701262f2c17d800c80a700cc0298bcd03d22f145d980330d1e180c2f884531a862f0c29783331671024e5d980330d1e17ec229817906c62f1c0d28bbd0486122c05b8bb9079e2e4c2358093038102de34785fb08a605e42348b4b0127141434f40759ca6114c5e4400f80ee003a038c0b90d8101b6036855f081a2b442958193041e044437b80490252149c1c680ab1a5201dc03a883680db21a443b8d29073a01b202bc05700e2024c0eb80b71a5221a205bc87310ed024e03880b903ae21d2038c071017204d42af811100ae02bc03a8171012601946e38d1a8127157c08880b680eb04d4486890712120e5c0b984170d2e04640678065016d01c605c805703b620dc42387431a51015e2af89410236012463a4041809203b200fc4b900ae007c03a8e56803f15f400f8057096a12e4739807103b612e4271801f1a6e06f42aa85ad012601043514071803e15542d6809300ae076c0a482ad0596212425c893b013a014a00fc581003d014e5d38bb917922e2c15a8bcc803f05440ed8053022a007a029c15103ae025c0ed8013007e0284029812100e1007e0a884e309c212e439b838d0126007c2bb807d0836240469489388127054402b80930e6e0242049c05701ae118c146826702a1007e0498a01065a34e400f834282ab02e40248caa82a3138c0eb81a1009234cc08784b080af055c2658057034206040a8405782ae132c2df84b502aa076c00980590552079c1b580570496273c1c1815a82af05542df81570342016415484b682af055425a856b139e055a020c013044e01020aac15500fa055402c849303b6004c0f3851c82ab075c0ae81a113de0554382415d856e068425c81db002609920aac3811832132c28e415183ae39e20a6c4530c3d052625c800c828f0aac554414386a207b209fc65b188104ee5e5824f1ad235c437182d7007603cc5ea828d04ae29642228bc50b520ac204fc37902de027c21f8728820b0f34336832e8183030424840e1833e0b3a06ac65f08d2182466d40bb938a2e6204ac19f0209016e2268c4680ab005c6638c2900aa06e45d94055827e31946148055030e32040f88c9280ab052c6148cc5198605145f980551992166c6494055827e319402a8c29198a2da459f85fb0c0e016c2508017060205145f981591986127c24d807f06960d5c09d8cbf19820ddc160405b827e31944cd80e100b5015609f8c6501aa05145f98089158200fc00b80f1030630a402a814b004e330c18080d9138a394c0e3834b01d232fa02dc1bf00b5005e00b857d04f5005e00b8c291926026c0ff857d1991005e09f8c65012a005c2b28e7c812b16940e484e109362c541b380950af60c0a00bccc51852324c09f8c6509a2125c03b8183028602ec7108e1f138a05dc16580171a6211045da8461195e024415a8cc8828704fc63284970306050c1198cc8828704fc63281c5037e324c2688497198a30a428185551baa173c165831d0bf6181c1c3805a827f324c6148cc5028614d40a38cc903fe04fc5f982b30c0218740a48c93185204fc5f981430a6a03c40a38cc903fe0b1c65f803903d63204276850882930814110413f828604fc6638147029a15e40a4414d998a30a409f8cc71926051c6648143029a0c7430086bf03fe14d40788cbf039e1604661414d828a0b2a0a4cb151bba160a0a3c13f0afa331a0a1c13f198e15f46498c29199209ec587413f836a30a209cc5390a7a15040a3407b80f6348a09bc2a500c104ce1dd82be825f0234602411d85321682082c049025903f623c8ca281cf04dc5ec40d18172260c03b80d11a522492068c38d0e320124068806f00fa1d14020800f073503460248268816f0124092408d988a342c67b81851a0501861ba80e680bb05e40bf8c1c80b7331462a866f16d10086024826c801f00840098e7d001e03f42de80b9162a05dc06885251b92024402d8060801f01240108555025e02dc1fc83d5004216f405c810509ba0ec40ee81430ade052c046824900ba2e6427d8db7001d041605b812f07f20f541c680b90042)))) (q (q (ReplayFast.packedGroup 6 0x34b4161830d0355006e01a801a805700d40eb801f01750006018804917ba015401a800b16a2000401a800500162d440158033003e016c26b804d181a00ec24081b70d5e304c35d83a9187a122c256403b806200d40058b5109ae0014015801f00b60124610804d181a01542348c3504de015a018c03500162d440028033003e016c26b824f1d160a7c3638031036e18dc31c8c0d182634b42e68a8f09020ea46108c35084a119c61e805700c602040494035806a05145ee40358296010c02a803b0066069c01a803309ae054a021cc430086007c232804b09ea021c741404b988600cc0ed8277187a0b7c2458035003e016c26b8c3f095a1adc35c86650b9a13c42a34043806a00cc00f805b03b6135c624804b00aa09dc61e848b05be010c2568c3f032a1ada025cc4901e600ec2ec80c88087122c16f8253095a015435c85cd151e28c42378c35181a14fc1e78c40806b00cc00f805b0986076c26b828d006a010c5a88b4f054209dc0248c41187a2f74108862b0e82122c16b8c43189212b435b8665080e30fc1ba8b250862169a021c28d016e00d61468099003e130c0958281186a0a54620806b1c9618ac3544033803e311c00f80330092301a019c01f00962de401a80530066015422980690086316a025c035003e328c029803300aa392c0cf80490b16176432e8c5a806b007c65180530066015422984d70092301c01c803516f2392c0cf8d0d04be316a01ac035003e0124603805308a6017c0258c5a80a7007c67f845309ae01d45bc8ca300a6379203ac01f19fe114c26b819f1946316c2a2846b08fe014e35a8605009201ea019c01f006601d40298cff053630b404e405380ea035401981db0026007c04281a1007e016401b8027024603640298c06810b007c042829f033e2de2042c075010a035600f8cdb08d2093c6238033013204ac02d84d702be0272042c01f188e00cc03a80570552021404ec145180d021600f8b79188e016c0fe822514f501d600f8ca280d3007c02d8c4700d2343403a8cdb009e29ec6514075854a1d0401a4069803e135c21584db0bfa01542e68a8f19b6050c1e78cf880bf01941468b37053e08f402a8cf902961d0468281851a19012e00f8065005a135c2358043051a2cdc14f805502961d046828d0d040606140a68cf90a6a04dc1ba8df50771010e016805e806b007c00281b91946007c32f801f0016289c02480050372301c0fe802b09ae016c159811d0c0617f466d85f10b9a379467f82af158a33e43818c8c8003001401a86b30bba0274000403585ae007c02d84d708de2a3c01a8c21186a15141088c40806b001407e809d0e7900ce00281b9006a002c00f8d09180e2de414f8033008607f46514043980e093c00286a1148a0ba41ad82d71ade1b8c2d48cfe806b010c127800b003e001426181a1009606e46868ca30066015c15b85d3003e33e412781d7173227140b1830519d60f4c4c8857f0ac500ce00f80050372342401a81d709ae03545cc80330989015e00f8c191cce015a025c01f0095010e127801f001600140d0804300970a3404882bb1831010e01a801f09ae06e468484d91945002e00f800500ea0a3404280550092010c0cf804b00d2007c32f805b000a03f406b800a80b7114c02d400b88d6001400f80fd0e1a135c23f86ab0d6a1814005807b988e0c8c603400b9a5a11ac0bd81d7003e2e644e2828d000a06e41718c35187a090402880810916378c00583bb064e036403d8c3e81af007c32f828d0a820fdc2c440b7803e01a2042c01f000a03f403a824f0122007c146849309ca171c73186170cbe067c14d80851882048c5ee8dcb016e1b62042c24f003e075c5cc89c51ae200140dc8cff0246301c0428164816f0d3c1dc8375187d021600f8cff02460ee46038375069e33e203ac08503ae007c0028b990cbe03f44e2819f00960124235807505c5021600f861703ae135c002801b0cbe03f44e2819f009605ec235855d00aa01240428075188e30f42268243091628c4355869f09ce02dc731814700ad02de2cb80870aae096c02b4075803e135c22981b902be301a025c38f1819006e00f8b98800b001459c801b003e01d4127804b051a0244034c4931d05012e00d801f1792001459c8b99033e2e4c26b80751716184c5df8d6e800b006c26b80751716117c12782cb00ca00145c98bc917220132002c0050036007c03a824f17320ea45e48d7114bd0016032801b003e135c03a8b8b08be093c16586370c8218e469685df0b9a2e645e48b91009a11bc2408069172614d42128467000a012c1d48ba7177a35c402b809385860c34671401b80361cca019c9c51add006e5d3801b178a2f2403a8b8b0c66024a00dc0330a6a06fc03a8b8b08be093c165801b17722f2472886ed0d562ce4303819f031e2e4a00dc033037e035c5d3801b00ea093c5c881a10e72018c23b8193039a0a1c18c8b9908ee2e2c03a824f092a077c2188461179a183c1af822b02fa2f1a019c0ed174e06fc06b8b8b00ea093c5e48b9103421ce40c9855f02022e0401981ff173215f45e6403380ea093c5c88bc9174e2ce45c582cb072600cc5e68519045602dc0728375178e18bc31a403380ea174c5e183470065040659c80751716117c0fe832313ba2914301836506c218fc5e68bc70af604ea06bc0751716) (ReplayFast.packedGroup 6 0x5b4012c1c501910026010806b05e633b460482fd1612343462480390bb236242fd86030c0e34b42f880250106002463b8709093603240e3824d01d2027c6e28336804b00846528c5d1612343403582f319da122c17e8d0705ae0b1416183bd061a33ec09b82cf19ba323c0288d0a8043012403582f305fa011c58480210612310c60180890192071c13a824d094633d46e2807b0459008603582f305fa011c58480210ace2ff45ee8c07011203240e281c702f22f8412684a31b8a01ec1168bff037611ac097402180d60bcc16b8b0906c6017438f8203085617ec3008d2d0d7e00ec0108ceb004a3422010c363040610ac301868d0042139c729868307c900ee1b18039040610ac30185f10012180435f85fb1a5a061405a8cf915e2122c162803b0a160b0c1df84c10272326a02ec36300d60bcc16b8c3d00ba30fc20383bd0cd21a241f2405d988a01ac69582f302820d8c0598c3d0916090c22a830f01de0da402e85f501a61ba4366869f08f6026a012c0b3160e142c287816b0b6214dc21484e9191a009407784c1026502d65fe818519c900b601680f70bda1562043c047010d01de024812880c70e740314001800201da059c00101a102be00082cc8157000405d40a380021a1204ec001016502060008080811f0004468407f85a6004203ac4a306fa1c8a008c05500072d84020800300922fb46108c9d0372001403f801106ba0d5c6528e65193d004603a8011194901d661081b9000a2fb401c8ca1089a002c03a81890cfe061c0f9407f984206e40028bed1942113464e85350b5a11947328c9f06ae386c63f81f3143d01d62fe85cd1942120c30d8c968023140c6108bed0bb20eca001c003184236dc17981b90021000e7258ca502462fb472580b5000614bc6508c211932325c0bc842b0486122c23485fb0d3e13b40708c7e80070aac001862b08f20042001c1231c96000a020c00b19450076000807500820edc48d807d003a246203ac0cd0081007602089170c4635f4024891316fa34cc117851b11b21a54085867506e20c7c53b8915003a01fa020c0d7008201940aa40418c46245c480891b0742174434b811902e6033c057886b03ae188c48b89010742174434b811902e6033c057886b0b662b6448789191bae0a8a006c0b9001a225c06688a3001a225c1db809b0b660e3405184170d2a19d41d7889f0a362274024807d024a34cc083888906e2007418f8a77114100364518075001a01240328d3311120494089889f0a3e037c05184170d2a19d40838373052605d4020828d04ba015203ac28d00920e341fd83f28083228c06f8049014604b4092838d0226027420b80410d220f541f783c2801b000403a800d0162226c057885d09aa02ac05188a3114a0c6c13582a301b90036451807500022294006838d0742023c04d40df8b66037604d80d7811e034e1db800e80ef02cc03b40c980021cca046c7450119029e05380c8816f003c147404d82e2013205ac4a50e41023608780b68053016410f40218406034a00fc4d509a6078200bc0e30f69002e00585810afa02e4010400d8eea36ea005c00b001a00a4046400d802e002c1db800b001a005c05a851d0b3a165400f81a30e6602cc39c8e2901d502d600f80bb0341005e0468049003e1ccc007857d0432003400b85d90166068404d80bb0d0a030407381e50c0617c40498e3501f602d4683400b801602362c08096801705142be85d90aaa1712001c003025e030407280d680071c242ec8003011a310c6248c3f188a113c1e6824509d6037436686d30d9e04142f8863f0b9a0eec1de82d1187a00144d38c47033e30340bd846b08fe1a7c25384890262002c6b5408d8006023422980030e12176406f80390c421a3a001c7090bb230246018c0517fe2f7422781cf0d9a1b5433286050d1e078c001870d00aa0cbc13f83bd17f9039e06b8c048183030462240e58bb204bc22980df0a82326c0c28c9e81bf33ec2cc8d0681af062c5f640c1846a3082017c191005e039a03bc077032d004e00980c081ab004c0b440c9802604f2061c077051502ee03b85ae814b004c05240158026005205bc01301bd02ce03b86ac814701dc388409d80260432049c01307cd021e0098126810b01dc56e408180ee370203dc013022d01d603b882080d301dc41440278026009a031c0771085017e03b883680b701dc420405780ee211a029c0771091004e03b8012809700040254051840e0144051404d82e602e4484404b801e253c06880b912960e74025894b15c2242a025c55f01720124088812918ea07e2021c74100a900ee0698429035900d614d8054806718345bc4031928a328a015c375018603a2004c00901fd008e090819c80370d6c0a740018002007c32f8001003e075c30b801b0e39002e17980548003075c000801f00162e62000c02300160004019801f00aa05140a5856706120b941b083c90c821814159867e804700ac00580010066007c0ed82771cca06d4184804918d62f8c01982df09161194732801f00b6135c0598e83095a021c0b086b709ce008c636402b8296007c188400b803e185c005801b83a2266a005c001006606e400240018066007c02d84d7006a00140eb800b16a200c402a8001051a0a041508c4104220b5c0158c3d0102122c00d803b0d6e12b201dc21105ae)) (q (ReplayFast.packedGroup 5 0x99c72a80a508621444010400f80de032400580011732020404881c7012627fa004c07300de0124064800b00020024040800f16aa02442988ab113fe0b6421b8113132e004c0818566801f00640538236800f02e40078006803700040d0400792862534005802507ba0f5c003893b1292251c5df801a804b25340298173009616dc6c088d5121a01b437240078d3a0d4c02a4001804a002c5cc800b019207140e5819f012a009c00084a3000e140431a400782962d540a2802f00ea11b4184805502b2159c1b08006804f051400c802a80430da400640018016067c000802105e60154000802105ee0ea4016802706c20c22013c0270752159a016c0270752159c000802105e62d5416b8027005e00b41d48165169e001e12c86410be600cc34d800701f100b61d4867e8057067c09640278752002c0a28b9880370bcc5cc40018156067c04e819f00360ea4013808b028a128c0518569000215d40fd8177011a152c11d4027812e15fc00dc0270146003404580a9008a02140a5801a804f002c010c3a91731006e1b481ef1c2a16ea006c0b90036003470e86310d3200841c683168043035c04d801b001a033469481d5022601da00dc01b0092005406b8448802b043c06486f71a66005403e80b6803701a4047800d04a218b433a801b009204b41c68bed16c2008404d8549115e0ebc46588c70a3608e41a8837106de0424016402180360124069812c8037231c00d802100922fb2010c06501e6034c03f401b80fa22bc047809b08fa3282004c145033e30346228c2100122f745e8801b1882008402c800917a22f7412780f1007e00dc01380d9005600e455a825880730b5c6a5402b8c4a00ac0304021806e0024127809117ba002412780f101aa03640a58c4306c201e2004c04300923114624802100aa00245ee80650aaa0804008402198920124622844f00422f7401f824f17a200e41468a2b08fa04fc01b8059004e17643148c3f1cda15340748313017d00e60248bdd18920d9462280c117a2176407a402198922f740108055001231041ae80b2804331245ee8365016500660048e4b003201240b34019804201240048741051a011c0ec8e4b00d60bcc584801919d62ff45b88c990d92334a00cc0490012006402381f3004205e43a0828d03b2392c584824300722de45bb8b6d08b2122c6c48469169618142fc853509ce37ba01cc009003200840248741051a011c0ec8b0903e600ec0038213007100ee584803b19b62fdc22c8cde80772c24027811d0073342428b8c04804301240048741051a011c0ec8e4b17ba2d4461a8019183a036c0f9802c8013012401080091612) (q (ReplayFast.packedGroup 4 0x7c01e400f801a001437f8003801e006c002800707320e840a5824f001a14d400080650186000c05e8089007a074c2d285971c16372c20c80c7043a23aa007c00f04fe003400583190d02011c0e380890aa6128a007c00d000a2dd4006800b01860224340400d802605140068019000e14d400280010342003c06280910052176200bc00b1345004e009800b1731001601180b9009612ac01280050132005c2ed83d500cd005e00385350042026400583f9060e2efc0184005802e02e402584ab004a001c29a8021003a0fe4002401d8096175c02d81a9019601946ba4005802e02e401280070a6a0084025800b000a00741808049004e032c03280a1010d009e0038535004200aa00ec0b9004e005c003853500420074015c05700c62b8200ec0b9000e012c2d8804d04a21984318893d0bce0072013c0011a91007625583210f6a032c00280ad04fe0a7402a40178172012c2558001003a352405c8909000e14d41f68016804b00941c680070a6a008402585b1004612ac05c85d7002e2b8449e8057009a09441fc8660802f02e4025800b00be240c484811f01620ae400b8099042d009600080130189008e0038535008200860df80708027006c007c1c70045002600580350cbd001e00d80c9000e002c024806f00e600245cc800f038e) (ReplayFast.packedGroup 2 0x2000c06440018002082a001c00d000e14d4002800b000600242f7847d193a012400a80ae8013000c002800b00020684032800900220a6c3524009800600040d080050012001c2a285431caa005a001c00d000a0004001800f0186))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19869 : (runProg 6 (evenMask 217) (s19869,get4 s19869 0) p19869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h76 h78 h82 h84 h86 h88 h92 h94 h104 h106 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u78 (R u76 Z785 76) 78) 79)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u94 (R u78 Z1536 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1542 78) 94) 126)
  have u90 := (R u126 (R u94 (R u78 Z1545 78) 94) 126)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19869 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4668 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1304,Z6118,Z1304,Z1304⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7153 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3493⟩,⟨⟨(R u1 Z201 1),(R Z5489 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1810,Z6416,Z1810,Z1810⟩,⟨(R Z2670 u20 20),(R (R Z7590 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3735⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z5708 u96 96),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R Z1971 u104 104),(R (R (R Z6642 u40 40) u104 104) u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z7826 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4004 u93 93)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5845 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2229,(R (R Z6894 u40 40) u104 104),Z2229,Z2229⟩,(R u126 (R u94 Z3223 94) 126),(R Z4476 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4815 u90 90) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1418 u12 12) u20 20),Z6168,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u49 Z2510 49),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3591⟩,⟨⟨(R u78 Z282 78),(R (R Z5537 u90 90) u96 96),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1838,(R (R (R Z6467 u40 40) u92 92) u104 104),Z1838,Z1838⟩,⟨(R u113 Z2745 113),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3767⟩,⟨⟨(R u76 Z600 76),(R (R Z5733 u96 96) u106 106),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z2084,(R Z6690 u116 116),Z2084,Z2084⟩,(R u127 Z3045 127),Z4038⟩,⟨⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R Z5983 u92 92),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨Z2259,(R Z6943 u116 116),Z2259,Z2259⟩,(R u127 Z3255 127),(R Z4522 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4859,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6222 u82 82) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3641⟩,⟨⟨(R u79 Z343 79),(R Z5564 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1893,Z6552,Z1893,Z1893⟩,⟨(R u63 Z2814 63),(R (R Z7749 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3826⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R Z5770 u106 106),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z2138,(R Z6736 u92 92),Z2138,Z2138⟩,Z3086,(R Z4342 u106 106)⟩,⟨⟨(R Z1153 u24 24),Z6028,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2304,Z7014,Z2304,Z2304⟩,(R u127 (R u126 Z3293 126) 127),Z4560⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5429 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1759 u106 106),Z6314,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2572 113),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3684⟩,⟨⟨(R u65 Z437 65),Z5615,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1933,Z6600,Z1933,Z1933⟩,⟨(R u88 Z2889 88),(R Z7788 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3866⟩,⟨⟨(R u79 Z748 79),Z5803,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2154,(R (R (R Z6822 u40 40) u92 92) u104 104),Z2154,Z2154⟩,(R u127 (R u126 Z3152 126) 127),(R Z4402 u90 90)⟩,⟨⟨Z1236,Z6072,Z1236,Z1236⟩,⟨(R Z2370 u14 14),(R (R Z7061 u40 40) u104 104),(R Z2370 u14 14),(R Z2370 u14 14)⟩,Z3392,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4688,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1361,Z6132,Z1361,Z1361⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7157 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3528⟩,⟨⟨(R u65 Z226 65),(R (R Z5510 u90 90) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1815,Z6426,Z1815,Z1815⟩,⟨Z2700,(R (R Z7613 u40 40) u104 104),Z2700,Z2700⟩,Z3745⟩,⟨⟨(R u15 Z525 15),(R Z5713 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1975,(R (R Z6646 u40 40) u104 104),Z1975,Z1975⟩,⟨(R Z2987 u62 62),(R (R (R Z7830 u40 40) u104 104) u116 116),(R Z2987 u62 62),(R Z2987 u62 62)⟩,Z4014⟩,⟨⟨(R Z888 u20 20),Z5858,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2240,(R Z6908 u82 82),Z2240,Z2240⟩,(R u63 Z3237 63),(R (R Z4488 u93 93) u106 106)⟩⟩,⟨⟨⟨Z35,(R Z4822 u90 90),Z35,Z35⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6186 u82 82) u92 92),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3614⟩,⟨⟨(R Z296 u86 86),(R Z5542 u90 90),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1853,(R (R Z6482 u92 92) u116 116),Z1853,Z1853⟩,⟨(R u22 Z2766 22),(R Z7681 u92 92),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3774⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R Z5739 u96 96),(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨Z2104,(R Z6706 u116 116),Z2104,Z2104⟩,(R u127 Z3056 127),(R Z4314 u90 90)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),Z5996,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2274,(R Z6977 u92 92),Z2274,Z2274⟩,(R u127 Z3259 127),(R Z4532 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6248 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3647⟩,⟨⟨Z353,(R (R Z5570 u90 90) u106 106),Z353,Z353⟩,⟨Z1899,Z6564,Z1899,Z1899⟩,⟨(R u127 Z2837 127),(R (R Z7753 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3831⟩,⟨⟨(R u94 (R u78 Z716 78) 94),Z5781,(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,⟨Z2142,(R Z6749 u82 82),Z2142,Z2142⟩,Z3096,Z4350⟩,⟨⟨(R u88 Z1159 88),Z6040,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2338,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2338,Z2338⟩,Z3317,Z4580⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5454 u96 96),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1763 u106 106),(R (R Z6323 u40 40) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2597 49),Z7459,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3701⟩,⟨⟨(R u65 Z447 65),(R Z5636 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1943,(R Z6618 u116 116),Z1943,Z1943⟩,⟨(R u49 Z2917 49),(R (R Z7799 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3881⟩,⟨⟨(R u79 Z752 79),Z5811,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2189,(R (R Z6841 u40 40) u104 104),Z2189,Z2189⟩,(R u126 (R u94 Z3210 94) 126),Z4430⟩,⟨⟨(R (R Z1283 u90 90) u93 93),Z6078,(R (R Z1283 u90 90) u93 93),(R (R Z1283 u90 90) u93 93)⟩,⟨(R u126 Z2377 126),(R (R Z7100 u40 40) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3399,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4700,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1389 u92 92),(R (R Z6143 u40 40) u104 104),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2476 u40 40),(R Z7193 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3542⟩,⟨⟨(R u65 Z237 65),(R Z5518 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1821,(R Z6439 u116 116),Z1821,Z1821⟩,⟨(R u113 Z2727 113),(R Z7631 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3758⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5718 u96 96) u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z2002 u40 40),(R (R Z6651 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2991 u62 62),(R Z7846 u116 116),(R Z2991 u62 62),(R Z2991 u62 62)⟩,(R Z4022 u106 106)⟩,⟨⟨(R Z941 u20 20),Z5958,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2244,(R Z6916 u82 82),Z2244,Z2244⟩,(R u63 Z3247 63),(R Z4500 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4836,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6200 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),(R Z7256 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3618⟩,⟨⟨(R u15 Z309 15),(R Z5549 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6534,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2782,Z7735,Z2782,Z2782⟩,Z3797⟩,⟨⟨(R u15 Z634 15),(R Z5748 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2122,(R Z6714 u82 82),Z2122,Z2122⟩,(R u127 Z3063 127),(R Z4326 u96 96)⟩,⟨⟨(R Z1075 u93 93),(R (R Z6004 u40 40) u104 104),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u76 Z2278 76),Z6993,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u63 Z3269 63),(R Z4540 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4884 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1723,(R (R Z6267 u40 40) u104 104),Z1723,Z1723⟩,⟨(R u49 Z2544 49),(R (R Z7291 u82 82) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3661⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5581 u90 90),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1920,(R (R Z6574 u40 40) u104 104),Z1920,Z1920⟩,⟨(R u127 Z2849 127),(R Z7766 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3847⟩,⟨⟨(R u15 Z727 15),(R Z5789 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2146,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2146,Z2146⟩,(R (R Z3119 u92 92) u116 116),Z4358⟩,⟨⟨Z1174,Z6052,Z1174,Z1174⟩,⟨Z2345,Z7029,Z2345,Z2345⟩,Z3325,(R Z4594 u106 106)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z5466 u106 106),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1787,(R Z6338 u116 116),Z1787,Z1787⟩,⟨(R u113 Z2633 113),(R (R Z7470 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3713⟩,⟨⟨Z455,Z5650,Z455,Z455⟩,⟨Z1956,(R (R Z6629 u40 40) u104 104),Z1956,Z1956⟩,⟨(R u113 Z2940 113),Z7813,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3886⟩,⟨⟨(R u15 Z766 15),(R Z5819 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2212,(R (R Z6856 u40 40) u104 104),Z2212,Z2212⟩,(R u126 Z3214 126),(R Z4442 u106 106)⟩,⟨⟨Z1290,(R Z6090 u116 116),Z1290,Z1290⟩,⟨(R u126 (R u78 Z2384 78) 126),Z7128,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3418,Z4638⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1395,(R Z6158 u116 116),Z1395,Z1395⟩,⟨(R Z2501 u104 104),(R Z7217 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3578⟩,⟨⟨Z247,(R (R Z5533 u90 90) u96 96),Z247,Z247⟩,⟨Z1828,(R Z6454 u92 92),Z1828,Z1828⟩,⟨(R u113 Z2738 113),(R (R (R Z7660 u40 40) u92 92) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3762⟩,⟨⟨(R u79 Z556 79),(R Z5722 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z2027 u104 104),Z6668,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3018,Z4030⟩,⟨⟨(R u84 Z951 84),Z5968,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2250,Z6936,Z2250,Z2250⟩,(R u127 Z3251 127),(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4850 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1629 u30 30),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2531 113),(R Z7263 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3633⟩,⟨⟨(R u79 Z334 79),(R Z5557 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1871,(R (R Z6544 u40 40) u104 104),Z1871,Z1871⟩,⟨(R u126 Z2793 126),Z7742,(R u126 Z2793 126),(R u126 Z2793 126)⟩,Z3811⟩,⟨⟨(R u79 Z657 79),Z5757,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2133 u106 106),(R (R Z6724 u40 40) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3075,Z4334⟩,⟨⟨(R u22 Z1095 22),(R Z6018 u116 116),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2289 u106 106),(R (R Z7002 u40 40) u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u63 Z3273 63),(R Z4548 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4899,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1737,Z6280,Z1737,Z1737⟩,⟨(R u49 Z2548 49),(R (R (R Z7380 u40 40) u104 104) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3670⟩,⟨⟨Z406,(R Z5599 u96 96),Z406,Z406⟩,⟨Z1929,Z6584,Z1929,Z1929⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7779 u40 40) u104 104) u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3860⟩,⟨⟨(R u15 Z735 15),(R Z5798 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2150,(R (R Z6786 u40 40) u104 104),Z2150,Z2150⟩,(R (R Z3123 u92 92) u116 116),(R (R Z4374 u90 90) u93 93)⟩,⟨⟨(R u88 Z1218 88),Z6064,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2350,(R Z7043 u82 82),Z2350,Z2350⟩,Z3351,Z4606⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5474 u106 106),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1796,Z6348,Z1796,Z1796⟩,⟨(R Z2645 u116 116),Z7481,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3725⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z5676 u93 93),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1960,(R (R Z6635 u40 40) u104 104),Z1960,Z1960⟩,⟨(R u113 Z2952 113),(R (R Z7821 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z3994 u90 90)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5838 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2219,(R (R Z6867 u40 40) u104 104),Z2219,Z2219⟩,(R u126 (R u94 Z3218 94) 126),Z4460⟩,⟨⟨Z1297,Z6100,Z1297,Z1297⟩,⟨(R u126 (R u78 Z2394 78) 126),Z7139,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3467,(R Z4656 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4676,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1308,(R Z6122 u92 92),Z1308,Z1308⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7154 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3495⟩,⟨⟨(R u1 Z213 1),(R Z5490 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1812,Z6420,Z1812,Z1812⟩,⟨(R Z2671 u20 20),Z7596,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3738⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z5709 u96 96),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R Z1972 u104 104),(R (R (R Z6643 u40 40) u104 104) u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2965,(R (R (R Z7827 u40 40) u104 104) u116 116),Z2965,Z2965⟩,(R Z4006 u96 96)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5847 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2230,(R Z6902 u82 82),Z2230,Z2230⟩,(R u126 Z3224 126),(R Z4478 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4816 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1469 u30 30),(R Z6172 u82 82),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2511 49),(R (R Z7233 u82 82) u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3593⟩,⟨⟨(R u78 Z284 78),(R (R Z5538 u90 90) u96 96),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R Z1843 u40 40),(R (R (R Z6468 u40 40) u92 92) u104 104),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2750,(R (R (R Z7671 u40 40) u92 92) u104 104),Z2750,Z2750⟩,Z3769⟩,⟨⟨(R u76 Z606 76),(R (R Z5734 u96 96) u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z2086,Z6694,Z2086,Z2086⟩,(R u127 Z3049 127),Z4040⟩,⟨⟨(R u22 Z1025 22),Z5990,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2263,Z6945,Z2263,Z2263⟩,(R u127 Z3256 127),(R Z4524 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4861 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6228 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3642⟩,⟨⟨(R u79 Z344 79),(R (R Z5566 u90 90) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1894,Z6555,Z1894,Z1894⟩,⟨(R u63 Z2815 63),(R (R Z7750 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3828⟩,⟨⟨(R u94 (R u78 Z707 78) 94),(R Z5772 u106 106),(R u94 (R u78 Z707 78) 94),(R u94 (R u78 Z707 78) 94)⟩,⟨Z2139,Z6738,Z2139,Z2139⟩,Z3087,(R Z4344 u106 106)⟩,⟨⟨(R Z1154 u24 24),Z6030,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2318,(R (R Z7016 u40 40) u104 104),Z2318,Z2318⟩,(R u127 Z3295 127),(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5432 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1760 u106 106),Z6318,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2573 113),(R Z7432 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3686⟩,⟨⟨(R u65 Z440 65),(R Z5618 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1934,(R (R Z6603 u40 40) u104 104),Z1934,Z1934⟩,⟨(R u88 Z2900 88),(R Z7794 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3868⟩,⟨⟨(R u79 Z749 79),Z5805,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2155,(R Z6824 u92 92),Z2155,Z2155⟩,(R u127 (R u126 Z3153 126) 127),(R Z4406 u90 90)⟩,⟨⟨Z1256,(R (R Z6074 u40 40) u104 104),Z1256,Z1256⟩,⟨(R (R Z2371 u14 14) u62 62),(R (R Z7075 u40 40) u104 104),(R (R Z2371 u14 14) u62 62),(R (R Z2371 u14 14) u62 62)⟩,Z3393,(R Z4622 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4694,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1364,Z6136,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7171 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3536⟩,⟨⟨(R u65 Z227 65),(R Z5511 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1817,Z6428,Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3746⟩,⟨⟨(R u15 Z531 15),(R Z5714 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1976 u104 104),(R (R Z6647 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2988 u62 62),(R (R (R Z7831 u40 40) u104 104) u116 116),(R Z2988 u62 62),(R Z2988 u62 62)⟩,Z4016⟩,⟨⟨Z917,Z5863,Z917,Z917⟩,⟨Z2241,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2241,Z2241⟩,(R u63 Z3238 63),(R Z4492 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4824 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6188 u82 82) u92 92),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),(R Z7252 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3615⟩,⟨⟨Z300,(R (R Z5544 u90 90) u106 106),Z300,Z300⟩,⟨Z1859,(R Z6488 u92 92),Z1859,Z1859⟩,⟨(R u22 Z2769 22),(R (R Z7685 u92 92) u116 116),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3793⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R Z5741 u96 96),(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨Z2105,Z6710,Z2105,Z2105⟩,(R u127 Z3057 127),Z4318⟩,⟨⟨(R (R Z1071 u86 86) u93 93),Z5998,(R (R Z1071 u86 86) u93 93),(R (R Z1071 u86 86) u93 93)⟩,⟨(R u76 Z2275 76),(R (R Z6979 u92 92) u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u127 Z3260 127),(R Z4534 u96 96)⟩⟩,⟨⟨⟨Z88,(R Z4869 u106 106),Z88,Z88⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6256,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,(R (R Z7284 u82 82) u116 116),Z2541,Z2541⟩,Z3649⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5573 u90 90),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1912,Z6566,Z1912,Z1912⟩,⟨(R u127 Z2840 127),Z7755,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3832⟩,⟨⟨(R u94 (R u78 Z717 78) 94),Z5783,(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨Z2143,(R Z6751 u82 82),Z2143,Z2143⟩,Z3100,Z4352⟩,⟨⟨(R u88 Z1161 88),Z6042,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2342,(R (R Z7020 u40 40) u104 104),Z2342,Z2342⟩,Z3318,Z4584⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5455 u96 96),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1765,(R (R Z6324 u40 40) u104 104),Z1765,Z1765⟩,⟨(R u49 Z2598 49),(R (R Z7461 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3703⟩,⟨⟨(R u65 Z449 65),Z5639,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1944,Z6622,Z1944,Z1944⟩,⟨(R u49 Z2920 49),(R (R Z7801 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3882⟩,⟨⟨(R u79 Z753 79),Z5812,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2191,Z6843,Z2191,Z2191⟩,(R u126 Z3211 126),Z4432⟩,⟨⟨(R Z1285 u90 90),Z6080,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u78 Z2378 78),(R Z7104 u116 116),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3412,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4704,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1390 u92 92),(R (R Z6144 u40 40) u104 104),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2477,(R (R (R Z7195 u40 40) u82 82) u104 104),Z2477,Z2477⟩,Z3553⟩,⟨⟨(R u65 Z238 65),(R (R (R Z5521 u90 90) u93 93) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1822,Z6442,Z1822,Z1822⟩,⟨(R u113 Z2731 113),(R (R (R Z7645 u40 40) u92 92) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3759⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5719 u96 96),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z2016,(R (R Z6652 u40 40) u104 104),Z2016,Z2016⟩,⟨(R u126 Z2992 126),(R Z7852 u116 116),(R u126 Z2992 126),(R u126 Z2992 126)⟩,(R Z4024 u106 106)⟩,⟨⟨(R u84 Z948 84),Z5959,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2245,(R (R Z6925 u40 40) u104 104),Z2245,Z2245⟩,(R u127 Z3248 127),(R Z4502 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4842 u93 93) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6202 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),(R Z7257 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3619⟩,⟨⟨(R u15 Z320 15),(R (R Z5552 u90 90) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1868 u116 116),Z6536,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 Z2787 126),Z7736,(R u126 Z2787 126),(R u126 Z2787 126)⟩,Z3799⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z5750 u96 96),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z2128,Z6716,Z2128,Z2128⟩,Z3068,(R Z4328 u96 96)⟩,⟨⟨(R u22 Z1082 22),Z6006,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u76 Z2286 76),(R (R Z6994 u40 40) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u63 Z3270 63),(R Z4542 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4885 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1733,(R (R Z6268 u40 40) u104 104),Z1733,Z1733⟩,⟨(R u49 Z2545 49),(R Z7292 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3663⟩,⟨⟨(R u88 Z382 88),(R Z5582 u90 90),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1922,(R (R Z6575 u40 40) u104 104),Z1922,Z1922⟩,⟨(R u127 Z2850 127),(R (R Z7769 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3848⟩,⟨⟨(R u15 Z728 15),Z5792,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2147,(R Z6759 u82 82),Z2147,Z2147⟩,(R Z3120 u92 92),Z4360⟩,⟨⟨Z1181,(R Z6054 u92 92),Z1181,Z1181⟩,⟨Z2347,Z7032,Z2347,Z2347⟩,Z3327,(R Z4596 u106 106)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5467,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1788,Z6342,Z1788,Z1788⟩,⟨(R u113 Z2634 113),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3718⟩,⟨⟨Z459,(R (R (R Z5656 u93 93) u96 96) u106 106),Z459,Z459⟩,⟨Z1957,(R (R Z6630 u40 40) u104 104),Z1957,Z1957⟩,⟨(R u113 Z2943 113),(R Z7815 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3930 u96 96)⟩,⟨⟨(R u15 Z767 15),(R Z5821 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2214,(R (R Z6863 u40 40) u104 104),Z2214,Z2214⟩,(R u126 Z3215 126),(R Z4444 u106 106)⟩,⟨⟨Z1291,Z6094,Z1291,Z1291⟩,⟨(R u126 Z2388 126),(R (R Z7130 u40 40) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3420,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1398,(R Z6159 u116 116),Z1398,Z1398⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z7218 u82 82),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3579⟩,⟨⟨(R u22 Z259 22),(R (R Z5534 u90 90) u96 96),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1832,(R Z6456 u92 92),Z1832,Z1832⟩,⟨(R u113 Z2739 113),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3763⟩,⟨⟨(R u79 Z557 79),(R Z5723 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z2028 u104 104),Z6672,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3024 63),Z4032⟩,⟨⟨(R u84 Z952 84),Z5970,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2253,Z6937,Z2253,Z2253⟩,(R u127 Z3252 127),(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4852 u96 96) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R (R Z6208 u40 40) u82 82) u104 104),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2532 113),(R Z7264 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3635⟩,⟨⟨(R u79 Z335 79),(R (R Z5559 u90 90) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1873,Z6546,Z1873,Z1873⟩,⟨(R u126 Z2796 126),Z7744,(R u126 Z2796 126),(R u126 Z2796 126)⟩,Z3813⟩,⟨⟨(R u79 Z659 79),Z5759,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2134 u106 106),Z6729,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3080,Z4336⟩,⟨⟨(R (R (R u22 Z1097 22) u24 24) u30 30),(R Z6019 u116 116),(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨Z2295,Z7007,Z2295,Z2295⟩,(R u63 Z3274 63),Z4554⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5418 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1750,Z6292,Z1750,Z1750⟩,⟨(R u49 Z2549 49),(R (R Z7381 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3672⟩,⟨⟨(R u1 Z414 1),(R (R Z5601 u96 96) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1930,Z6588,Z1930,Z1930⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7780 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3861⟩,⟨⟨(R u15 Z739 15),(R Z5799 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2151,Z6791,Z2151,Z2151⟩,(R u63 Z3137 63),(R (R Z4378 u90 90) u96 96)⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),Z6066,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2353,(R Z7044 u82 82),Z2353,Z2353⟩,Z3352,Z4608⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5477,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1797,(R Z6402 u92 92),Z1797,Z1797⟩,⟨Z2652,Z7485,Z2652,Z2652⟩,Z3726⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z5680 u93 93) u106 106),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1967,(R (R Z6636 u40 40) u104 104),Z1967,Z1967⟩,⟨(R u113 Z2953 113),(R (R Z7822 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3998⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5839 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2223,(R Z6875 u116 116),Z2223,Z2223⟩,(R u126 Z3220 126),Z4462⟩,⟨⟨Z1298,(R Z6104 u82 82),Z1298,Z1298⟩,⟨Z2401,Z7144,Z2401,Z2401⟩,Z3488,(R Z4660 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4680,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1341,Z6130,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3496⟩,⟨⟨(R u65 Z221 65),(R Z5492 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1813,(R (R Z6422 u40 40) u104 104),Z1813,Z1813⟩,⟨(R Z2672 u20 20),(R (R Z7598 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3741⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R (R Z5710 u96 96) u106 106),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R Z1973 u104 104),(R (R (R Z6644 u40 40) u104 104) u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2968,(R (R Z7828 u40 40) u104 104),Z2968,Z2968⟩,(R Z4008 u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5848 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2237,(R (R Z6905 u82 82) u92 92),Z2237,Z2237⟩,(R u63 Z3234 63),(R Z4480 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4819 u90 90) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1470 u30 30),(R Z6176 u82 82),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2514 49),(R (R (R Z7235 u82 82) u92 92) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3595⟩,⟨⟨(R u78 Z288 78),(R (R Z5539 u90 90) u96 96),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1846,(R Z6472 u92 92),Z1846,Z1846⟩,⟨Z2753,(R (R (R Z7672 u40 40) u92 92) u104 104),Z2753,Z2753⟩,Z3771⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R (R Z5735 u96 96) u106 106),(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z2087,Z6696,Z2087,Z2087⟩,(R u127 Z3050 127),Z4042⟩,⟨⟨Z1037,Z5992,Z1037,Z1037⟩,⟨(R Z2264 u12 12),(R (R Z6964 u40 40) u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u127 Z3257 127),(R (R Z4526 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6230 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3644⟩,⟨⟨(R u79 Z346 79),(R (R Z5567 u90 90) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1896,(R Z6558 u116 116),Z1896,Z1896⟩,⟨(R u63 Z2826 63),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3829⟩,⟨⟨(R u94 (R u78 Z714 78) 94),Z5775,(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z2140,(R (R Z6741 u40 40) u104 104),Z2140,Z2140⟩,Z3091,Z4346⟩,⟨⟨(R u88 Z1156 88),(R Z6034 u82 82),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2319,(R (R Z7017 u40 40) u104 104),Z2319,Z2319⟩,(R u127 Z3296 127),Z4568⟩⟩,⟨⟨⟨Z141,(R Z5436 u106 106),Z141,Z141⟩,⟨Z1761,Z6320,Z1761,Z1761⟩,⟨(R u113 Z2575 113),(R (R Z7446 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3697⟩,⟨⟨(R u65 Z441 65),Z5620,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1941,(R (R Z6604 u40 40) u104 104),Z1941,Z1941⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7797 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3875⟩,⟨⟨(R u79 Z750 79),Z5807,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2156,(R Z6828 u92 92),Z2156,Z2156⟩,(R u126 Z3208 126),(R Z4410 u90 90)⟩,⟨⟨Z1259,(R (R Z6075 u40 40) u104 104),Z1259,Z1259⟩,⟨(R (R Z2373 u14 14) u62 62),Z7097,(R (R Z2373 u14 14) u62 62),(R (R Z2373 u14 14) u62 62)⟩,Z3395,(R Z4624 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4696,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1382,Z6140,Z1382,Z1382⟩,⟨Z2454,(R (R (R Z7181 u40 40) u82 82) u104 104),Z2454,Z2454⟩,Z3538⟩,⟨⟨(R u65 Z232 65),(R (R Z5514 u90 90) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1818,Z6434,Z1818,Z1818⟩,⟨(R u49 Z2707 49),(R (R Z7616 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3747⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5715 u96 96),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1977,(R (R Z6648 u40 40) u104 104),Z1977,Z1977⟩,⟨Z2989,(R (R Z7832 u40 40) u104 104),Z2989,Z2989⟩,Z4018⟩,⟨⟨(R Z939 u20 20),Z5954,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2242,(R Z6912 u82 82),Z2242,Z2242⟩,(R u63 Z3241 63),(R Z4496 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4827 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6194 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z7254 u82 82) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3616⟩,⟨⟨(R u15 Z305 15),(R Z5545 u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6490 u92 92),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2774 u62 62),Z7733,(R Z2774 u62 62),(R Z2774 u62 62)⟩,Z3794⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R Z5743 u96 96),(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨Z2107,Z6712,Z2107,Z2107⟩,(R u127 Z3061 127),Z4320⟩,⟨⟨(R Z1072 u86 86),(R (R Z6002 u40 40) u104 104),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2276,(R Z6980 u92 92),Z2276,Z2276⟩,(R u127 Z3261 127),(R Z4536 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4872,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6264,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),(R Z7285 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3651⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5577 u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1918,Z6568,Z1918,Z1918⟩,⟨(R u127 Z2846 127),(R Z7760 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3842⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z5784,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z2144,(R (R Z6752 u82 82) u92 92),Z2144,Z2144⟩,Z3109,Z4354⟩,⟨⟨(R u88 Z1162 88),Z6044,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2343,(R (R Z7021 u40 40) u104 104),Z2343,Z2343⟩,Z3320,Z4590⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z5457 u96 96) u106 106),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1770,Z6328,Z1770,Z1770⟩,⟨(R u49 Z2610 49),(R (R Z7468 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3704⟩,⟨⟨(R u65 Z450 65),Z5641,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1950 u40 40),Z6624,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2921 49),(R (R Z7802 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3884⟩,⟨⟨(R u79 Z754 79),(R Z5817 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2197,(R (R Z6849 u40 40) u104 104),Z2197,Z2197⟩,(R u126 (R u94 Z3212 94) 126),Z4436⟩,⟨⟨(R (R Z1286 u90 90) u93 93),Z6082,(R (R Z1286 u90 90) u93 93),(R (R Z1286 u90 90) u93 93)⟩,⟨(R u126 Z2382 126),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3413,Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1392 u92 92),Z6148,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2478 u40 40),(R Z7197 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3560⟩,⟨⟨(R u65 Z239 65),(R (R Z5530 u90 90) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1826,Z6446,Z1826,Z1826⟩,⟨(R u113 Z2732 113),(R Z7647 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3760⟩,⟨⟨(R u79 Z550 79),(R Z5720 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z2024 u104 104),Z6656,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u126 Z3002 126),Z4026⟩,⟨⟨(R u84 Z949 84),(R Z5962 u82 82),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2247,Z6933,Z2247,Z2247⟩,(R u127 Z3249 127),(R Z4504 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4845 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6204 u82 82),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2529 113),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3620⟩,⟨⟨(R u79 Z328 79),(R Z5554 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z6542 u40 40) u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u126 Z2790 126),Z7737,(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3800⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z5754 u106 106),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R Z2130 u106 106),Z6722,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3071,Z4330⟩,⟨⟨(R u22 Z1083 22),Z6008,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u76 Z2287 76),Z6997,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u63 Z3271 63),(R Z4544 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4890,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1735,Z6272,Z1735,Z1735⟩,⟨(R u49 Z2546 49),(R (R Z7355 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3665⟩,⟨⟨(R u88 Z391 88),(R Z5584 u90 90),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1923,(R (R Z6576 u40 40) u104 104),Z1923,Z1923⟩,⟨(R u127 Z2852 127),(R (R Z7776 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3849⟩,⟨⟨(R u15 Z730 15),(R Z5796 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2148,(R Z6762 u82 82),Z2148,Z2148⟩,(R (R Z3121 u92 92) u116 116),Z4362⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R Z6056 u92 92),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2348,(R Z7034 u116 116),Z2348,Z2348⟩,Z3335,Z4600⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5469,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1789,Z6344,Z1789,Z1789⟩,⟨(R u113 Z2635 113),(R (R Z7472 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3719⟩,⟨⟨Z469,(R (R Z5659 u93 93) u96 96),Z469,Z469⟩,⟨Z1958,(R (R Z6631 u40 40) u104 104),Z1958,Z1958⟩,⟨(R u113 Z2946 113),(R (R Z7819 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3990⟩,⟨⟨(R u15 Z768 15),Z5828,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2217,(R (R Z6864 u40 40) u104 104),Z2217,Z2217⟩,(R u126 (R u94 Z3216 94) 126),Z4452⟩,⟨⟨Z1292,Z6096,Z1292,Z1292⟩,⟨(R u78 Z2389 78),Z7136,(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3460,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4806 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1401,Z6162,Z1401,Z1401⟩,⟨(R (R Z2505 u80 80) u104 104),(R (R (R Z7220 u40 40) u82 82) u104 104),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3585⟩,⟨⟨(R u22 Z263 22),(R (R (R Z5535 u90 90) u96 96) u106 106),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1833,(R Z6458 u92 92),Z1833,Z1833⟩,⟨(R u113 Z2743 113),(R (R (R Z7668 u40 40) u92 92) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3764⟩,⟨⟨(R u76 Z593 76),(R (R Z5725 u96 96) u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z2029,(R Z6678 u116 116),Z2029,Z2029⟩,(R u63 Z3025 63),Z4034⟩,⟨⟨Z969,Z5979,Z969,Z969⟩,⟨Z2254,(R (R Z6939 u40 40) u104 104),Z2254,Z2254⟩,(R u127 Z3253 127),(R Z4518 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4854 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1659,(R Z6212 u82 82),Z1659,Z1659⟩,⟨(R u113 Z2533 113),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3637⟩,⟨⟨(R u79 Z340 79),(R Z5561 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1887,Z6548,Z1887,Z1887⟩,⟨(R Z2802 u86 86),Z7746,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3814⟩,⟨⟨(R u78 Z702 78),Z5764,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z2135,(R Z6731 u82 82),Z2135,Z2135⟩,Z3084,Z4338⟩,⟨⟨(R (R (R u22 Z1098 22) u24 24) u30 30),Z6022,(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z2300,(R (R Z7009 u40 40) u104 104),Z2300,Z2300⟩,(R u127 (R u126 Z3291 126) 127),Z4556⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5420 u90 90) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1754,Z6298,Z1754,Z1754⟩,⟨(R u49 Z2550 49),(R (R Z7382 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3680⟩,⟨⟨(R u1 Z415 1),(R Z5604 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1931,(R Z6590 u116 116),Z1931,Z1931⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7781 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3863⟩,⟨⟨(R u15 Z741 15),(R Z5800 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2152,Z6813,Z2152,Z2152⟩,(R u63 Z3140 63),(R Z4384 u90 90)⟩,⟨⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z6068,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2359,(R (R (R Z7046 u40 40) u82 82) u104 104),Z2359,Z2359⟩,Z3357,Z4610⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z5481 u106 106),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1799,Z6410,Z1799,Z1799⟩,⟨Z2664,(R Z7486 u116 116),Z2664,Z2664⟩,Z3729⟩,⟨⟨(R Z483 u12 12),(R Z5683 u93 93),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1968,(R (R Z6639 u40 40) u104 104),Z1968,Z1968⟩,⟨(R u113 Z2955 113),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4000⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5841 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2224,(R Z6881 u116 116),Z2224,Z2224⟩,(R u126 (R u94 Z3221 94) 126),(R (R Z4470 u93 93) u96 96)⟩,⟨⟨Z1302,Z6108,Z1302,Z1302⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7145 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3489,(R Z4662 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1343,Z6131,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7156 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3498⟩,⟨⟨(R u65 Z225 65),Z5504,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1814,(R (R Z6424 u40 40) u104 104),Z1814,Z1814⟩,⟨(R Z2673 u20 20),Z7604,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3742⟩,⟨⟨Z512,(R Z5711 u96 96),Z512,Z512⟩,⟨(R Z1974 u104 104),(R (R Z6645 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2986 u62 62),(R (R Z7829 u40 40) u104 104),(R Z2986 u62 62),(R Z2986 u62 62)⟩,Z4012⟩,⟨⟨(R u22 Z882 22),Z5855,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z2238,(R Z6907 u82 82),Z2238,Z2238⟩,(R u63 Z3235 63),(R Z4484 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4821 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1471 u30 30),(R Z6182 u82 82),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2515 49),(R (R Z7236 u82 82) u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3613⟩,⟨⟨(R u78 Z291 78),(R (R Z5540 u90 90) u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1848,(R Z6479 u92 92),Z1848,Z1848⟩,⟨Z2756,(R Z7680 u92 92),Z2756,Z2756⟩,Z3773⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R Z5736 u96 96) u106 106),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z2102,(R Z6702 u116 116),Z2102,Z2102⟩,(R u127 Z3051 127),Z4044⟩,⟨⟨Z1065,Z5994,Z1065,Z1065⟩,⟨Z2273,(R (R (R Z6975 u40 40) u92 92) u104 104),Z2273,Z2273⟩,(R u127 Z3258 127),(R (R Z4528 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6232 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3645⟩,⟨⟨Z349,(R (R Z5568 u90 90) u106 106),Z349,Z349⟩,⟨Z1897,(R Z6559 u116 116),Z1897,Z1897⟩,⟨(R u127 Z2834 127),(R (R Z7752 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3830⟩,⟨⟨(R u78 Z715 78),Z5777,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z2141,Z6747,Z2141,Z2141⟩,Z3094,Z4348⟩,⟨⟨(R u88 Z1158 88),(R Z6036 u82 82),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2326,(R (R Z7018 u40 40) u104 104),Z2326,Z2326⟩,(R u127 Z3298 127),Z4576⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5441,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1762 u106 106),(R (R Z6322 u40 40) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2594,(R (R Z7454 u40 40) u104 104),Z2594,Z2594⟩,Z3699⟩,⟨⟨(R u65 Z446 65),Z5621,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1942,Z6608,Z1942,Z1942⟩,⟨Z2912,(R (R Z7798 u40 40) u104 104),Z2912,Z2912⟩,Z3880⟩,⟨⟨(R u79 Z751 79),Z5809,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2157,Z6839,Z2157,Z2157⟩,(R u126 Z3209 126),(R Z4426 u96 96)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R (R Z6076 u40 40) u104 104),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2374 u14 14) u62 62),Z7098,(R (R Z2374 u14 14) u62 62),(R (R Z2374 u14 14) u62 62)⟩,Z3397,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4698,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1388 u92 92),(R (R Z6142 u40 40) u104 104),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2475 u40 40),(R Z7192 u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3540⟩,⟨⟨(R u65 Z233 65),(R Z5517 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1820,(R Z6438 u116 116),Z1820,Z1820⟩,⟨(R u49 Z2719 49),(R (R Z7617 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3756⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5717 u96 96),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z2001 u40 40),(R (R Z6650 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2990 u62 62),Z7838,(R Z2990 u62 62),(R Z2990 u62 62)⟩,Z4020⟩,⟨⟨(R Z940 u20 20),Z5956,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2243,(R (R Z6914 u82 82) u116 116),Z2243,Z2243⟩,(R u63 Z3244 63),(R Z4498 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4834,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6196 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),(R Z7255 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3617⟩,⟨⟨(R u15 Z308 15),(R Z5547 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1866 u104 104),(R Z6492 u92 92),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z2781 126),(R (R Z7734 u40 40) u104 104),(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3795⟩,⟨⟨(R u15 Z631 15),(R Z5745 u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z2108,Z6713,Z2108,Z2108⟩,(R u127 Z3062 127),(R Z4322 u93 93)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),(R (R Z6003 u40 40) u104 104),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u76 Z2277 76),(R Z6981 u92 92),(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u127 Z3263 127),(R Z4538 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4879,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1712,(R (R Z6266 u40 40) u104 104),Z1712,Z1712⟩,⟨(R u49 Z2543 49),(R (R Z7290 u82 82) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3656⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5579 u90 90),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1919,Z6572,Z1919,Z1919⟩,⟨(R u127 Z2847 127),Z7764,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3843⟩,⟨⟨(R u15 Z726 15),Z5786,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2145,(R Z6754 u82 82),Z2145,Z2145⟩,(R Z3118 u116 116),Z4356⟩,⟨⟨(R u88 Z1165 88),Z6050,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2344,(R Z7028 u116 116),Z2344,Z2344⟩,Z3324,Z4592⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R Z5462 u96 96),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1786,Z6334,Z1786,Z1786⟩,⟨(R u113 Z2632 113),(R (R Z7469 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3706⟩,⟨⟨(R u65 Z452 65),Z5648,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1955,Z6628,Z1955,Z1955⟩,⟨(R u49 Z2932 49),Z7804,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3885⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z5818 u106 106),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨Z2210,Z6851,Z2210,Z2210⟩,(R u126 (R u94 Z3213 94) 126),Z4440⟩,⟨⟨(R Z1287 u93 93),Z6086,(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u78 Z2383 78),(R Z7113 u92 92),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3417,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1393,Z6155,Z1393,Z1393⟩,⟨(R Z2479 u40 40),(R (R Z7199 u82 82) u116 116),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3575⟩,⟨⟨Z244,(R (R Z5532 u90 90) u96 96),Z244,Z244⟩,⟨Z1827,Z6448,Z1827,Z1827⟩,⟨(R u113 Z2733 113),(R (R (R Z7653 u40 40) u92 92) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3761⟩,⟨⟨(R u79 Z551 79),(R Z5721 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z2025 u104 104),(R Z6662 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R (R Z3015 u90 90) u106 106),Z4028⟩,⟨⟨(R u84 Z950 84),(R Z5964 u82 82),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2248,(R Z6934 u92 92),Z2248,Z2248⟩,(R u127 Z3250 127),(R Z4508 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4849 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R (R Z6206 u40 40) u82 82) u104 104),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2530 113),(R Z7260 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3632⟩,⟨⟨(R u79 Z331 79),(R Z5555 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z6543 u40 40) u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2791,(R (R Z7741 u40 40) u104 104),Z2791,Z2791⟩,Z3810⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z5755,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z2131 u106 106),Z6723,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3073,Z4332⟩,⟨⟨(R u22 Z1086 22),Z6010,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u76 Z2288 76),Z6999,(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u63 Z3272 63),(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4894,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1736,Z6276,Z1736,Z1736⟩,⟨(R u49 Z2547 49),(R (R Z7363 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3666⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z5598 u96 96),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1924,Z6580,Z1924,Z1924⟩,⟨Z2859,(R (R Z7777 u40 40) u104 104),Z2859,Z2859⟩,Z3854⟩,⟨⟨(R u15 Z732 15),(R Z5797 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2149,(R Z6763 u82 82),Z2149,Z2149⟩,(R (R Z3122 u92 92) u116 116),Z4364⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),Z6062,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2349,(R Z7035 u116 116),Z2349,Z2349⟩,Z3341,Z4604⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z5471,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1791,Z6346,Z1791,Z1791⟩,⟨(R u113 Z2636 113),(R (R Z7473 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3722⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z5673 u93 93) u106 106),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1959,(R (R Z6632 u40 40) u104 104),Z1959,Z1959⟩,⟨(R u113 Z2947 113),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3992⟩,⟨⟨Z811,Z5832,Z811,Z811⟩,⟨Z2218,(R (R (R Z6866 u40 40) u104 104) u116 116),Z2218,Z2218⟩,(R u126 Z3217 126),Z4456⟩,⟨⟨Z1296,Z6098,Z1296,Z1296⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z7138 u40 40) u104 104),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3465,(R Z4652 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4813 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1407,Z6166,Z1407,Z1407⟩,⟨(R u49 Z2509 49),(R (R Z7224 u82 82) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3589⟩,⟨⟨(R u78 Z275 78),(R (R Z5536 u90 90) u96 96),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1834,(R Z6460 u92 92),Z1834,Z1834⟩,⟨(R u113 Z2744 113),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3765⟩,⟨⟨(R u76 Z595 76),(R Z5727 u96 96),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z2083,Z6688,Z2083,Z2083⟩,(R u63 Z3037 63),Z4036⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R Z5982 u92 92),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2256,Z6941,Z2256,Z2256⟩,(R u127 Z3254 127),(R Z4520 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4857 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6220 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3639⟩,⟨⟨(R u79 Z341 79),(R Z5562 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1892,Z6550,Z1892,Z1892⟩,⟨Z2806,(R (R Z7748 u40 40) u104 104),Z2806,Z2806⟩,Z3823⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R Z5768 u106 106),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z2137,Z6735,Z2137,Z2137⟩,Z3085,Z4340⟩,⟨⟨Z1129,Z6026,Z1129,Z1129⟩,⟨Z2303,Z7012,Z2303,Z2303⟩,(R u127 (R u126 Z3292 126) 127),Z4558⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5424 u90 90) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1757,(R Z6304 u92 92),Z1757,Z1757⟩,⟨(R u49 Z2551 49),Z7419,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3682⟩,⟨⟨(R u65 Z434 65),(R Z5605 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1932,Z6598,Z1932,Z1932⟩,⟨(R (R Z2885 u24 24) u40 40),Z7783,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3864⟩,⟨⟨(R u79 Z747 79),Z5802,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2153,Z6817,Z2153,Z2153⟩,(R u127 (R u126 Z3151 126) 127),(R Z4386 u90 90)⟩,⟨⟨Z1235,Z6070,Z1235,Z1235⟩,⟨(R Z2369 u62 62),(R (R Z7050 u82 82) u116 116),(R Z2369 u62 62),(R Z2369 u62 62)⟩,Z3359,Z4612⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5488 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1808,Z6411,Z1808,Z1808⟩,⟨(R Z2669 u20 20),(R (R (R Z7571 u40 40) u92 92) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3733⟩,⟨⟨(R Z484 u14 14),(R (R Z5689 u93 93) u106 106),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1969,(R (R Z6640 u40 40) u104 104),Z1969,Z1969⟩,⟨(R u113 Z2956 113),(R (R Z7825 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4002 u93 93)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5843 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2225,(R Z6884 u82 82),Z2225,Z2225⟩,(R u126 (R u94 Z3222 94) 126),(R (R Z4472 u93 93) u96 96)⟩,⟨⟨Z1303,Z6110,Z1303,Z1303⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7152 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3491,(R Z4664 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19869 ok19869)
