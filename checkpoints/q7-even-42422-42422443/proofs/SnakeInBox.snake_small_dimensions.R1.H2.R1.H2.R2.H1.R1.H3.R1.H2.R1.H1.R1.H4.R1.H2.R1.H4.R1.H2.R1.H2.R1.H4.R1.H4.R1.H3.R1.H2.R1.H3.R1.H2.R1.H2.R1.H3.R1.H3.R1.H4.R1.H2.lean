import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s36559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 8707836055084459556872) (lf 57349)) (node (lf 3691372583) (lf 1008926174237950042) (lf 1044946171204436042) (lf 3691372583)) (node (lf 1843407) (lf 8265105211006091182126) (lf 1843407) (lf 1843407)) (node (lf 16175194349) (lf 945837291984273428) (lf 16175194349) (lf 16175194349))) (node (node (lf 9597722763) (lf 774708755769425936) (lf 81370034765844) (lf 9597722763)) (node (lf 12953444525) (lf 837748700360425488) (lf 12953444525) (lf 12953444525)) (node (lf 8120901719) (lf 1135007169977581622) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077785) (lf 122606687322150) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10134659219) (lf 963864889196724268) (lf 972885277557686308) (lf 10134659219)) (node (lf 16711606453) (lf 819740898920677404) (lf 16711606453) (lf 16711606453)) (node (lf 1892581) (lf 1080981565829988424) (lf 1892581) (lf 1892581)) (node (lf 974959) (lf 1004418179181199434) (lf 974959) (lf 974959))) (node (node (lf 6241361933) (lf 927848738104918074) (lf 891806190882308138) (lf 6241361933)) (node (lf 1630403) (lf 8043618180232095678508) (lf 1630403) (lf 1630403)) (node (lf 136355549880550) (lf 1004418174752014344) (lf 136355549880550) (lf 136355549880550)) (node (lf 3522847) (lf 8707493781512778776584) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597575) (lf 3342685) (lf 972854491231846412) (lf 1597575)) (node (lf 162734700544036) (lf 1135043458626453624) (lf 9003056061838852423768) (lf 162734700544036)) (node (lf 133605361377491) (lf 7084387492795500675124) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 91265840758820) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887652997286160605194) (lf 963877532305375248) (lf 8560090972305744085012) (lf 9887652997286160605194)) (node (lf 1466419) (lf 1116971880478736400) (lf 1466419) (lf 1466419)) (node (lf 67626072694859) (lf 1008908577555415098) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905641238745) (lf 1062972119015325738) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12147990677) (lf 837765199141748782) (lf 1062968266563715108) (lf 12147990677)) (node (lf 138001260109979) (lf 9150449837458353291292) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876069) (lf 9150548944137946316878) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 115455097012306) (lf 1958079) (lf 1958079))) (node (node (lf 221199) (lf 927848738507571264) (lf 8560181060790966075442) (lf 221199)) (node (lf 963883583311200390) (lf 1008900880974020652) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9224444023324234301610) (lf 1004384090159480844) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326251) (lf 891787497707962376) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3260781) (lf 8560054939110678544396) (lf 4630683653)) (node (lf 8633913991695816810658) (lf 6715389541134645952528) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7852417045) (lf 963869282075738164) (lf 7852417045) (lf 7852417045)) (node (lf 8121131109) (lf 118760074313764) (lf 8121131109) (lf 8121131109))) (node (node (lf 1171471) (lf 837759151358033948) (lf 9002956945263654748180) (lf 1171471)) (node (lf 8929043885775664726162) (lf 6641602571436743295004) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332555816989) (lf 1008911876090298432) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 1004413780731969604) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237129) (lf 878301994975412276) (lf 7969795171841569341478) (lf 1237129)) (node (lf 8389091357) (lf 8265123215508996046876) (lf 8389091357) (lf 8389091357)) (node (lf 16443547845) (lf 9150593986731289870426) (lf 16443547845) (lf 16443547845)) (node (lf 17249050817) (lf 1062968272133914712) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564815) (lf 1116999922857476160) (lf 9002902928456405270596) (lf 1564815)) (node (lf 12101532535098123517960) (lf 8855446056262632734764) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 139104396091565) (lf 945832893937762316) (lf 139104396091565) (lf 139104396091565)) (node (lf 3277117) (lf 6567806576947399835656) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355786375) (lf 3539321) (lf 8707836057283482812428) (lf 13355786375)) (node (lf 15906218155) (lf 9297942718657935556624) (lf 15906218155) (lf 15906218155)) (node (lf 103367511432038939215151126) (lf 9298140896832749518900) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 860285396503117862) (lf 2023543) (lf 2023543))) (node (node (lf 10035172900632860393480) (lf 1116999920441557020) (lf 1062940778772611108) (lf 10035172900632860393480)) (node (lf 134702322573461) (lf 7895990175650529263644) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827031) (lf 8855419045659984740416) (lf 1827031) (lf 1827031)) (node (lf 8389501021) (lf 1098986069003329604) (lf 8389501021) (lf 8389501021))) (node (node (lf 6107389979) (lf 878304194132918326) (lf 972868785151868966) (lf 6107389979)) (node (lf 516151) (lf 7084360466799689891884) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 105012487553032) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 1062977070374420584) (lf 3244301) (lf 3244301))) (node (node (lf 15100813457) (lf 963883583041880142) (lf 9003056050843736145988) (lf 15100813457)) (node (lf 13624713357) (lf 8264979110216524578862) (lf 13624713357) (lf 13624713357)) (node (lf 16175194343) (lf 81370236092436) (lf 16175194343) (lf 16175194343)) (node (lf 3211591) (lf 882780299929878536) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 90119) (lf 3359063) (lf 8707908112678497615880) (lf 90119)) (node (lf 56628540203047) (lf 1135026963804553306) (lf 972892974407680082) (lf 56628540203047)) (node (lf 16174932113) (lf 8855446057362144362542) (lf 16174932113) (lf 16174932113)) (node (lf 16175177961) (lf 1004421474092253204) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476787339) (lf 819744752043212816) (lf 6567788569145960087572) (lf 11476787339)) (node (lf 16174817455) (lf 9297996761853464100880) (lf 16174817455) (lf 16174817455)) (node (lf 6510288969) (lf 9298122883533751631926) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164312) (lf 1098969576328912934) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013723795) (lf 1008900885470511148) (lf 1098986069003108388) (lf 12013723795)) (node (lf 1581237) (lf 837755297430192156) (lf 1581237) (lf 1581237)) (node (lf 1876131) (lf 1080983764853276744) (lf 1876131) (lf 1876131)) (node (lf 2105595) (lf 111057050501194) (lf 2105595) (lf 2105595))) (node (node (lf 720662262378037388) (lf 981891933633462330) (lf 972870984175124522) (lf 720662262378037388)) (node (lf 11953940559313576148996) (lf 9297996777246626889772) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742795) (lf 74773166784520) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 7231790284410349322248) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3440993) (lf 1098955282677268492) (lf 1335443)) (node (lf 32438747504683) (lf 6715317483540607893520) (lf 9003074085033454960744) (lf 32438747504683)) (node (lf 1089988771729391762) (lf 8855274923874838855732) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 105015306240036) (lf 16443662547) (lf 16443662547))) (node (node (lf 95118293049483) (lf 1116982327450206224) (lf 7969876226739257507860) (lf 95118293049483)) (node (lf 63225878470707) (lf 8265105194513416765456) (lf 63225878470707) (lf 63225878470707)) (node (lf 104576584825607806998102042) (lf 7896134307331279798330) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249018089) (lf 1004410480989077554) (lf 17249018089) (lf 17249018089))) (node (node (lf 5838659603) (lf 107214061240366) (lf 134148203970596) (lf 5838659603)) (node (lf 1126004372998078618) (lf 981870486714122268) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258149) (lf 9150593980134220103758) (lf 7047258149) (lf 7047258149)) (node (lf 8658067569) (lf 1044957723190165586) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 981890277923356707) (lf 972875382221635634) (lf 1319067)) (node (lf 48933166964805) (lf 7896134299634698403884) (lf 48933166964805) (lf 48933166964805)) (node (lf 110016824881924623630630956) (lf 860278797688422412) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3506479) (lf 1044909887320260616) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221568645) (lf 3375473) (lf 7305793435686459179020) (lf 13221568645)) (node (lf 1417261) (lf 7600833256674315042832) (lf 1417261) (lf 1417261)) (node (lf 7852466245) (lf 1116991671688036404) (lf 7852466245) (lf 7852466245)) (node (lf 136905641320629) (lf 6376095780) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5301739535) (lf 89620667236380) (lf 1044916484390486036) (lf 5301739535)) (node (lf 3557187621) (lf 774704902646890524) (lf 3557187621) (lf 3557187621)) (node (lf 8389402717) (lf 7896134310629814681664) (lf 8389402717) (lf 8389402717)) (node (lf 16846315739) (lf 972885284470063172) (lf 16846315739) (lf 16846315739))) (node (node (lf 14563942549) (lf 98966985834548) (lf 9002812839971183280166) (lf 14563942549)) (node (lf 4362444829) (lf 9150593952646429409308) (lf 4362444829) (lf 4362444829)) (node (lf 7047274535) (lf 9298276025712291807322) (lf 7047274535) (lf 7047274535)) (node (lf 17248952513) (lf 1098997064119607384) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346525) (lf 1135014321366990912) (lf 945863680062013508) (lf 4362346525)) (node (lf 12175256455500754599946) (lf 9298239971626505338924) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676909) (lf 1004421473555382284) (lf 15906676909) (lf 15906676909)) (node (lf 3440961) (lf 765686709618032648) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 1098955282677727244) (lf 13355901063)) (node (lf 1433647) (lf 810727102596153360) (lf 1433647) (lf 1433647)) (node (lf 119311441748119) (lf 9150666023434607001652) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 1004410480183771174) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784712) (lf 810742501865848876) (lf 972870983906312228) (lf 1224996691971784712)) (node (lf 65424633258023) (lf 9297942725255005323292) (lf 65424633258023) (lf 65424633258023)) (node (lf 12986944728738600517664) (lf 9150593972437638709312) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1153060609606975724) (lf 1004418178912763974) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698127515) (lf 927848737836482614) (lf 1098969576328888358) (lf 14698127515)) (node (lf 1564855) (lf 8043591158634331406380) (lf 1564855) (lf 1564855)) (node (lf 7584161893) (lf 1004393985495842824) (lf 7584161893) (lf 7584161893)) (node (lf 3375377) (lf 1099005867393450088) (lf 3375377) (lf 3375377))) (node (node (lf 352291) (lf 1080977171206242382) (lf 8560235114981610897478) (lf 352291)) (node (lf 1941645) (lf 8043645202929371578414) (lf 1941645) (lf 1941645)) (node (lf 16040943791) (lf 1004393986301149204) (lf 16040943791) (lf 16040943791)) (node (lf 3375433) (lf 7748524298456525225992) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 7231790286609372577804) (lf 1106053)) (node (lf 1035927981531652258) (lf 1117015860944044099) (lf 1044950569250947154) (lf 1035927981531652258)) (node (lf 16175079569) (lf 6863008549512073887796) (lf 16175079569) (lf 16175079569)) (node (lf 17248952553) (lf 1044916484390510612) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624500363) (lf 864780748316999696) (lf 747678908178284564) (lf 13624500363)) (node (lf 16174653585) (lf 8043645186436697161744) (lf 16174653585) (lf 16174653585)) (node (lf 136904298930391) (lf 864793387868880954) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775554777) (lf 1004410480452206634) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161436819) (lf 1116987276527599660) (lf 972888576092618788) (lf 14161436819)) (node (lf 136352328237236) (lf 9150422815860589019164) (lf 136352328237236) (lf 136352328237236)) (node (lf 1892515) (lf 1117015860944044104) (lf 1892515) (lf 1892515)) (node (lf 2105535) (lf 1044957722653294666) (lf 2105535) (lf 2105535))) (node (node (lf 86321998758028) (lf 1080971125435793466) (lf 1098971775352143914) (lf 86321998758028)) (node (lf 98531217821735768226848834) (lf 8043645201829859950636) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7181262891) (lf 1044957718224109576) (lf 7181262891) (lf 7181262891)) (node (lf 3424553) (lf 7969660047360073564168) (lf 3424553) (lf 3424553)))) (node (node (node (lf 872488965) (lf 3539297) (lf 7453232280287582666764) (lf 872488965)) (node (lf 90068884532266470469812234) (lf 7600761199080276983824) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5973368901) (lf 7600923348458071916596) (lf 5973368901) (lf 5973368901)) (node (lf 16846315731) (lf 108864469516324) (lf 16846315731) (lf 16846315731))) (node (node (lf 95118293082253) (lf 774708756574732316) (lf 7969885233938512265236) (lf 95118293082253)) (node (lf 92487031301390908245950482) (lf 9298140877041540218896) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407790235) (lf 9150566947541339553850) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056315) (lf 1004421476105519154) (lf 2056315) (lf 2056315))) (node (node (lf 1499287) (lf 1008913530592428078) (lf 6567806593440074252326) (lf 1499287)) (node (lf 4362559533) (lf 1134992876326420508) (lf 4362559533) (lf 4362559533)) (node (lf 7852564549) (lf 8855419057754612645974) (lf 7852564549) (lf 7852564549)) (node (lf 8658034785) (lf 1098993765584724050) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826977) (lf 1008911876090232867) (lf 1098976173398655026) (lf 1826977)) (node (lf 48933166964745) (lf 8043744281021662281772) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429788193594314358828) (lf 882810539720867852) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3277107) (lf 6567788562548890320904) (lf 3277107) (lf 3277107)))) (node (node (node (lf 882786900221427845) (lf 3506545) (lf 9002893890470824935436) (lf 882786900221427845)) (node (lf 3020251149) (lf 8855211853688846254096) (lf 3020251149) (lf 3020251149)) (node (lf 6241689621) (lf 9150512901047276126260) (lf 6241689621) (lf 6241689621)) (node (lf 136905641205941) (lf 127558314950692) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11745239183) (lf 963877533110681628) (lf 9003056024455457079316) (lf 11745239183)) (node (lf 64324987412517) (lf 8264916049926136627228) (lf 64324987412517) (lf 64324987412517)) (node (lf 12839492374438441861148) (lf 9150512907644345892928) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846119099) (lf 107758515617860) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319049) (lf 981891933230809140) (lf 8560172046994641551398) (lf 1319049)) (node (lf 8389042221) (lf 9298275991627431346204) (lf 8389042221) (lf 8389042221)) (node (lf 15638257863) (lf 9298276037806919712880) (lf 15638257863) (lf 15638257863)) (node (lf 3187075) (lf 127558314950748) (lf 3187075) (lf 3187075))) (node (node (lf 6510092321) (lf 119859854393416) (lf 972885277826285636) (lf 6510092321)) (node (lf 15772278987) (lf 7084360467899201519662) (lf 15772278987) (lf 15772278987)) (node (lf 7584211051) (lf 1044940126306500620) (lf 7584211051) (lf 7584211051)) (node (lf 3547567) (lf 7305712368694143107080) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1140924423) (lf 3506559) (lf 747678904554389524) (lf 1140924423)) (node (lf 11745452199) (lf 8264952072126085890064) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061571270) (lf 8264979114614571089974) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 909818390569893926) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940489) (lf 837764093187670060) (lf 882803388063301668) (lf 9731940489)) (node (lf 12282388647) (lf 810733699665920028) (lf 12282388647) (lf 12282388647)) (node (lf 17248821465) (lf 9298276011418640646208) (lf 17248821465) (lf 17248821465)) (node (lf 139105000128748) (lf 122608834805830) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 14698111115) (lf 1080971125167358006) (lf 7748434245155675324458) (lf 14698111115)) (node (lf 1581217) (lf 9297969755648862617644) (lf 1581217) (lf 1581217)) (node (lf 8121032777) (lf 882810539452432392) (lf 8121032777) (lf 8121032777)) (node (lf 3522833) (lf 630578717038575624) (lf 3522833) (lf 3522833))) (node (node (lf 1466531) (lf 1135020366734786638) (lf 8707836089169320017990) (lf 1466531)) (node (lf 61028197556295) (lf 9298023799943902789678) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 1004400583371014164) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162443) (lf 8707754990291166740488) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 747674506507878412) (lf 1597573)) (node (lf 2617548809) (lf 1117024659922944112) (lf 1044953867785830488) (lf 2617548809)) (node (lf 5839151123) (lf 8264961099116549947444) (lf 5839151123) (lf 5839151123)) (node (lf 1990771) (lf 1062972117538930708) (lf 1990771) (lf 1990771))) (node (node (lf 24740152582149) (lf 107212047974416) (lf 9002776801278559600660) (lf 24740152582149)) (node (lf 131953073684624) (lf 9298023783451228373008) (lf 131953073684624) (lf 131953073684624)) (node (lf 136354476007638) (lf 8855301948771138011194) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712130777) (lf 972882534281707562) (lf 16712130777) (lf 16712130777))) (node (node (lf 10182836931262867980292) (lf 810743601377476654) (lf 1044950569250865188) (lf 10182836931262867980292)) (node (lf 8254873643) (lf 7896071240443822080028) (lf 8254873643) (lf 8254873643)) (node (lf 1990851) (lf 1135043453861691464) (lf 1990851) (lf 1990851)) (node (lf 2056383) (lf 1098989367538212938) (lf 2056383) (lf 2056383))) (node (node (lf 270351) (lf 1135014320964337722) (lf 7969876243231931924530) (lf 270351)) (node (lf 98531217821735768159698950) (lf 9298023798844391161900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 1098983321566609416) (lf 16040943787) (lf 16040943787)) (node (lf 3162411) (lf 747672307484622856) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 9002758782482003574796) (lf 1409392645)) (node (lf 102815948431499) (lf 8855139796094808195088) (lf 102815948431499) (lf 102815948431499)) (node (lf 7852499027) (lf 8855301945472603127860) (lf 7852499027) (lf 7852499027)) (node (lf 2007157) (lf 111057050353700) (lf 2007157) (lf 2007157))) (node (node (lf 10537246853) (lf 810737553593761820) (lf 9002920916466635718676) (lf 10537246853)) (node (lf 133603213615283) (lf 9150666003643397701648) (lf 133603213615283) (lf 133603213615283)) (node (lf 1126021967331803290) (lf 9298276008120105762874) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8255332411) (lf 1099000916571226162) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429905047) (lf 1116999921649516590) (lf 8560054953404329705510) (lf 14429905047)) (node (lf 3959857181) (lf 9298086840443081441308) (lf 3959857181) (lf 3959857181)) (node (lf 16443580645) (lf 9150593984532266614870) (lf 16443580645) (lf 16443580645)) (node (lf 8657838145) (lf 122610042765400) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826971) (lf 1080969474624847936) (lf 7969885260326791331908) (lf 1826971)) (node (lf 57729259970569) (lf 8265123224305089069100) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726061) (lf 1004411577950584844) (lf 15906726061) (lf 15906726061)) (node (lf 3506487) (lf 747672311108517896) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 945832893736435724) (lf 4765048839)) (node (lf 7315234853) (lf 7084333429808762830864) (lf 7315234853) (lf 7315234853)) (node (lf 48934106587207) (lf 9150548929844295155764) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982863540) (lf 134153237332004) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 13892706439) (lf 1008913529384468508) (lf 882796790993436708) (lf 13892706439)) (node (lf 7852171285) (lf 6641611578635998052380) (lf 7852171285) (lf 7852171285)) (node (lf 778327) (lf 8855401031261475225664) (lf 778327) (lf 778327)) (node (lf 8658067573) (lf 1044957722250641476) (lf 8658067573) (lf 8658067573))) (node (node (lf 972865490509791368) (lf 1080971125033140276) (lf 7969939287029645459494) (lf 972865490509791368)) (node (lf 11658900736126495326236) (lf 7084333445201925619756) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 16577781959) (lf 1004379691844468744) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 134148203995228) (lf 3285391) (lf 3285391))) (node (node (lf 15100813469) (lf 136350381572168) (lf 1044942872669552708) (lf 15100813469)) (node (lf 1663173) (lf 8855247898978539700270) (lf 1663173) (lf 1663173)) (node (lf 7449960495) (lf 1062926485121916940) (lf 7449960495) (lf 7449960495)) (node (lf 3260741) (lf 9002812823478508863496) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1138699) (lf 136352529055779) (lf 891794094777729044) (lf 1138699)) (node (lf 16040452263) (lf 7084369458605781860368) (lf 16040452263) (lf 16040452263)) (node (lf 9076798001593970114710) (lf 8855301946572114755638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 972868785353195558) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 94568939323436) (lf 1044932977064558628) (lf 1204243)) (node (lf 16577388711) (lf 8855247889082935050268) (lf 16577388711) (lf 16577388711)) (node (lf 876645) (lf 1117005965339246664) (lf 876645) (lf 876645)) (node (lf 1056879) (lf 1062958370959122502) (lf 1056879) (lf 1056879))) (node (node (lf 6241394717) (lf 878307492936286266) (lf 7969876238833885413418) (lf 6241394717)) (node (lf 581699) (lf 8264961094718503436332) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 1004411577682149384) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326229) (lf 7305541231908302716936) (lf 3326229) (lf 3326229))) (node (node (lf 3557072901) (lf 1080981571400237142) (lf 8707908146763358076998) (lf 3557072901)) (node (lf 16040714439) (lf 7896134300734210031662) (lf 16040714439) (lf 16040714439)) (node (lf 1657395039200723052) (lf 891794096455729172) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293515) (lf 8560235080896750436360) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 90117) (lf 3490127) (lf 9002983960264349253640) (lf 90117)) (node (lf 3154436103) (lf 1008926176385433690) (lf 1062960569982353482) (lf 3154436103)) (node (lf 1974479) (lf 8855401021365870575662) (lf 1974479) (lf 1974479)) (node (lf 16175194345) (lf 1004418175557320724) (lf 16175194345) (lf 16175194345))) (node (node (lf 10403029131) (lf 878296495001272336) (lf 1044916484390027284) (lf 10403029131)) (node (lf 11745468561) (lf 8043618164838932889616) (lf 11745468561) (lf 11745468561)) (node (lf 53332287348809) (lf 8043744286519220420662) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445950943320) (lf 1044940128051331110) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10403094675) (lf 963877534184423468) (lf 107758314094628) (lf 10403094675)) (node (lf 1581239) (lf 8264961085922410414108) (lf 1581239) (lf 1581239)) (node (lf 1925349) (lf 1117010363385823304) (lf 1925349) (lf 1925349)) (node (lf 974943) (lf 972888583004946506) (lf 974943) (lf 974943))) (node (node (lf 85837127537679366701088780) (lf 963872585778118714) (lf 8560181056392919564330) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 8264979109117012951084) (lf 1663171) (lf 1663171)) (node (lf 136355549880548) (lf 972882532000006152) (lf 136355549880548) (lf 136355549880548)) (node (lf 3178789) (lf 666607514057605128) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3318163) (lf 76971988254732) (lf 1204363)) (node (lf 162734700544008) (lf 6346382602065745772560) (lf 9003074076237361938520) (lf 162734700544008)) (node (lf 133605092909203) (lf 837768491569725492) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 122606686879780) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887652997285959254020) (lf 981891930814890000) (lf 9002812830075578630164) (lf 9887652997285959254020)) (node (lf 32439284441139) (lf 1134986279256653840) (lf 32439284441139) (lf 32439284441139)) (node (lf 104575551798932480008470554) (lf 1080966172667084858) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712114409) (lf 1098983323848310826) (lf 16712114409) (lf 16712114409))) (node (node (lf 810733704834072708) (lf 878304193596047406) (lf 1098997064119549988) (lf 810733704834072708)) (node (lf 138001260044443) (lf 9298023790048298139676) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315726437) (lf 9298122896727891165262) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 122609640112210) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 188431) (lf 963875879145439267) (lf 9002902918560800620594) (lf 188431)) (node (lf 1035941177349128326) (lf 1080958476085690412) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 105012755988492) (lf 1941613) (lf 1941613)) (node (lf 3359023) (lf 909801896485879816) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 8707628891700623392780) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 6862963493724590800912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6241853509) (lf 981883680853655604) (lf 6241853509) (lf 6241853509)) (node (lf 8121131061) (lf 118753631862820) (lf 8121131061) (lf 8121131061))) (node (node (lf 1140973579) (lf 878304192388087836) (lf 972858889547218964) (lf 1140973579)) (node (lf 8929061900174174208146) (lf 6715389547731715719196) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8389369947) (lf 1080969471201968192) (lf 8389369947) (lf 8389369947)) (node (lf 16980599019) (lf 945863686705791044) (lf 16980599019) (lf 16980599019))) (node (node (lf 14563860617) (lf 837768497676632116) (lf 801731999311478822) (lf 14563860617)) (node (lf 4362510381) (lf 8855419025868775440412) (lf 4362510381) (lf 4362510381)) (node (lf 1099008067021611204) (lf 9298167939321234718810) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17249018097) (lf 1062968266563772504) (lf 17249018097) (lf 17249018097))) (node (node (lf 8191210140627507527822) (lf 1135012667535654947) (lf 7969903274725300846660) (lf 8191210140627507527822)) (node (lf 1663051) (lf 9150593961442522431532) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 1004418175020449804) (lf 16175177901) (lf 16175177901)) (node (lf 3326269) (lf 7231889363602151653384) (lf 3326269) (lf 3326269)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 9002983962463372509196) (lf 11208351879)) (node (lf 130303739125901) (lf 6715425569931664982032) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215052822) (lf 8855446060660679245876) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147495) (lf 1004400584578973734) (lf 8121147495) (lf 8121147495))) (node (node (lf 10035172900632860393480) (lf 1134996726765027356) (lf 1098969576328445988) (lf 10035172900632860393480)) (node (lf 16443154581) (lf 8264925057125391384604) (lf 16443154581) (lf 16443154581)) (node (lf 1827023) (lf 9150566950839874437184) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419804) (lf 1099000917779185732) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361555) (lf 864791194952532022) (lf 8560262118987189125158) (lf 10537361555)) (node (lf 516143) (lf 810742495758942252) (lf 516143) (lf 516143)) (node (lf 66528037642343) (lf 74773166325768) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260685) (lf 1099005860212703295) (lf 3260685) (lf 3260685))) (node (node (lf 15101075617) (lf 981897981551394894) (lf 9003074065242245660740) (lf 15101075617)) (node (lf 15906463885) (lf 9297996778346138517550) (lf 15906463885) (lf 15906463885)) (node (lf 16175194319) (lf 122605478903828) (lf 16175194319) (lf 16175194319)) (node (lf 3227975) (lf 8560172030501967134728) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155655) (lf 3408215) (lf 9003056017858387312648) (lf 155655)) (node (lf 100617059360903) (lf 1135026965952036954) (lf 8560262143176444936274) (lf 100617059360903)) (node (lf 1974497) (lf 9150593962542034059310) (lf 1974497) (lf 1974497)) (node (lf 16175177961) (lf 81370236551188) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624270987) (lf 878301992559493136) (lf 7231871355800711905300) (lf 13624270987)) (node (lf 16174669969) (lf 864770298124697616) (lf 16174669969) (lf 16174669969)) (node (lf 8120967257) (lf 8855446061760190873654) (lf 8120967257) (lf 8120967257)) (node (lf 13872528070710259417176) (lf 1099000915765919782) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 14161207443) (lf 1008913530458210348) (lf 972886377069330468) (lf 14161207443)) (node (lf 16711688373) (lf 7600896313666168111132) (lf 16711688373) (lf 16711688373)) (node (lf 1925351) (lf 1117012562409111624) (lf 1925351) (lf 1925351)) (node (lf 2105591) (lf 122609103241290) (lf 2105591) (lf 2105591))) (node (node (lf 720662262378037388) (lf 1008908582051905594) (lf 8560262121186212380714) (lf 720662262378037388)) (node (lf 125357547602052) (lf 864785691287486508) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742763) (lf 122604674056200) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 7305577260705321746440) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3473761) (lf 6272640659568023879692) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 6862891436130552741904) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1089990970752647314) (lf 9150422829054728552500) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 107764957872164) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246859) (lf 1116999919636250640) (lf 882786896999645204) (lf 10537246859)) (node (lf 63225878437907) (lf 8855401004873196158992) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003407855819) (lf 9298086856935755857978) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018073) (lf 1004411580500721714) (lf 17249018073) (lf 17249018073))) (node (node (lf 5838921751) (lf 927848737299611694) (lf 1062977062656868388) (lf 5838921751)) (node (lf 1126004372998013082) (lf 1008892084880998428) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852630117) (lf 9298167932724164952142) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 1062964973599031378) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 981890282822516800) (lf 8560262125584258891826) (lf 1319063)) (node (lf 57729259987013) (lf 8265069181109560524844) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429734148749317144620) (lf 1004393985764278284) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3522863) (lf 1062924286098178056) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 7748515293456293724172) (lf 10000375941)) (node (lf 3020251173) (lf 7895981161854204739600) (lf 3020251173) (lf 3020251173)) (node (lf 5973254165) (lf 1135006070465953844) (lf 5973254165) (lf 5973254165)) (node (lf 139104664576181) (lf 14966030372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5301985295) (lf 107212853280796) (lf 1062930883168403476) (lf 5301985295)) (node (lf 3557187605) (lf 7600833263271384809500) (lf 3557187605) (lf 3557187605)) (node (lf 6510321693) (lf 8043708263219759530048) (lf 6510321693) (lf 6510321693)) (node (lf 16846315707) (lf 972885278027612228) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220745) (lf 107214463893556) (lf 7748515307749944885286) (lf 1220745)) (node (lf 8389140525) (lf 9298167905236374257692) (lf 8389140525) (lf 8389140525)) (node (lf 6912794663) (lf 9150666047623862812768) (lf 6912794663) (lf 6912794663)) (node (lf 17248821441) (lf 1099000919121363032) (lf 17248821441) (lf 17248821441))) (node (node (lf 6509830173) (lf 113260637044808) (lf 8560235113882099269700) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 9298276000423524368428) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484269) (lf 105012756447244) (lf 16980484269) (lf 16980484269)) (node (lf 3473729) (lf 8560054936911655288840) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 8707908114877520871436) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 7600869285471334072336) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804250415303) (lf 9298239976024551850036) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130803) (lf 891817740720455718) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971768328) (lf 878300894926897196) (lf 93464662720548) (lf 1224996691971768328)) (node (lf 11437512784544503578662) (lf 6715425576528734748700) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 106390194929471084095537184) (lf 9298167925027583557696) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153060609606975724) (lf 972886377539240006) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627475) (lf 981884785264377910) (lf 8707908129171172032550) (lf 12550627475)) (node (lf 1564847) (lf 8264952087519248678956) (lf 1564847) (lf 1564847)) (node (lf 66528037642313) (lf 860280996443275272) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440913) (lf 1099008064269221996) (lf 3440913) (lf 3440913))) (node (node (lf 417827) (lf 1080977173353726030) (lf 9002956972751445442630) (lf 417827)) (node (lf 15906414733) (lf 8265006131814288850990) (lf 15906414733) (lf 15906414733)) (node (lf 16040911055) (lf 860280997248581652) (lf 16040911055) (lf 16040911055)) (node (lf 3424585) (lf 7969885227341442498568) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 8559955859918876213260) (lf 1138821)) (node (lf 1035923583015338118) (lf 1117015865977405536) (lf 1098993765584699474) (lf 1035923583015338118)) (node (lf 131956429406352) (lf 7084369478396991160372) (lf 131956429406352) (lf 131956429406352)) (node (lf 17248952553) (lf 1044957719029415956) (lf 17248952553) (lf 17248952553))) (node (node (lf 7453250302387237781643) (lf 864770297789153296) (lf 8560036929110215540756) (lf 7453250302387237781643)) (node (lf 16174817425) (lf 8265006115321614434320) (lf 16174817425) (lf 16174817425)) (node (lf 15101272279) (lf 7896071256936496496698) (lf 15101272279) (lf 15101272279)) (node (lf 16712130805) (lf 1004411579963850794) (lf 16712130805) (lf 16712130805))) (node (node (lf 7748434236364146507923) (lf 1116999921515298860) (lf 1044946171204288548) (lf 7748434236364146507923)) (node (lf 1531963) (lf 9297996768450533867548) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 1135030259721961544) (lf 1990891) (lf 1990891)) (node (lf 2056439) (lf 1062960569982378058) (lf 2056439) (lf 2056439))) (node (node (lf 87971467526284) (lf 1116994973108994106) (lf 8707908131370195288106) (lf 87971467526284)) (node (lf 98530627489893313900199942) (lf 8265006130714777223212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960235) (lf 1062954524547579912) (lf 16040960235) (lf 16040960235)) (node (lf 3457321) (lf 666607517815701512) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 747674510131773452) (lf 1409359877)) (node (lf 102816082665643) (lf 7895909104260166680592) (lf 102816082665643) (lf 102816082665643)) (node (lf 7852466259) (lf 7896071253637961613364) (lf 7852466259) (lf 7852466259)) (node (lf 16846315699) (lf 108858027065380) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537279629) (lf 878296495806578716) (lf 891794096254402580) (lf 10537279629)) (node (lf 92487031319405306755432466) (lf 8855446040869469945872) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1126021967331868874) (lf 9150593969139103825978) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8389615707) (lf 105015306584114) (lf 8389615707) (lf 8389615707))) (node (node (lf 1761431) (lf 1080959579020197934) (lf 7231889380094826070054) (lf 1761431)) (node (lf 4362559517) (lf 7896134290838605381660) (lf 4362559517) (lf 4362559517)) (node (lf 7852564517) (lf 9150566962934502342742) (lf 7852564517) (lf 7852564517)) (node (lf 8658034753) (lf 1099000918718709842) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 1008911880586788928) (lf 8707908135768241799218) (lf 1269911)) (node (lf 57729259986953) (lf 8265105209906579554348) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091627) (lf 882782499154460684) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309875) (lf 7231871349203642138632) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1105927) (lf 3539313) (lf 7969885229540465754124) (lf 1105927)) (node (lf 7315234859) (lf 9150359758868735950864) (lf 7315234859) (lf 7315234859)) (node (lf 7852498965) (lf 9298086853637220974644) (lf 7852498965) (lf 7852498965)) (node (lf 139104664461493) (lf 129755190755364) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222795) (lf 981874339434151964) (lf 9003074038853966594068) (lf 11745222795)) (node (lf 64324987412501) (lf 8855211860285916020764) (lf 64324987412501) (lf 64324987412501)) (node (lf 1826911) (lf 9298086860234290741312) (lf 1826911) (lf 1826911)) (node (lf 9298289549712696230074) (lf 122608700588100) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14563942537) (lf 1008905283517022260) (lf 9002893904764476096550) (lf 14563942537)) (node (lf 8389042205) (lf 6641611587432091074604) (lf 8389042205) (lf 8389042205)) (node (lf 15638257831) (lf 127558314950719) (lf 15638257831) (lf 15638257831)) (node (lf 3195139) (lf 129749620613212) (lf 3195139) (lf 3195139))) (node (node (lf 1319069) (lf 123158389325896) (lf 8560262135479863541828) (lf 1319069)) (node (lf 15772377291) (lf 810743595270570030) (lf 15772377291) (lf 15772377291)) (node (lf 7584211047) (lf 1044912086343999500) (lf 7584211047) (lf 7584211047)) (node (lf 3178821) (lf 7969795155348894924808) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1140924421) (lf 3539327) (lf 765693303332306964) (lf 1140924421)) (node (lf 11745452175) (lf 8855247882485865283600) (lf 11745452175) (lf 11745452175)) (node (lf 8191327264458147414166) (lf 864791188845625398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 945860936248999974) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187981) (lf 878304193461829676) (lf 891810587452260388) (lf 1187981)) (node (lf 12282388631) (lf 7600869292068403839004) (lf 12282388631) (lf 12282388631)) (node (lf 15101272225) (lf 963883575726948424) (lf 15101272225) (lf 15101272225)) (node (lf 140754468897004) (lf 1044943978019749958) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 14698373275) (lf 1135007172595253302) (lf 8560090984400371990570) (lf 14698373275)) (node (lf 2105537) (lf 6863008545114027376684) (lf 2105537) (lf 2105537)) (node (lf 108807751488355205487820872) (lf 882780300131205128) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178773) (lf 6124949611188743929864) (lf 3178773) (lf 3178773))) (node (node (lf 3557138469) (lf 1135020368882270286) (lf 9002983994349209714758) (lf 3557138469)) (node (lf 12322920488879339945998) (lf 1008901980485648430) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 882810540257738772) (lf 1974385) (lf 1974385)) (node (lf 3195211) (lf 9002902895471056437256) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 765688905285795852) (lf 1138823)) (node (lf 7046750245) (lf 1117024662070427760) (lf 1062968266563747928) (lf 7046750245)) (node (lf 7718264915) (lf 8855256909476329340980) (lf 7718264915) (lf 7718264915)) (node (lf 7852679251) (lf 1098983322371915796) (lf 7852679251) (lf 7852679251))) (node (node (lf 24740957921293) (lf 927831143100301328) (lf 7231925398996240449556) (lf 24740957921293)) (node (lf 1080969475363537040) (lf 963849490866438160) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 1794139) (lf 9150449853951027707962) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 105014769713194) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537312403) (lf 878300895061114926) (lf 1098993765584617508) (lf 10537312403)) (node (lf 94905178124557991190806554) (lf 8043645193033766928412) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990819) (lf 8043744299713359953998) (lf 1990819) (lf 1990819)) (node (lf 2023663) (lf 972892981051457618) (lf 2023663) (lf 2023663))) (node (node (lf 516129) (lf 105564055601216) (lf 8560172053591711318066) (lf 516129)) (node (lf 127008023109831) (lf 927836086473392172) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 1098953083654496264) (lf 16846250187) (lf 16846250187)) (node (lf 3244331) (lf 765686706262540296) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 7231889365801174908940) (lf 2483134469)) (node (lf 129205167038635) (lf 9150287701274697891856) (lf 129205167038635) (lf 129205167038635)) (node (lf 6241804309) (lf 9150449850652492824628) (lf 6241804309) (lf 6241804309)) (node (lf 66528306159669) (lf 115461539381284) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11610988677) (lf 878300893853155356) (lf 7969939277134040809492) (lf 11610988677)) (node (lf 102816619585683) (lf 9298239956233342550032) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956382669815962) (lf 927847081589669952) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255266907) (lf 891820484734795844) (lf 8255266907) (lf 8255266907))) (node (node (lf 10134659209) (lf 1135002774548742190) (lf 8707628905994274553894) (lf 10134659209)) (node (lf 8389091381) (lf 8265105201110486532124) (lf 8389091381) (lf 8389091381)) (node (lf 15638241477) (lf 9298167937122211463254) (lf 15638241477) (lf 15638241477)) (node (lf 17249050873) (lf 1044953873624399960) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237135) (lf 1080971125838446656) (lf 891820484533469252) (lf 1237135)) (node (lf 57730333745161) (lf 8855419034664868462636) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091621) (lf 909832137485139980) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522871) (lf 8560036922513145774088) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9002956940865608237068) (lf 9597689991)) (node (lf 59926403915789) (lf 7895990169053459496976) (lf 59926403915789) (lf 59926403915789)) (node (lf 65426780905495) (lf 9298122882434240004148) (lf 65426780905495) (lf 65426780905495)) (node (lf 1117027414004498612) (lf 134148203995172) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 13892968591) (lf 1080953531236483100) (lf 909818389160312868) (lf 13892968591)) (node (lf 64324987297813) (lf 6862972507520915324956) (lf 64324987297813) (lf 64324987297813)) (node (lf 778319) (lf 9150548936441364922432) (lf 778319) (lf 778319)) (node (lf 68727329366109) (lf 1062957277017636932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 1135006073083625524) (lf 945847187387596838) (lf 1269787)) (node (lf 11658900732827557789724) (lf 7895990184446622285868) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 16577781927) (lf 860268901815189512) (lf 16577781927) (lf 16577781927)) (node (lf 3293443) (lf 134155384815708) (lf 3293443) (lf 3293443))) (node (node (lf 1319057) (lf 136352529055816) (lf 1062957271447470148) (lf 1319057)) (node (lf 1941707) (lf 9150395804158429397038) (lf 1941707) (lf 1941707)) (node (lf 7449927759) (lf 1098983321835044876) (lf 7449927759) (lf 7449927759)) (node (lf 3293509) (lf 7305793433487435923464) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2885787659) (lf 138551552344099) (lf 909808493555646484) (lf 2885787659)) (node (lf 96218744414351) (lf 8264961079325340647440) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777753) (lf 1008906378532159542) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 1004421475300212774) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 107213927022636) (lf 1098976173398310948) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 9150395794262824747036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 1135020364117164104) (lf 942181) (lf 942181)) (node (lf 1056863) (lf 1098987168514957382) (lf 1056863) (lf 1056863))) (node (node (lf 1946329101) (lf 102265520717882) (lf 882798991627550762) (lf 1946329101)) (node (lf 614467) (lf 8855256905078282829868) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 909832137216704520) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522845) (lf 7969624018563054534664) (lf 3522845) (lf 3522845))) (node (node (lf 6778429477) (lf 1117010366271782998) (lf 9003056051943247773766) (lf 6778429477)) (node (lf 13893165199) (lf 8265069182209072152622) (lf 13893165199) (lf 13893165199)) (node (lf 1657395039200723048) (lf 1004411578487455764) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342667) (lf 9002956938666584981512) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155653) (lf 3539279) (lf 1044909887320719368) (lf 155653)) (node (lf 6912663591) (lf 1080983770423492698) (lf 1098989367538188362) (lf 6912663591)) (node (lf 1695889) (lf 9298122879135705120814) (lf 1695889) (lf 1695889)) (node (lf 16175194345) (lf 972882532805312532) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476770955) (lf 878297594512916496) (lf 1062930883167944724) (lf 11476770955)) (node (lf 16174669997) (lf 8264979093723850162192) (lf 16174669997) (lf 16174669997)) (node (lf 66526963769431) (lf 8265105215404137693238) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872528070710259515496) (lf 1062954526560845862) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013707411) (lf 981879287706239020) (lf 1044942872669356068) (lf 12013707411)) (node (lf 16711688375) (lf 9297978754052024352796) (lf 16711688375) (lf 16711688375)) (node (lf 1990885) (lf 1135024762163740744) (lf 1990885) (lf 1990885)) (node (lf 909407) (lf 972888576562495562) (lf 909407) (lf 909407))) (node (node (lf 86322065875085) (lf 963877535123947578) (lf 8707755008982864412714) (lf 86322065875085)) (node (lf 1728707) (lf 8855274919476792344620) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 972852292678778888) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 6124985639985762959368) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3375457) (lf 1044912086343516172) (lf 1335435)) (node (lf 162734700527624) (lf 6420169578360718196752) (lf 1062977062656868444) (lf 162734700527624)) (node (lf 1089990970954113218) (lf 8043618184630142189620) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 105014769303588) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887652997286160605188) (lf 1080953530431176720) (lf 7305793440084505690132) (lf 9887652997286160605188)) (node (lf 63225878454323) (lf 7896134284241535614992) (lf 63225878454323) (lf 63225878454323)) (node (lf 104576584825608357357961242) (lf 1116994970222919738) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114393) (lf 1098971775352168490) (lf 16712114393) (lf 16712114393))) (node (node (lf 1237015) (lf 864786796906020910) (lf 127550328897572) (lf 1237015)) (node (lf 855786745484361882) (lf 927827290380369948) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852597349) (lf 8265123242996786741326) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 1044950575089516626) (lf 2105473) (lf 2105473))) (node (node (lf 778255) (lf 963875884313002048) (lf 9002920932959310135346) (lf 778255)) (node (lf 1035945575395639430) (lf 1116987273641525292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930605) (lf 76972189581324) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440943) (lf 972852292208590856) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9463472261) (lf 3342701) (lf 8560090967907697573900) (lf 9463472261)) (node (lf 8633913990596238000266) (lf 7084324422609508073488) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7852499033) (lf 1008905279020531764) (lf 7852499033) (lf 7852499033)) (node (lf 8389566517) (lf 122610042732580) (lf 8389566517) (lf 8389566517))) (node (node (lf 1140973575) (lf 864780749122306076) (lf 8560262109091584475156) (lf 1140973575)) (node (lf 8929061901273685835922) (lf 6862963500321660567580) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241869853) (lf 1116998268757803072) (lf 6241869853) (lf 6241869853)) (node (lf 16980599003) (lf 945863680263340100) (lf 16980599003) (lf 16980599003))) (node (node (lf 1777815) (lf 864790095440904244) (lf 8560090982201348735014) (lf 1777815)) (node (lf 4362510365) (lf 9298140883638609985564) (lf 4362510365) (lf 4362510365)) (node (lf 1892455) (lf 9150666044325327929434) (lf 1892455) (lf 1892455)) (node (lf 17249018081) (lf 1062972122102333528) (lf 17249018081) (lf 17249018081))) (node (node (lf 1318945) (lf 1135012670153392192) (lf 909834883042984004) (lf 1318945)) (node (lf 50033081278475) (lf 9298167914032467279916) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484325) (lf 972882532268441612) (lf 16980484325) (lf 16980484325)) (node (lf 3350935) (lf 7305676339897124077576) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 1044912086343974924) (lf 13355835527)) (node (lf 15906218125) (lf 6862999522521609830416) (lf 15906218125) (lf 15906218125)) (node (lf 119311441748167) (lf 9150593965840568942644) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 882810541465698342) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224988445433233416) (lf 1135014318951071772) (lf 882798990016725028) (lf 1224988445433233416)) (node (lf 134152566751380) (lf 8855220867485170778140) (lf 134152566751380) (lf 134152566751380)) (node (lf 1843297) (lf 9298140903429819285568) (lf 1843297) (lf 1843297)) (node (lf 139105067245805) (lf 909835982755938374) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361547) (lf 878307492667850806) (lf 1044926379995136038) (lf 10537361547)) (node (lf 1581247) (lf 7600869300864496861228) (lf 1581247) (lf 1581247)) (node (lf 7584161895) (lf 860278797419986952) (lf 7584161895) (lf 7584161895)) (node (lf 3293453) (lf 1099005865245966440) (lf 3293453) (lf 3293453))) (node (node (lf 303139) (lf 1008919577168183374) (lf 7748542346939895201862) (lf 303139)) (node (lf 1941701) (lf 864786790799114286) (lf 1941701) (lf 1941701)) (node (lf 16175194287) (lf 860278798225293332) (lf 16175194287) (lf 16175194287)) (node (lf 3293511) (lf 8707745983091911983112) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 666609713080860684) (lf 155659)) (node (lf 127005338427527) (lf 1080987068958376032) (lf 8707836095766389784658) (lf 127005338427527)) (node (lf 1843345) (lf 9298167915131978907694) (lf 1843345) (lf 1843345)) (node (lf 17248952557) (lf 122605479362580) (lf 17248952557) (lf 17248952557))) (node (node (lf 11476885643) (lf 837759150552727568) (lf 7453232284685629177876) (lf 11476885643)) (node (lf 12953428113) (lf 7600923328666862616592) (lf 12953428113) (lf 12953428113)) (node (lf 8120901705) (lf 9150593966940080570422) (lf 8120901705) (lf 8120901705)) (node (lf 13872528070710125199448) (lf 882810541734133802) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 12013756563) (lf 1080958479508570156) (lf 1044943972181000228) (lf 12013756563)) (node (lf 2039989) (lf 8264979100320919928860) (lf 2039989) (lf 2039989)) (node (lf 1990887) (lf 1135026961187029064) (lf 1990887) (lf 1990887)) (node (lf 2105583) (lf 1044946177043005514) (lf 2105583) (lf 2105583))) (node (node (lf 87971467575444) (lf 1008913531397734458) (lf 8707836073776157229098) (lf 87971467575444)) (node (lf 1630279) (lf 7600923344060025405484) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 1044940126038065160) (lf 7449960523) (lf 7449960523)) (node (lf 3326245) (lf 7453151213295266594824) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 6567788564747913576460) (lf 7158066364012550996100)) (node (lf 90068884532267570048622626) (lf 7084252365015470014480) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8929206034056095482002) (lf 9297996781644673400884) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 107758515421220) (lf 16577880275) (lf 16577880275))) (node (node (lf 11610988683) (lf 1134996725959720976) (lf 8560172037099036901396) (lf 11610988683)) (node (lf 92484965266054652776169490) (lf 9298122862643030704144) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 120410684874907) (lf 8265105217603160948794) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712016089) (lf 972882534818578482) (lf 16712016089) (lf 16712016089))) (node (node (lf 1237139) (lf 963877534318641198) (lf 1099005860212703268) (lf 1237139)) (node (lf 9224227823600260169882) (lf 1080949679992668188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 9298239990318203011150) (lf 7315693637) (lf 7315693637)) (node (lf 8658067521) (lf 1062964968028889170) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 981890277923381312) (lf 9002983983354093436978) (lf 1319055)) (node (lf 40136939708425) (lf 9150512896649229615148) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594314407980) (lf 860280996711710732) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162419) (lf 1098953083654012936) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221601413) (lf 3457393) (lf 7969876222341210996748) (lf 13221601413)) (node (lf 24741897609229) (lf 8043555114444149587984) (lf 24741897609229) (lf 24741897609229)) (node (lf 7852466197) (lf 8265069185507607035956) (lf 7852466197) (lf 7852466197)) (node (lf 139104933028069) (lf 127556167467044) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956875) (lf 927831143905607708) (lf 1098959680724238356) (lf 9731956875)) (node (lf 7852171315) (lf 7895981168451274506268) (lf 7852171315) (lf 7852171315)) (node (lf 68725987057693) (lf 8265069192104676802624) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 1004421477313478724) (lf 16846250203) (lf 16846250203))) (node (node (lf 14563844233) (lf 927848737702264884) (lf 7969876236634862157862) (lf 14563844233)) (node (lf 8389140509) (lf 9150666010240467468316) (lf 8389140509) (lf 8389140509)) (node (lf 16040927463) (lf 9298240000213807661152) (lf 16040927463) (lf 16040927463)) (node (lf 9482761497348356702400) (lf 127556167467100) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 4362346513) (lf 113262784528456) (lf 8707809066472044118084) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 6715425586424339398702) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9298240007368016167084) (lf 76972190040076) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3506497) (lf 8707628889501600137224) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 9003056020057410568204) (lf 7305658333200028598407)) (node (lf 11142328850567594852366) (lf 7896017190651223769104) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441649815) (lf 9298276004821570879540) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 1004411579695415334) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187983) (lf 819749701120606252) (lf 1044928579017981988) (lf 1187983)) (node (lf 11437512784544503578646) (lf 6862999529118679597084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12987084341976450695200) (lf 9150666030031676768320) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 140754468946164) (lf 1004421477447696454) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14698111123) (lf 981891933365026870) (lf 9003056034351061729318) (lf 14698111123)) (node (lf 1581121) (lf 8855247897879028072492) (lf 1581121) (lf 1581121)) (node (lf 8121098345) (lf 1004396184519131144) (lf 8121098345) (lf 8121098345)) (node (lf 3457297) (lf 1099008059235991647) (lf 3457297) (lf 3457297))) (node (node (lf 1368227) (lf 1117005968225271886) (lf 972886377337913414) (lf 1368227)) (node (lf 129755929673868) (lf 8855301942174068244526) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040911023) (lf 1004396185324437524) (lf 16040911023) (lf 16040911023)) (node (lf 3457353) (lf 891787499184635912) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 8707529812508821061644) (lf 1204357)) (node (lf 1035927981061849222) (lf 1135030262339436640) (lf 9003056058540317540434) (lf 1035927981061849222)) (node (lf 1728595) (lf 819754093060210740) (lf 1728595) (lf 1728595)) (node (lf 1974505) (lf 1062954525352886292) (lf 1974505) (lf 1974505))) (node (node (lf 1155085) (lf 878307490117713936) (lf 9002758786880050085908) (lf 1155085)) (node (lf 105564794618000) (lf 8855301925681393827856) (lf 105564794618000) (lf 105564794618000)) (node (lf 16711885015) (lf 8043645209526441345082) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456473) (lf 909832139498405930) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1220629) (lf 1135001675037114412) (lf 972892974139195428) (lf 1220629)) (node (lf 3959840811) (lf 864776895194464284) (lf 3959840811) (lf 3959840811)) (node (lf 1925315) (lf 1117024657037197384) (lf 1925315) (lf 1925315)) (node (lf 2056431) (lf 1062972121162809418) (lf 2056431) (lf 2056431))) (node (node (lf 270363) (lf 1116999922454822970) (lf 9003056036550084984874) (lf 270363)) (node (lf 98531217785703672605851654) (lf 8855301941074556616748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 1062924286098661384) (lf 16846266603) (lf 16846266603)) (node (lf 3506473) (lf 8559955857719852957704) (lf 3506473) (lf 3506473)))) (node (node (node (lf 2483101701) (lf 3260771) (lf 8560036924712169029644) (lf 2483101701)) (node (lf 96218878664843) (lf 8043483056850111528976) (lf 96218878664843) (lf 96218878664843)) (node (lf 5973368853) (lf 8043645206227906461748) (lf 5973368853) (lf 5973368853)) (node (lf 16309182643) (lf 122608834625572) (lf 16309182643) (lf 16309182643))) (node (node (lf 11611021453) (lf 783715955829489692) (lf 8560181044298291658772) (lf 11611021453)) (node (lf 102816619602099) (lf 9150593946049359642640) (lf 102816619602099) (lf 102816619602099)) (node (lf 999919527894007962) (lf 9298167921729048674362) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8389615675) (lf 1044940128856637490) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 1080971124630487086) (lf 7453250308979743342630) (lf 14429642899)) (node (lf 8389140539) (lf 8265069172313467502620) (lf 8389140539) (lf 8389140539)) (node (lf 6778560549) (lf 9298140915524447191126) (lf 6778560549) (lf 6778560549)) (node (lf 8657969249) (lf 118760074346584) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269903) (lf 1008911876090257472) (lf 9003056040948131495986) (lf 1269903)) (node (lf 57730333745221) (lf 8855401020266358947884) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177963) (lf 1004410478438940684) (lf 16175177963) (lf 16175177963)) (node (lf 3359031) (lf 7305658325498614562824) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 8560181039900245147660) (lf 2617319431)) (node (lf 59926403964941) (lf 9297933711458680799248) (lf 59926403964941) (lf 59926403964941)) (node (lf 7852302357) (lf 8265105214304626065460) (lf 7852302357) (lf 7852302357)) (node (lf 1135043461982863588) (lf 129749620613156) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706443) (lf 981891931620196380) (lf 765703198936973348) (lf 13892706443)) (node (lf 3557072917) (lf 9150359765465805717532) (lf 3557072917) (lf 3557072917)) (node (lf 794719) (lf 8043744292016778559552) (lf 794719) (lf 794719)) (node (lf 2072701) (lf 1044942878508122180) (lf 2072701) (lf 2072701))) (node (node (lf 1777825) (lf 1008913530995081268) (lf 7748542329347709157414) (lf 1777825)) (node (lf 8388976669) (lf 6715398563727063498796) (lf 8388976669) (lf 8388976669)) (node (lf 16040911047) (lf 860264503768612872) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 129757338239068) (lf 3219847) (lf 3219847))) (node (node (lf 10805813393) (lf 131952334995528) (lf 8707836088069808390212) (lf 10805813393)) (node (lf 14698504331) (lf 7896017207143898185774) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 1044957718492545036) (lf 7584211023) (lf 7584211023)) (node (lf 3195205) (lf 801715506637062152) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4899086345) (lf 117660831105059) (lf 801722100888141844) (lf 4899086345)) (node (lf 16040452267) (lf 9150395787665754980368) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571222) (lf 7600923349557583544374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 1004418176765280294) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187977) (lf 864785697394393132) (lf 972875381952888868) (lf 1187977)) (node (lf 16577388723) (lf 8043591149838238384156) (lf 16577388723) (lf 16577388723)) (node (lf 1153045214564909216) (lf 981897974504865864) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1056891) (lf 1044943972181205062) (lf 1056891) (lf 1056891))) (node (node (lf 8043618171440365453450) (lf 1135014320695902262) (lf 9002812842170206535722) (lf 8043618171440365453450)) (node (lf 1597507) (lf 7084369473998944649260) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 1004410478170505224) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277077) (lf 6272523563778688778248) (lf 3277077) (lf 3277077))) (node (node (lf 3020201989) (lf 981902379597906006) (lf 1044943972181180486) (lf 3020201989)) (node (lf 12322920488879339913230) (lf 1116988373153153070) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323242088) (lf 882786897200971796) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3244363) (lf 7969939270536971042824) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 801717702841630732) (lf 1204359)) (node (lf 7046750217) (lf 1135039058432458864) (lf 1098997064119582808) (lf 7046750217)) (node (lf 6107586579) (lf 9150404814656219037748) (lf 6107586579) (lf 6107586579)) (node (lf 7852679219) (lf 1099000914557960212) (lf 7852679219) (lf 7852679219))) (node (node (lf 80999653353768227677749252) (lf 927848735286345744) (lf 7305712375291212873748) (lf 80999653353768227677749252)) (node (lf 131954281660560) (lf 1008885487811231760) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133398278219) (lf 9298023806540972556346) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283609) (lf 1044940128319766570) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 99516339626131) (lf 819750800632234030) (lf 118753430536228) (lf 99516339626131)) (node (lf 102816351084699) (lf 8265006121918684200988) (lf 102816351084699) (lf 102816351084699)) (node (lf 1597603) (lf 8265105228598277226574) (lf 1597603) (lf 1597603)) (node (lf 2023615) (lf 972892974609006674) (lf 2023615) (lf 2023615))) (node (node (lf 778273) (lf 107215269199936) (lf 9002893911361545863218) (lf 778273)) (node (lf 118211393151111) (lf 963864884029227052) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 860268902083624972) (lf 16846250155) (lf 16846250155)) (node (lf 3260715) (lf 801715503818375176) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630618117) (lf 3178861) (lf 7969759128750899150860) (lf 4630618117)) (node (lf 129205167055019) (lf 9297861653864642740240) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852417093) (lf 9298023803242437673012) (lf 7852417093) (lf 7852417093)) (node (lf 8389599349) (lf 115455096930340) (lf 8389599349) (lf 8389599349))) (node (node (lf 11611119757) (lf 819744752848519196) (lf 945837291782946836) (lf 11611119757)) (node (lf 6863008549520194945170) (lf 9298275985030361579536) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510321755) (lf 963875879145504832) (lf 6510321755) (lf 6510321755)) (node (lf 8255266875) (lf 909834889686761540) (lf 8255266875) (lf 8255266875))) (node (node (lf 1237141) (lf 1135014320159031342) (lf 7231925408891845099558) (lf 1237141)) (node (lf 3959791645) (lf 9150548916650155622428) (lf 3959791645) (lf 3959791645)) (node (lf 16443613413) (lf 9150666042126304673878) (lf 16443613413) (lf 16443613413)) (node (lf 17249050865) (lf 1044953867785855064) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564823) (lf 1116998268757737507) (lf 8560181070686570725444) (lf 1564823)) (node (lf 12101532535098123534404) (lf 9150566939844758159404) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16175177957) (lf 909804096918732812) (lf 16175177957) (lf 16175177957)) (node (lf 3359035) (lf 8707610875103090622472) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3473785) (lf 972854491500707852) (lf 10134560903)) (node (lf 7315234829) (lf 8264925050528321617936) (lf 7315234829) (lf 7315234829)) (node (lf 103367511432038939215151174) (lf 8265123228703135580212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980596) (lf 134155384815652) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7600842263877932630150) (lf 1080971123422527516) (lf 972868784883023908) (lf 7600842263877932630150)) (node (lf 12148170901) (lf 783712101901647900) (lf 12148170901) (lf 12148170901)) (node (lf 1843423) (lf 9298122889031309770816) (lf 1843423) (lf 1843423)) (node (lf 8389566573) (lf 1062957271447494724) (lf 8389566573) (lf 8389566573))) (node (node (lf 6107144219) (lf 1135014320561684532) (lf 8560235097389424853030) (lf 6107144219)) (node (lf 532543) (lf 6715425585324827770924) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 666607518017028104) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 1062977068226936936) (lf 3318163) (lf 3318163))) (node (node (lf 1581217) (lf 138549404860488) (lf 1098986069003305028) (lf 1581217)) (node (lf 1663117) (lf 9297969756748374245422) (lf 1663117) (lf 1663117)) (node (lf 7449731119) (lf 1098955282677751820) (lf 7449731119) (lf 7449731119)) (node (lf 3342661) (lf 7748515291257270468616) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033271307) (lf 734172510832263184) (lf 945837291111481364) (lf 5033271307)) (node (lf 131403384971407) (lf 9297978747454954586128) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510288983) (lf 1080963973643829302) (lf 6510288983) (lf 6510288983)) (node (lf 9150697582724241866934) (lf 105014501277734) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570207763) (lf 927836092177694764) (lf 891820483057057828) (lf 5570207763)) (node (lf 12953510069) (lf 9297969746852769595420) (lf 12953510069) (lf 12953510069)) (node (lf 942187) (lf 981902372551442504) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 1099000917913403462) (lf 1007735) (lf 1007735))) (node (node (lf 51129237020685) (lf 107214866546746) (lf 8560172049193664806954) (lf 51129237020685)) (node (lf 680003) (lf 7084387488397454164012) (lf 680003) (lf 680003)) (node (lf 131957033582820) (lf 909801897895477256) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359007) (lf 630578720796672008) (lf 3359007) (lf 3359007))) (node (node (lf 88255274414894044026257412) (lf 1117010368419266646) (lf 9002956974950468698186) (lf 88255274414894044026257412)) (node (lf 16040714383) (lf 9150512897748741242926) (lf 16040714383) (lf 16040714383)) (node (lf 1657395039200706664) (lf 909808494965243924) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3359055) (lf 972852292477452296) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 286725) (lf 3227987) (lf 1098953083654471688) (lf 286725)) (node (lf 30239724199943) (lf 1117012567442522202) (lf 9003056054142271029322) (lf 30239724199943)) (node (lf 16175079631) (lf 9150566940944269787182) (lf 16175079631) (lf 16175079631)) (node (lf 1974511) (lf 972858889748545556) (lf 1974511) (lf 1974511))) (node (node (lf 13624254603) (lf 810737552788455440) (lf 1098959680723779604) (lf 13624254603)) (node (lf 12953444497) (lf 9150422809263519252496) (lf 12953444497) (lf 12953444497)) (node (lf 66526426882121) (lf 8855401025763917086774) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872528070710259515480) (lf 1098983323579875366) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14161191059) (lf 981891932693938220) (lf 1062957271447273508) (lf 14161191059)) (node (lf 2039991) (lf 7084387479601361141788) (lf 2039991) (lf 2039991)) (node (lf 1876163) (lf 1008926169741606984) (lf 1876163) (lf 1876163)) (node (lf 115457138689183988937637950) (lf 1004421477716131914) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88521223348365) (lf 981886984287633466) (lf 9002956957358282653738) (lf 88521223348365)) (node (lf 1613893) (lf 9150422824656682041388) (lf 1613893) (lf 1613893)) (node (lf 8255283307) (lf 105012488011784) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 6567707497755597504520) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1062926485121433612) (lf 1597579)) (node (lf 1400875) (lf 6641530507245635469328) (lf 1099005860212703324) (lf 1400875)) (node (lf 981902380672499858) (lf 8264979113515059462196) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846332147) (lf 93464864047140) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321394720907) (lf 1080971122617221136) (lf 7748515297854340235284) (lf 86321394720907)) (node (lf 32439284424723) (lf 9298086833846011674640) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357895706) (lf 1135009369000837178) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956185305) (lf 882810542271004722) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3691175955) (lf 878307492130979886) (lf 129749620588580) (lf 3691175955)) (node (lf 1126004372998078634) (lf 963856087936204828) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258181) (lf 9298140911126400680014) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 1044950569250971730) (lf 8658067577) (lf 8658067577))) (node (node (lf 86441664369572614215221262) (lf 963877535526600768) (lf 945853784457363506) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 1135001672419442732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 122604942032908) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457327) (lf 74772964999176) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 9002812825677532119052) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 774698305577123856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241853461) (lf 1080962874132201524) (lf 6241853461) (lf 6241853461)) (node (lf 139104933028083) (lf 12818546724) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154255887) (lf 878307490923020316) (lf 9002983966861419020308) (lf 3154255887)) (node (lf 1482805) (lf 7084324429206577840156) (lf 1482805) (lf 1482805)) (node (lf 68725718605853) (lf 1135012667535720512) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 1004418178778546244) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319061) (lf 878307492533633076) (lf 8707664934791293583398) (lf 1319061)) (node (lf 8389140533) (lf 8855446047466539712540) (lf 8389140533) (lf 8389140533)) (node (lf 7047274567) (lf 9298239996915272777818) (lf 7047274567) (lf 7047274567)) (node (lf 17248952545) (lf 1098997069152944216) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214830097) (lf 1135012667535679552) (lf 7969939303522319876164) (lf 2214830097)) (node (lf 12175328519692063694914) (lf 9150666019036560490540) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104127590573) (lf 972854491702034444) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375425) (lf 7453250292487068925960) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 1062926485121892364) (lf 11208417415)) (node (lf 129753983303820) (lf 7084360451406527102992) (lf 129753983303820) (lf 129753983303820)) (node (lf 135804250415315) (lf 9298167918430513791028) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147447) (lf 882796792805621798) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971784716) (lf 783720904101576748) (lf 945849385739436068) (lf 1224996691971784716)) (node (lf 1499191) (lf 9150368772665060474908) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695256) (lf 8855446067257749012544) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304224719085) (lf 945864779774967878) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550643867) (lf 107214598111286) (lf 1062940778773053478) (lf 12550643867)) (node (lf 1564859) (lf 7896017206044386557996) (lf 1564859) (lf 1564859)) (node (lf 66528037642341) (lf 747672311309844488) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326221) (lf 1099005860212703327) (lf 3326221) (lf 3326221))) (node (node (lf 319523) (lf 1008919579315667022) (lf 945864779573641286) (lf 319523)) (node (lf 1613965) (lf 7896071250339426730030) (lf 1613965) (lf 1613965)) (node (lf 16040943823) (lf 747678908379611156) (lf 16040943823) (lf 16040943823)) (node (lf 3342663) (lf 9002893888271801679880) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 6124985642184786214924) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 1117015860944044067) (lf 9002984000946279481426) (lf 819750800901554310)) (node (lf 1974417) (lf 9150666020136072118318) (lf 1974417) (lf 1974417)) (node (lf 1974509) (lf 1044940126843371540) (lf 1974509) (lf 1974509))) (node (node (lf 13624369291) (lf 878304191582781456) (lf 7748380189865518874644) (lf 13624369291)) (node (lf 16174817453) (lf 7896071233846752313360) (lf 16174817453) (lf 16174817453)) (node (lf 66526963769417) (lf 9150666024534118629430) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775554793) (lf 882798991828877354) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161240211) (lf 1080971124496269356) (lf 1098987168514752548) (lf 14161240211)) (node (lf 2040001) (lf 8855274910680699322396) (lf 2040001) (lf 2040001)) (node (lf 1892547) (lf 1080987063388209224) (lf 1892547) (lf 1892547)) (node (lf 2105567) (lf 1044946171204460618) (lf 2105567) (lf 2105567))) (node (node (lf 87971467575436) (lf 1080966176089964602) (lf 1062942977796309034) (lf 87971467575436)) (node (lf 47834058006599) (lf 7896071249239915102252) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255266891) (lf 1044909887320743944) (lf 8255266891) (lf 8255266891)) (node (lf 3375401) (lf 7748299118475156291592) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1089541) (lf 3514795) (lf 7231871351402665394188) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 702640711539064848) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241853523) (lf 864790089333997620) (lf 6241853523) (lf 6241853523)) (node (lf 16577880243) (lf 122608700391460) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720901) (lf 1135014318145765392) (lf 9002893894868871446548) (lf 86321394720901)) (node (lf 92487031319406406334308386) (lf 8265123208911926280208) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 138003407855771) (lf 8265123232001670463546) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302812360920) (lf 972875382422962226) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1237127) (lf 981891932828155950) (lf 1099008059235991588) (lf 1237127)) (node (lf 4362559541) (lf 1116978477548503068) (lf 4362559541) (lf 4362559541)) (node (lf 7315693605) (lf 8265123247394833252438) (lf 7315693605) (lf 7315693605)) (node (lf 8658034801) (lf 1062972121699680338) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 981891934036115520) (lf 1044932977064902706) (lf 1564833)) (node (lf 57730333745223) (lf 9298086849239174463532) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429788191944845590572) (lf 860285394758287372) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3227955) (lf 6272640657369000624136) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 8560172032700990390284) (lf 13221666949)) (node (lf 59926403964965) (lf 8264916043329066860560) (lf 59926403964965) (lf 59926403964965)) (node (lf 7852499013) (lf 8855364995867386429492) (lf 7852499013) (lf 7852499013)) (node (lf 139104933028021) (lf 127550328922148) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956871) (lf 927848736091652124) (lf 8707908119275567382548) (lf 9731956871)) (node (lf 29140480991253) (lf 8043555121041219354652) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389369885) (lf 8855365002464456196160) (lf 8389369885) (lf 8389369885)) (node (lf 16846250171) (lf 107758314094655) (lf 16846250171) (lf 16846250171))) (node (node (lf 1777813) (lf 963877534721294388) (lf 882796792604295206) (lf 1777813)) (node (lf 3557138461) (lf 9298239962830412316700) (lf 3557138461) (lf 3557138461)) (node (lf 16577798375) (lf 9298276029010826690656) (lf 16577798375) (lf 16577798375)) (node (lf 3162371) (lf 127550328922204) (lf 3162371) (lf 3162371))) (node (node (lf 6509830161) (lf 117660831105096) (lf 9002956971651933814852) (lf 6509830161)) (node (lf 14698537163) (lf 6862999539014284247086) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 122604942491660) (lf 1957999) (lf 1957999)) (node (lf 3522881) (lf 7231925392399170682888) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 3441023) (lf 9003074034455920082956) (lf 1122313)) (node (lf 11142328850567594819598) (lf 8043591143241168617488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 118211661586583) (lf 837769591081353270) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 909832139229970470) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940489) (lf 837764099630121004) (lf 1062942977795899428) (lf 9731940489)) (node (lf 11437512784544503480342) (lf 7084360458003596869660) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12987084341976450662432) (lf 9298239982621621616704) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 140754468946156) (lf 108858027245638) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 12550627467) (lf 1008913531129298998) (lf 7231925411090868355114) (lf 12550627467)) (node (lf 1441222253865320480) (lf 9150395803058917769260) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7584161865) (lf 860285394489851912) (lf 7584161865) (lf 7584161865)) (node (lf 3490065) (lf 5460866824533992112136) (lf 3490065) (lf 3490065))) (node (node (lf 1400995) (lf 1117005970372755534) (lf 8560262136579375169606) (lf 1400995)) (node (lf 1695823) (lf 9150449847353957941294) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 860285395295158292) (lf 16040714415) (lf 16040714415)) (node (lf 3490121) (lf 8560181037701221892104) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 9002677717688710758412) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1135030264486920288) (lf 9003074072938827055186) (lf 8486322024707295297670)) (node (lf 6107619411) (lf 7896026217641687826484) (lf 6107619411) (lf 6107619411)) (node (lf 2105585) (lf 1062930883168428052) (lf 2105585) (lf 2105585))) (node (node (lf 15944059559941) (lf 89619861930000) (lf 8707628896098669903892) (lf 15944059559941)) (node (lf 131954281660588) (lf 9150449830861283524624) (lf 131954281660588) (lf 131954281660588)) (node (lf 16711950553) (lf 8265006138411358617658) (lf 16711950553) (lf 16711950553)) (node (lf 16712130793) (lf 909820589593149482) (lf 16712130793) (lf 16712130793))) (node (node (lf 3557007381) (lf 1135014320024813612) (lf 115454895603748) (lf 3557007381)) (node (lf 8254873651) (lf 7600923335263932383260) (lf 8254873651) (lf 8254873651)) (node (lf 1925283) (lf 1135039055815114824) (lf 1925283) (lf 1925283)) (node (lf 2056415) (lf 1098989372571549770) (lf 2056415) (lf 2056415))) (node (node (lf 270359) (lf 1135009371618508858) (lf 7305793456577180106802) (lf 270359)) (node (lf 98531217821732469624815622) (lf 9150449846254446313516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 1062972116733624328) (lf 15906726059) (lf 15906726059)) (node (lf 3522857) (lf 9002677715489687502856) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 8707610877302113878028) (lf 4630585349)) (node (lf 129204361732267) (lf 8264843985735028801552) (lf 129204361732267) (lf 129204361732267)) (node (lf 6241804357) (lf 8265006135112823734324) (lf 6241804357) (lf 6241804357)) (node (lf 9224480056519836713138) (lf 111063492804644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95118293049477) (lf 878297595318222876) (lf 9002902902068126203924) (lf 95118293049477)) (node (lf 102816485367955) (lf 9298167898639304491024) (lf 102816485367955) (lf 102816485367955)) (node (lf 1126021967331868826) (lf 9298239979323086733370) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8255332443) (lf 1098983324385181746) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642887) (lf 1116988376039227438) (lf 765703202292449318) (lf 14429642887)) (node (lf 3959857197) (lf 9150512887853136592924) (lf 3959857197) (lf 3959857197)) (node (lf 15906709733) (lf 8855446079352376918102) (lf 15906709733) (lf 15906709733)) (node (lf 8657969217) (lf 118753631895640) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 1008913531800387648) (lf 9003074055346641010738) (lf 1564827)) (node (lf 48933166948361) (lf 9150548925446248644652) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980484331) (lf 891789698409218060) (lf 16980484331) (lf 16980484331)) (node (lf 3424567) (lf 7969741112153366380552) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3375481) (lf 7969939272735994298380) (lf 4764803079)) (node (lf 3020201997) (lf 6641611572038928285712) (lf 3020201997) (lf 3020201997)) (node (lf 1761367) (lf 8855401024664405458996) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 129757338239012) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11745222791) (lf 1008895937198424092) (lf 801731996492808228) (lf 11745222791)) (node (lf 7852171301) (lf 9297933718055750565916) (lf 7852171301) (lf 7852171301)) (node (lf 778331) (lf 8265105220901695832128) (lf 778331) (lf 778331)) (node (lf 68727732019293) (lf 1044942872669577284) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1777801) (lf 1080962877555081268) (lf 8707773021182350671910) (lf 1777801)) (node (lf 11658900736126495391788) (lf 6862972516317008347180) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 16040911015) (lf 630578720997998600) (lf 16040911015) (lf 16040911015)) (node (lf 3227907) (lf 134148203970623) (lf 3227907) (lf 3227907))) (node (node (lf 12953329821) (lf 131954482479176) (lf 9002983993249698086980) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 8264952088618760306734) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1062954524816015372) (lf 7584210991) (lf 7584210991)) (node (lf 3227973) (lf 8560090965708674318344) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79174032212100) (lf 119859854393379) (lf 882786895388770324) (lf 79174032212100)) (node (lf 11745419407) (lf 9297969740255699828752) (lf 11745419407) (lf 11745419407)) (node (lf 9076798002144061472918) (lf 8265006136212335362102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 972882534013272102) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319057) (lf 878307491996762156) (lf 97862709297188) (lf 1319057)) (node (lf 12282290327) (lf 8264952078723155656732) (lf 12282290327) (lf 12282290327)) (node (lf 843877) (lf 1008919572671742024) (lf 843877) (lf 843877)) (node (lf 1056887) (lf 1044957722384859206) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 864793393975787578) (lf 7305793452179133595690) (lf 1286173)) (node (lf 565315) (lf 7896026213243641315372) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 891817738707189768) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293461) (lf 7231754255613330292744) (lf 3293461) (lf 3293461))) (node (node (lf 6778363941) (lf 1008923977362178134) (lf 1098987168514932806) (lf 6778363941)) (node (lf 13893198023) (lf 1135002771931070510) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792662171752) (lf 1004410478975811604) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3260747) (lf 945830694713180168) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335431) (lf 3277149) (lf 882782497342259212) (lf 1335431)) (node (lf 7046733833) (lf 1135039060579942512) (lf 8707908156658962727000) (lf 7046733833)) (node (lf 102158438020456222074355730) (lf 9297978767246163886132) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896947) (lf 105014500835364) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887652990688889487364) (lf 963859940119330832) (lf 7969795161945964691476) (lf 9887652990688889487364)) (node (lf 131954281644176) (lf 1080943082922901520) (lf 131954281644176) (lf 131954281644176)) (node (lf 67626206978123) (lf 927843783054786618) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249018101) (lf 1062954526829281322) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537312389) (lf 878301994572759086) (lf 1044953867785797668) (lf 10537312389)) (node (lf 138001260109995) (lf 8855301932278463594524) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 8855401038958056620110) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958111) (lf 1004421478253002834) (lf 1958111) (lf 1958111))) (node (node (lf 221207) (lf 927847087293972544) (lf 7969885250431186681906) (lf 221207)) (node (lf 1035945575865442498) (lf 981879282807144492) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15772246187) (lf 666609717040283660) (lf 15772246187) (lf 15772246187)) (node (lf 3309867) (lf 882780298319003656) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3244397) (lf 765688908641288204) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 6641602564839673528336) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5570600981) (lf 927840484519903284) (lf 5570600981) (lf 5570600981)) (node (lf 68727597867061) (lf 122609640030244) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6346382602072256233604) (lf 878301993364799516) (lf 8560235087493820203028) (lf 6346382602072256233604)) (node (lf 8929061901273753084066) (lf 6420241642551826022428) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725987057755) (lf 981890277923422272) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 909834883244310596) (lf 8255135803) (lf 8255135803))) (node (node (lf 14563860629) (lf 819754099167117364) (lf 7453286337776762372134) (lf 14563860629)) (node (lf 8389091373) (lf 9298122869240100470812) (lf 8389091373) (lf 8389091373)) (node (lf 15906676933) (lf 8855446081551400173658) (lf 15906676933) (lf 15906676933)) (node (lf 17249050849) (lf 1044957723592818776) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826967) (lf 1116998271643877440) (lf 8707755023276515573828) (lf 1826967)) (node (lf 12101532535098123534344) (lf 9298140892434703007788) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16980517101) (lf 945860934504169484) (lf 16980517101) (lf 16980517101)) (node (lf 3178813) (lf 9002758780282980319240) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11208302727) (lf 3506553) (lf 8560262104693537964044) (lf 11208302727)) (node (lf 11611234445) (lf 9150368766067990708240) (lf 11611234445) (lf 11611234445)) (node (lf 103366625961301253300994070) (lf 9150566944242804670516) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135043461982748852) (lf 860280998456541222) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1187857) (lf 1116982328255512604) (lf 91265639432228) (lf 1187857)) (node (lf 16443154611) (lf 7600842270470639566876) (lf 16443154611) (lf 16443154611)) (node (lf 1827035) (lf 8265123235300205346880) (lf 1827035) (lf 1827035)) (node (lf 8389566557) (lf 1098986074036666436) (lf 8389566557) (lf 8389566557))) (node (node (lf 6107127827) (lf 837769597188259894) (lf 9002956955159259398182) (lf 6107127827)) (node (lf 516155) (lf 6862999537914772619308) (lf 516155) (lf 516155)) (node (lf 9076870068535266164902) (lf 1004384089891045384) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178765) (lf 1062977062656868447) (lf 3178765) (lf 3178765))) (node (node (lf 1843361) (lf 138551552344136) (lf 8707908145663846449220) (lf 1843361)) (node (lf 15906463941) (lf 837765193034842158) (lf 15906463941) (lf 15906463941)) (node (lf 16175194347) (lf 105013292859412) (lf 16175194347) (lf 16175194347)) (node (lf 3162439) (lf 7969876220142187741192) (lf 3162439) (lf 3162439)))) (node (node (node (lf 5033517067) (lf 878287698908119056) (lf 972858889278357524) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 7084387473004291375120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401673) (lf 1116992771199664182) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 91265841201190) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 927848737165393964) (lf 945863679390810148) (lf 5570453523)) (node (lf 1499317) (lf 6863008536317934354460) (lf 1499317) (lf 1499317)) (node (lf 106994141370981130044981282) (lf 1008923970718318664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007727) (lf 945866978798223434) (lf 1007727) (lf 1007727))) (node (node (lf 6241361941) (lf 927843788759089210) (lf 8707746001783609655338) (lf 6241361941)) (node (lf 1614019) (lf 837764093523214380) (lf 1614019) (lf 1614019)) (node (lf 136355080093924) (lf 945860934235734024) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408159) (lf 8559919828922833928200) (lf 3408159) (lf 3408159))) (node (node (lf 1368103) (lf 1135024766928781398) (lf 8560262138778398425162) (lf 1368103)) (node (lf 8781650092016033906830) (lf 9298086850338686091310) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107241) (lf 1004413777510744084) (lf 132507192107241) (lf 132507192107241)) (node (lf 3440975) (lf 8560262102494514708488) (lf 3440975) (lf 3440975)))))))
set_option maxRecDepth 524288 in
private def p36559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7e1c0839e87430e041d0442b870a10aa238c4e108e111ce270847289eb137427a44bb89be12ea25bc4df096d12d626f84b48973137c25c43a787020e9a987c385261d4bbe0f792ee8a3b147498d527389c249ca94bc1f1252d084e2ae82128eff1dfc0d3535f8a1a195a3c8c85b0f214c96099932502b1204641788108f6f216c3db535d84660c929a4c1670311457e9a4915ea6b709cc0448242a6b34adc3c7535780c64d4495753558b6616ec28f43a780d615741d3535383e21b1c36082c4a6a3035c069802ca69f143c01092aea69b135439c84eaa6974d2c219844d0892429a9a5d34b088210f4854534ba17611548e34429870a10a29a4d349211e11548a55349888210f48455347888247229a2c4550882472a405c73109b24d0420b8813102a21ac433882510164b540cb8460a68714dc2bf477b8fa21dea9a0c1610d7e105c252533f8d8e0c9a980d30121fe41dc21d910289df1354277438b80920e2a99ec4e109ba126299dc5530afd4ce68e990c508a248622efc5e10bbe147a99bc82910b3216c42c533589aa072c26584eaa6673dfc0bd8f949efb336420b8ce09edf3df40bf81811edd3df67c9817b1ef94cc62a9857aa65f09c4120532da15e475c21a91cea65743348ee843f24254ca638587130dd110a631a8428a64f4c1c5908b1106622b52992c4e1247e4c4433b8476a2bf42548af843f22a54c8e70e8f33087e3b8a214c11108514c8626284cb1a81128e0ae841709454c7e1c1859f0a3d4c1e9838b9706662e1a98ec25f0d294c6e287802104290ca61b383288f431f143d0531983a64c5e0d9818ca62b041c2155313a62610dc2179100a627445422190fea623017c10a530f89be1384212530d8ab6155c391530b84660c9a158c1eb05614c2621a843f1fbd4c1e19e834919354c161c2810708514c0e3638328a6034c0483e843721014c06228843f222d4a6e39e929aa5ff0e1421452fd870215441d152fb83da154c10852f9818e0d842eb873525521f7e2fd87a38fbe1e8a97bc0c704dd4bd60ea92f086570d9c19552f386ce1b1c19552f182ce063a977c59f01220912976c5ed0bd2147a8f7c1e900f608c28dcd1ef23a60ecc8dc51ef87720eb48f752eb826611d23aec37b0b221d7497252e9835206cc0ac52e786ce189c3158326a5cb07a403f82308fb7208c3ed477790461dda971c6130c0a1c8a970c1f1025e042410a850d05811de63e28778a5bf3fdc803843d1fc14b7696e845308763fea96ecff70882401a96dc50b0a1a1b4a91fc55d247d4b6629b855325614b5e38c8715041a09fa96ac48b09d5203e26c87fd100221ac4278769101e039c0cb8462a5a71d0437752d18bae0d8c063826ca59f135439a84eca52714ac01a9292a4bb14ac92e52cd8a5e162c0f4807b250e08bc965d2610f054b26958873b0e454b1e1c084e309c20e9a962c6970d521c8a961c07f045d1eb643187aca583044421642ed86c20bb2950c35d25414afe01b8388842707b4035827904254af6178923ea5770d7439a92a325524ae63e392b790d61e8a94fc667253d4ad62fd92b38fbe1ff2958c6c30d82147a957c1ed042548fe0f6923e96b71b143774a4b94960a1c1468b5a94b72b341408ae09497296c1408a4aa55b057425352ab8bae17ea954c5d7040209ba953c4d503a24a8427692a58f9a20b6417882ca5470d84950c1d106dd4a7e1b082010bae09bc0d182eea53b0d9c367929b8bbe1c8a94cc4df06ce1b4439152978c6a044416041938c4a147c336865a832306440d48192a51313fc94485aea52b03c403b529383ca4a4616b825903f94a3e3638722a51b20fc3c3528b8ea21f4a944c83d10c620ca943c1e50076096c0fe52858b1216aa941c1e505ae092c0fe5281817e06140c381c2a4ff0e242d7927b8fae20fe42a883e8f3349ec3cc527d81ea01da3f8c7f124f7218c3e952798036004c03b52778c661b4416152758a660b6c0fe52738cf604e423a4775908e1dd2938c7f110c61d7a937c68f0d361c8a353c68b0f6a21ac42b4695810a02fa2d8c5790d2a1a9c39145ad8b6213e42d6526d828e04f40e1526b8b1216ba934c6cf064d499e28f85f10c4e1c8a081c08504e2090a080c1030202070a932c4e30bde0ffa379c25321d51bc637887090de548e60f882e12471497e129925e8fcb208c3f25255a4aa1e62931c7070bf621a43efc86b10911ec643187f08ea31d443ef4007800e001416687b0a4c3218c3cc525f800e000c2c5822e907704cc0e147558eaa20ea92ec6dd0b5d1ec618a861d05651d663ac87b08fc31d543f048078fea2154403475d87961d743cf525b86fe0e2a92cc5af24af1fc492ac8631079494e39485faa4a31854927c6a30b01493630a857c8ff30414091475d8eba1fe23d7c7af0f3721543cd524b820e048a924c0eb248f20ac3b6c84f0ed9491609a81370059490e097812d0059490606380e8a47f01ac10a523d811209cc123523b85ba0414160465f8136038232cc65f0a0a19625c0d23b06860cbc5c084bd170548ee91d8337172212f45c9523b992e12f464a5239820a18ac1605237835606cc0c75235835a48ce0da818e9fd70eac1dc83b51fd548c6082802d0a320b0a917c04b024548b62188443217948ae915922d006200d4806522da4563e0c01d8f6ea45700cc01c803f1ee1) (ReplayFast.packedGroup 6 0x2f42e592f1031e1bbc0b294118d86503e1238266a68331949c180bd26820a0461d83351856074c978534198d229d45ed829d0e6a073c0eb9341281b4fb49b1540b8d8e1bbaa04c5bf0ddd501e3398722a80b17741f9462f8c5e1c8aa01c5dd04d950060eb92f0a7ff09542fc53fda6ca0fb29fdc7cd105a13ba9fcc03d01454fd6978833118554fc62ce8246a68312fc9a0818ea7d7168c3775325818e175c99253e7818e039a9c1ca7515f64f9c9f58c4918761d2c0f193830ed21ff49c98c59092613d29f3cafb14ea071c63293f118da4fd430b860f274e31249f3876d1056122427453f594ea31949f88c6d18d21cd49fa8c3b053e0a741998c2b04664bcc0b98c5f09824a6a9fbc71b04fd4fd66348a7509961cd40e384ed27da2f6c1408b6f01364fce924807518914fc60e3872b27de20ac3b693a718d20d349f68c3b17b60a041aa8b6ea7df133439584eca7db20ac423876d104a4adc06385d7255621bc10e80e8a7d70d24199834d16de30ac63693e98b961b1c39f86eea7cf130437786c518bd4f962cb8240a7c7150492d483b89c220ea9f0c7ed10554f7e08f811b00594f764068462a7b712f462f53d98d8a4f5e0b493b0a71b4e342fc53d58f1a1f729e9d24709dd4f4695b8768a79f077c27a53cd81960fd29e5c6d109754f2625c8c5107864e6e2ea939aa78f01d496c53c582c2129a9e1c1ad037605629e0c05f255d4efe0b484b8a77b17541f953bb80ea03a29dcc55d07494ede0ae84c7276b1acc25353b381921754074821f0bf54ec61e784b8a75f14bc9d6c25b250e4a342d7539fa73e0fca9c1c40d14ea071c03a9382a7570f3c9d4c1730da212e22fec71b08ed17de2fe86f90bed4e9e624807501d203242018c50a70310149c08c48a74b08a413653a38ede1f329d0c48909dd4e7e1e183eca73b04c4188539b81920fca9ccc5390afd4e5e42385faa72b1b1425c53938802102c6288c6901924e462ea838f07e94e3e3e78852a71b4dec277538b871e0efa9c4c05d00ed4e1e0ae86b3270b105c252538381d203242008c50a70331442b7937f8baa17ea9bec4ed26f720b44285379a61603a29bbc7fd0ed14dd62b792aaa6e7177413753718aa64c429b7c0e9261617ea9b6c6b309494dae9b19369a48e03a29b3c01525fd4d761c487db0ef91e863d08780a6af20d4412534182d2317a02ec05b00ba070a997c00f0ef94cb62a885370af549269249362a64b039c2fc930b8ee2214a97bc53726614b86359884ea5b3032407452d58e56133427552cd822218d416152c380220074091528180964a0293fc37724fd4afe0f693249017199440552ad83da4d5a953d34b2659128e26b84a2a5471cc496a529b86ba4a9a32fc1c70cbd48c60f89230a5070d9c9ae527589ae4d02439c6c325351d7603f875c90e307b4997486f86c64bda436c36b261521ae09892e090cf07b496c486384b64b3242dc377257d21562c892c2909f135c956484d807e49d2417c5332505208e39c92a29033011494a410383de040a156c1eb05590dbe1ae836e84db0d8c136422d83d208b2118c1e9046108be0f4822e8fa3073492044ed89aa13b21c8c37907210e5e1bc839685df0d84177426f86c609ba135c36304d50f2e1bd83ca85d70d84175422b83d208aa0fec1e503f90ace0f582b2855f07ac157438986ee0e221c9c37907250e561bc839487330de41cc441f86fa107a253c4d7094d0fce26d83f2834f1f440d347cf8fa21f3a3ddc7d10f751eae3e887aa8f2f1f443cb47718fa21dc2401c82f10051fbe41788188edf20bc3b747c5905e1fba3e1c7c50f851e363e2878c8ecf1f143b3400f9046003a3b2c8230ec9211e427884c9003213c40047ed909e1fb23d3c84f0f4d1e4e4278792901b216c40647eb90b61faa40ac867102920d643588348eb721ac3ad481390d6204a404c86b10111ff643587fc8f7b21ac3de47b590d61ed240fc847103d1f0642387c08feb21543fa476190aa1d82419c86310651d3e431874e8e0f21cc383486990da1c1a41cc8710e0d20de4378706906b21a438344ff906a13fa419c83309fd1e0641c84fe8efb20dc27f41a78f02069a3adc77d034d003e3ad800e8eaf1d5c00747538ea6003a3a7c74f001d4d961fb83d6a5230794295929086370d7c18d44a989ae12a2252c4d70949117626c845c88c31364230445f89b2117a231c4d908c50fd626d83f487930dec1e443cd86f60f321e3c37b078d13ae26a84ea89cf135427344e989aa13a2916c44b24594d6e0f7935aa69b07449a6533f86ce4cfa1c5c37f07154c460f69310a5d71384975531f83de4c7a981c36726054bd605992f4a62b0e1498a52bd8aba4af29b1c1cf259d4d8639c92a0a5cb164497252d781ae4b5a960c63525814a1e2979286a4ef07c493b531b8a76496a934c36724d109fe1b5827e87ff138c1ff423f83de08fa121c1ef048509060f782408967137c25943d787060f5a91dc1f124750bee1b482fa884b0e14212432d86ce0cb2193c367064d0c961b38324842b07b410a421183da084210bc1ed042d09160f78244a47b07bc91e42bd83e20af2160c1f1058110b61c2842c884f0e14213420f83da083a1d2c381074911e6270847888ef138423b447589c211d2162c1f105890afe0f882be858707c4161424783de091a1d1c3810745)) (q (ReplayFast.packedGroup 6 0x52c62898246a95f03ec07e8e29293638eaa56c07b00fa3a347398ebc8fcb1f943be54ab8f320e226bbc3ab077235da6f2c36706d20dac1208de5047d52a6a5485290a4e38aaa54ced50a6a3932a47d4691ac951d61b3836906d6083c00e82c50a1a0842a38c36706d23b7ca458ea69d0b0eac1dc8e84a8d70214123543380f6027a743d4691ae13a16a348d769cfb51a46b54e7781e60a72739c36706d639be2cf8091048d387e70f8d649ccb16441e54e61806a00cc6ef47538fc21d4a72fc5331ec9085e1b4836b0aba01ac10b4e1f86d20dac97d4de58a16006c10b4da98a5e07f4946926a9acb35947328e7d1c3e37946d4803b1cc21e0c3c587870f621d9441f83e507b23a14737852f1cbe096c9358e6b80fa50cc0514e619c3e37946d48d651cca51ac163928728e937966b283e71cc90a6e1b583650c1e0994079829a9acb387c02185351cfa39846f2946b058e110c21b844f1cee39cc743862928f2523c73581fd0f161f6c1c48d65075a51c2a53c76501453a0e2a383909acb39846f283ab077239ac6b294790a1a529a730ce611d0e114c73e4e619cc2387c01f946b058e39f42288e651d061e2c3bb811902fa0f9c6d454a7875639ac23294a580c20e92a51c07f0b220f32a4fc07d01453a0e70f803f293e14a42978e831d0a5286351860b0b01527e70f946b058e523c0fe549d8c521952730c0fd01f639cc730949b86ce0da4a4cc1110c6a0b12a42c04f2635397e2c594851cbd525ea40809ea92b000c00282310f5e0acaa47ce1f04920964125948ea9270dac1b2946ea9230d9c1b5947ca91f3a1472f948d86ce0dac9f2548b8c560afaa44c3331859521e03d80a2a90b0d9c1b585850b12091c0488e6ea9071b5432e54818ec21e1aa3fcaef15da0cd457e547d810a08faa3dc3b30a8e015c1cb547988ca4c12a3ac3e51d0951aea3a8e7728d6052c6f2844b089a399474394778a820e2aa35d4751cee51ac6b294771d061a8c74384451cf951de10f8e1ea8eb387ca3586ad02ae3a0c10f8d64a8e714ec1c554719d0635941b5836501ea51be30a829ca8db18a498a546b86d20d94188546986d20daca33c05f041d51961af86b51069518ea318c2f066a308aa31c33b068e3242a30caf118960d0461144238a1a0e8c21184788c5f18cc317545f83be04cc27a870b08ed517633284870d0550160659404a8b704cc0ac541f839e0324a0f84eea8b302cc0ea818ea8af05cc36884b6a8ab0334067802ca8a71d14a255451a7460dbaa27c67905f5513639584bf09d9512e0ec84f49857073c6155449839e13baa23c66902560bbaa22c78d0f01510e2ea85f8a883199c177543fa87e2efc2608ad6a87f12fc2668acea6ff15b49bf543d827211e2a1dc6650d0d50e6087810b038550de2b783bea86b063c9788165048950ce26383cca8630d9c0b381c2a85f059c19553db82564f6aa16c0852857165c121542982ce4c0a53ac1d925e1160e41a8a748b0316042808582a84f1ca40e784c9281950960e3873509965032a11d24701cd508602280bea7df072c9f7541f87e65076400882aa83702f497853ff820a0af29fac13908ed1eee09984768e0f1eec38353f3870a0e0c25a53dd82ce06329edc66905d94dde1ea817109711ffe9ee87fea65f4ddc074405580aa152499753b1809602fa9d3c1ff0445003e007879ea743011c02e802ca727032c1139402a7071b149d8538184864c2e28185130cb531a629c865a98cb211c2fb4c5183a6063a413c815104d30ee07f932e98570324073480f826611e20cdc80f081e203c206819a983b08cc9794bdb8bae4aa45b7c7a30bf12bee0b181650059066e6328c6915f606640cd81d11876203c39a828717b630749c04afb98ca203c2028c511856032c5ed930b15f60754059828705062dbc61d530b901e10146288c2b01962f6c1438283270630ea5b7d3f516dd30ae634880f18564c2c61d538386922dba985c7352702214c3e7836e9857203c39a828717b64e041b18c1d90924adc95483031839203e615840b101d31660b4818e989315bc03a85f7261603aa53ac8490bf1203e9c18c2b03b229d42008c4918a203249d086f70e4a13d423d814f0926064462c809527260e3c40753a198d230ac2008c510baa31249c181d914ea4e840e68c3b0e9613d4249856f18b217ec9599392a74329d4615840118a2032463485d5189231b62b7807526dd317e0b392f29857317c53a8c65039e31246158bdb051230ec39c93a70eda20ac9d04c2b94ea317c2018c51019231249ed8b6f0c1e185c63281cf27e6506c3958c6d0dde1b1c61593ff274d506e0e793a0a7ff1da411492b728054fce064882510564adc3b6940304a2039a9edca7518be0a3c61d8c65039e4e9c9a0c76d0f964d8262fd34118ca317c2648c6d053e4e0c0eb874127e60fa45ad93daa7e7063c0b493da98bf2dbc634829f14ea4d8c4158847104a204c0e793ff0b461694636874116b61bbc3788c5f0d621b043638c2b02c2129c1e1941b012a4fcaa0dc3ed282b150432d53ff8bee15bc62453c98bae031c412882b256e1db442392d127fe039a9a0cc6518d24d046369415050230ec39a8a75039e4e0c1b7929b0f9a200c9ed816927b21b149e45415a82a0a72a0cc70b0e261bbaa0bc5af0ece2112a0ad34118da4e0c0eb87412827) (q (ReplayFast.packedGroup 6 0x82410387810e9e161403c824696af03ec08c48f186ce0d945af8b6106662b02156c249049609646d6948d1bad0a6e7128d5b053637cc01f8ea7059223c476d852f04b235ac3c192610f5a304407d81c1062a162c75182ac91e303ec01f81c103ce0d9c1b4836b1aaa3a34125831504ca0f8c4788b7316ae3af4103807f001e4b92608cd651d190a6e6088def008614d41638d6b0f061eb49308e9b0536092412594911bd50a6e14d8d651bd50a6e18a829b045a08ac27e800d05650a6e18a829b1c2a162c7438231001a0ab274dc0430a6a0b1c6b587830f5a49840e080fb1d36092c18a82ad056613f4751c20104593a6e6b284511d3535ae0e0836b06ca07f410d82491ad60a52608cc111bdf37bc2288eb29aef162c2d74c118592304476a843f08aa11442258d769d3f1e2c3bb81189aef3a7c29a804306ce0d9478b8d7704b216240fe8787107e3a8c2d78b5f1e570cd45b04e9f9aaa3a6a6bbcf6b1e563d0474f86290d4a49746bb4ea38b123a8a78bce9b1ce635dc78b8f030a06144c352865aa4bb140c32d4ea38b5e1b5412f8ea31d323cee35286589dab14d40218deb292235546bb82491c2a1614281851303fa1e1c41f925d0b5e520c70d4c11859207041b3836906d6304274ec7cf10c138967158da31d3a3b546ef8041087e11542258e3b1cb2390431486a50cb619640ab85210a0614e429e86d51ac235dc7268e531c4a0ee4129858b24fd304618a8bcf979e08046084ed59c56053c72084431c8d3a7674e8ddf05c63964224814f1c813a762288e4695ff080457f4e8784020702742c73306dd39f65b98e7784022d5a735c34d171138c62818e1f8a2619526bfc36706d20d946088c1306662baa6add49b1ab638ac71d8e1f1c6239641708d7e9c63356c715949b087a38ea70fc36706d24ffc15f862b1cb238ac22a8dde9aff10fc6ef4d5b9b0e35bc6ad949b1afe524c79284411b763d926f2c58b0b5536fe28685050afd35fea498e0e9ab7361c6b781c1043235fc6ce80ef1ab535fea4d8d7f1b7e36ec2208dda9b770d9c1b48de49aff070410c8d7f01de36ea6f2c62b05be0afa6ddc36906ca36646c686a305be0c426bfc1c10432526c07784411afd35ae1249491038208641b5836501de0a5c6c68d6b0c16093c6c94d8786ce0da416e93fe9aef0d9c1b5946a9adf086c0e04d6584be52426aac36706d6165ca354c3b86d60d9414e42178f6e1daa0e0c217187607046b2821f28d251d46b74c6fa51a16aa10bc21707ce3594a348dbb18de35dc0e08c3b0a52087c6aa8e850f0e20fc3c587650f061ec410b83d918de35dc0e08c3b0a52361c6bd926b0b1239aa6ddcdbb038230ec6b29469043e364a6ddc3e5042d31be10b81c11aca09246f28c6f1b76093412d83e51d3d36ee6b282491bca07046d6824f07ca375a637c3e7042f359470f82171b7631bc6b282491bca07041268e7c842f070461d821f1aee070461d85291d0a35dc0e08c3b0a52359410b878b0fb638c47438d649c3f359470f8dbb1d0d387e70f8d77038230ec2948e771d0b0b240fe4e77838230ec2948d65042e1e2c3ed8e319d0a0e2270fcd6528d235941248de5038236ec6b5824f07d2364a6ddc1c1043e30ea6bbcd6528d2070401a803b008635c41f38d5498df51a46aa4c3b9aca51a470f8c3b18de0fa47ae4c6f8382387c6b28c6f0492093c7184c6f9c3e363461d8d771b763b5463787d7107e2a041b583650b5617cc73b4dbb87ce30ea6bbc1c11c3e52a429783eb1eb930ee70f8c3b1eba36ec70f8dd11aee070470f8d6504920934718cde51d3936ee70f83e5295135de70f8c3b1eba07046c680351aca35dc0fe947505923ad26bbce1f0f161f6c63783e51da9327e03e83ca98df070401a8c9e9877387c6e881c11b1a00d4297825b150231bc786807d18761e0c3c587870f621d9441f83cd014616bc2638f4c993f52f41c44c3b9c3e2a040e0852f1aca085c7798057006a0de40f281bd06d21c741b59287042251d428685451d6a0b3c707814f08ee4c147928623187531be70f8a810382374412d852f1b1a00d46b28e731d3a31bc94394751d6a0f647a68c9f059e383a64fce1f1daa053c2218f3a98df01ec3c1878b0f0e49843b2883f045e027c2d585af0bae1ca43ef886e9503162c2c48e9d1ce63c320e0cd6528d22a040e08d610062368a5efc31529292a06a4781c129660f9c71542ab9b5a39cc6dd41c19aee38ac1f2836706d635941b482110a16083c00d82471aee38940298e1f1c9a085c7188e2b28d235841d983e71b4601eca3a8e2903d60de42a287210382394c291858b04aa0f641ff82ab0be6103c20585ab17be2a02155c1eb06d60d9414e94c1081a1d7c15592ba97bf0aac41e4a8186ce0da41b58365150232446378bdf1942327c2ee886f2572208a155c74f055620ca95dc36706d20dac1b28c9118de2f7c6508ca3193e032c95d4d779c3e39341b3836b1aca0da4108850b041e006c12385450a1a00740298527042e51a46bb83890faa1d543ee87670fa61d447188e25072e115ca6085f30ae652fc6ef92ff087e38eaa60c36b06ca0a5c14e824901be02d4a198da2a97f0da41b2867f0622053c1718e410d023962a5ece1f1aca085c1dc83ad1de552ee31492fea97314e492d54b78dc236a2a5ac3151d1952ce02180371ac1) (ReplayFast.packedGroup 6 0x162c0f287d30fba4984419878d24b20a949434e159ada162c6ea8c83272e3a8401d81bf0a5238540bb94870ece1f7442285ab043e15bc1c483d9269938566ea93971c2a35b26a3cd47098235329e9c4cf0b5d38562c58c831d4206fc29480950e2e1c3c0dc826706560f6437793eb03024f4c76985af06a60d0470a53eb8076521c5628ad70eca0cec3c59286a7a720f442292610f1a496419c92869adb375464181bf1bda320c10f814b1ad93a8612d824d1d414e5e1ed8dd4a69b052c6ba533d8772216a023c04724f94be62cb8244a58f15242a392a19c460e9c71a4f6183a21ce41b792a52699382627084e307720e840308d5e9bab37547048e0d0fbf1f7c7b04f6989c2138c2a485471bd20e9c6fd4f619c3a38342278df68fbf1f7c70e4f51965e130468847df8fbe10e47014f3f802a496a704cdd51c12053ca668f3f085e11147994f3f9e9610e478f4f298192073c788d3d301d13c2e02f82f104e2083a780c50d073d3bb627084e31cf60e9c7764efd89c2138c74583a71df93bde08282c29c1337547044e5181ea104a704cf5b299a3c8c0a784331e7137be27084e30a92151c74083a71de137560df94d11baa0fcc6f78f231da610c479c814d1b16087c7254def9c1201f404a83ed1e0237bc21b842f1d9a38bc10f81571ae937bea688ec71ca2149c01e84431bde3bda780c07d29a212742628ec71ca2149c01e84431def028c78f87670fba0e241dc814d1b013b660c080a29ca3095c71f4e138b2e1732704d4d11e023c2c21b8ec09bdf137426f84cb099e2ee42e58d429bab53447068e03085e11647044da78c56041417082c29b230bc491c4d538a6a37ba69bc6831a6b216441b47578eae1fd492e4853a66e1a2a0dfc1bf10a534c603092c6837f1f7c79481bf1ed210e47a847df89c2137c213930f002a141492d41bf8fbe06fc79f84598d4a4cf21f9c54119ad06fe2a083f3037e06c423d84591dee32240ac8cd7809e496a644c4e109c6531a642c5130859320e26f84e3180b02442cf83d6980718ac1614c01803602fa5fcc8590d152f560659402955716fc2094aa987d21bba421c1cb14b613b21f9c84307e5214e76c8aa910a6384a554c14f299a2aa479f48438be63d445ea83e907ce0f747b08ed91e2214b4555858917f213242d388430fb60e2424484511e7e053c7094bf989ba138426f8d2f093a11442278f291c2651b47b44bd59ea2137427081b10372137c5ea8d2f098a063c59d4bd59ea21c5c38784c928122ec627084df097a34d2555c0431ca12aa62188f2890a7115421f8f690fbf534479443f387e613843ef84e31a3e214c66c830906060c3c140828d18ae321c69e8c031556199c10080c70bba09bc3d28e510f6e0b24175485389c2137c69884dd1a6e1ce425e929a8fbf138427187df15521cd44298cc903a24a843e687cb105a211c26f84e309c2346c38b870f289a17dc9f58d2290a71cd43ef84e10baa17ec42987cf26c22ec454794cb15592ec62ea87350bf6214c3e7936110924adc3ef84e1050603d45f38d91019609bc10c8e5095531f7c26e84e109c6347466b8b7715520a0c60084e309ba138468e80cb16ee2aa439b85d51aa617ec07a8851109233fc6c88803256e0fd495483b1190a3cfc183933c96ef1cdc2ea81cd1497369c1b747df9aa6137427084e306060c3c140828d16ee292c68e8c851a72300455480c925521cbc3ef4a4b8e2e292c5d4c5cb25a52dde27084e30bae17545fc4aad8e6a4d8c52dd37b0bf5292e1468281061e0c0c1848249036206e452580bd0312053ca668f3f0cb23ca42198f689497138452d8a4b14da2ab41a98a3294b7296c5ea83531809292e0e7873509c2137c97c93ed1906513464444d38ec21d5a1f9cd5309ba138426984df09c637545da8bb317622ea439a85d50bf6212c428884910a61edc4168803256e1f3c9b08b8f06060c3c5bb8bb70cce4a7c41a8a4b01924d8c24f83f29bab37547b082591ca137561f493971ba9532e27084df26c212f466a539784ae39426d3d3970f953566a658dd51b4e087c0a58d58a997532c6e4844b1b41532ea658dd4a99b138426f94cca9a318a498754cf8fb60e22a66c107084d532e0ab8d59043e369aa64c385258136e66dc83a71b55531e03083a0a8971cfca2554c58da205cc19553b980d64ee2a61c4d5099218f495193370d0d4a3e39e928ea98350e497f54bf86260912a5ec5531e2d52ce1268fcca92b525416882d31f0552567c382db1f39524e024841525ba013c0248f9708723e4aa47c2d704ae07f2a41c6c5096551ae2868214a8d3142c957543d80fa027a8cac86323294b2e0aa814503854aee0b484baa573074c0c4525d80fa4972946c5470766015c1ca525d8b120f2a92cc58b04aa47ba78bc2f104293b5636386ea9d670bc41604ea3826611ca74dc6530dd53a1e33d943c9c2b01ec1268231259637be02181fc9bd701f42c492590795372e01d80351eed36b611c816f0649355607f82c9056635540fe44fb807e0c5407d82310f3a49843ac8783056613ec0fe4d9d83820da41b2821b04320c440a586a31b190ab66d782c90a6a010c15681fd0f161f6c171814f1b8a0e2424683b503361a8c6e84d558f5a1e0a608c1c10432055c6b8474f8a7a197214dc29b1b6236742288dca840f07040f3836706d6)))) (q (q (ReplayFast.packedGroup 6 0x123c42984ee814b199c34540a1814a000c050526b80c24bf2924d33709dd42760b383289ed321644254f459056211c2fa4b899e8a0d1c1978b889e8b2df419d8b989e7f19143218bca9e7301841d14f2f8036090a78bc5050a020bc478b801d058935563118d549e475344a6044fb859613ea78ac52d24fd0ab66ad82ac86fb12f41be4d9780f6365a734c7271cd1202e242880a9b87072c6e14d91839e3642785c367251d36761718d9c976313245d84f078a5a49aa77ec1cd27cd3bb62629386894713142514ee989aa4a8a766c3632551395e29a8e56845f09541174dcb8086372a75cc49328bd21560f48854909b0794426410384be040a758c26328593aae7558eb1132e0ccc4714eb1866a0d344604eab92ee27141a088c49d43149c99e422f80f6162c1174e938202048a745c67b27e939ee29c86a1267539d62a6854f0e4539b631582df0cb539a624594c285db199c1764e638466531272ed1ff243212749054e358a1e141c2bc4e2380d20e82211c01d026a108a70cc5550745385603281c29bff37fc84f82c920fd37fe16a82cb21e937ee2278455219137be6f782d1059e42da6f7d09d05b6468a6f6cded236a0b6c8504ded85a20b3c8684de9a3820b448cb42ad855a36c26f1c62f058537260f683810aba4ac26e1c4c109d503f624280fc9b733e941648fd29b57302c0638ab49b430cbc1998af68bcf179c28f4d91818e508c9b14d818e724a6a6bac5a50e5217e26b6c0c90baa0fd26afc1e30e9613d2644c08504891df638687150dd113fe39d86ae88b31754556437d88fa49d441384e885cf073ca2640fd8e6250ea043c45929a2021c07e8dc91e3e15846b6843b1e7103f607e80870ac20b9c08a8d6d1b9d0b9e2b082b106f903f621780870ac253446e182b11ad9021e1f3845901fa0de46af85611c2a13fc29382b11ada0df43be94cd05ce32246e48e451e8a3c7c75881e50086188c9ae85850b12021c7834c898ac20ac41be94cd09fe10c42218f2285cf1584158837d1b220b9a3d9c2df058113fe158856106fa38bc0a587b2874f011402f929485cf0b9c73d81571b42388a173c561074e39a41588d6d05cd0e9e2b082b106fa10c46f142e787ce36aa158c2b119120e9c17384ff0f67087c6ba44ffa9a210fc10f8d8085cf0ac4a6882e7089610fc0ab8f1e85cf0ac4a6883a71d8e10d40ab8ecc8563322429481e5074e03f41bc8d5f09c2137c27187b31cd23b8c16d84411d8e0e149608427261e3aa407c8023003a143430c851307ae3b0410f8d7526220b9c95782b10eb213fc13885911d211ece644803f0a520e9c08a80fd09c2137c22a83ab26463a2c1c292c1084e4c3c75c80f9003a143430c82cf0f660ac417382148f67533c3d94c89874e322471784551cb935e600e946a99133224a688e3e99130e9c21f8e2e874f0e9c282930f0a8235e21d3c3a7191211646bccd791eb611047914d7988a610ec7994c8989c2137c79f8426874f0e9ca688c891eb6113479c4c8988a6111c7a543a7874e111c21d8f1e874f3c8c21a8f3881fb03f427084e3254103f607e8dee854b0bc418840fd991238d407e8db901e20114736805f00ed03f61d3850d0ac214a415280fd05aa00fc12b817b1a633a7c0fe40fd89c2137c07c80fd085a35e21d3cd311bd20e9a0f5c7ad03d620cc1598585297d34c66988e6d26224f0471a8ded0a520b3c1348e6d00be09c47498dfb103236e26fdc03f049a01ec0fe878324c21eb411784fd1bfd37b62b08dec9bd334c46fd4d6985e20b0400e8f16874f138427183a69abf151c2a48de91dda055c6b4821f1abd37fe17382f11d5603ec1584dfb9cda017c78b4def843e35a26f6c14b06f937a62a385491bd237b477e4de98a8e15242b08433089a37a46bc4ded8a8e1524a688d79085e37ba6f4d4cd06f90e9e75583a71cc535e627084e31cea0e9c7744d6989c2138c6bc83a71ad1378ea668e749b7313842718db89b43086c10f8d689abf138427192c69ab30214121477d9ada0fa46ac437d9ada36841be83e91c31186e29e865a86fb35b46d08d5f037e35b46d0837d1bf637a21becde303ca37b41be8e1d0c3606fc7b4852906f61df43ed8dff1bee395e02183889bff35b41f38da086fb35b46d081bf06fa37ec72b85411bed0df66f6837c810f137c271808707ad37b62c4858b1bfe320c6f64e579bf637dc6f8c04d24b50df672b8de31ada36840df837d1bd30f9c6fb437d86fa357e1ee8dfe86fb07942948f6906fa010c1c487d31066188c6f887b11c1a12741e6807f1bda086c10f8de91e16357a30dc4e109be186c30e8e03299237c270ac3af07563b32704c1cf2491375678a849d1e5d351e6a38b4e9ab335641f28db49adb37541ed8d6c9b2f094476c4d6d837e35b46cb8dd5190637b47068e090b160954291803d1bf6385272bd4d11c053856370927e9b2f0a946ea8e4b1b2e0f647174d97a99a10dc71f4d6d9cae0a960df9397054a38640a5821f1b2d0a966b68dd519064e5c75081bf1c2a0a947b48e03043637a42c5807b0a52079410f8d5f00be4d341be9261106608bc31182691be20bc410753d3812a099a9a6ce0d0b1600ec294875f107a4f4ca4342a59c2a35b46ea81bf0706138426f92c11be20a94704c3d91bed0a967b4803b0a520ddc15283891bf738241d58dfa854b) (q (ReplayFast.packedGroup 6 0x3eba1e5c7f10795575e8af821d225a4d1484155d5a1fe41dc2209108aba7123423f89fcaba30b8c0ac55cf8ada5632ae6c54d2b9714dc2be55c9890233faa59d51b2966147aae3c80f0931571632995c49d371c5438686eb1d36571632585deab87193c27f54b393360d24464522384f20a5c17e8210a41b483410e821f21a9483687682192271478e7ba824f1ee147567c094b31f5545fe883824b22fd473690691d523c610cc8e6520da41a10c42249216a41b488c21e920caaf718d4abd55c1807e3e22a0bc58b04aa01eca0b809eab7756ec58e55bf86662632adcd5b9162a2e2c19e8c90ab7b1cd452d55bb992e0cf45c955b9ab720d241998b7eab732b241988b08ab1b1cccac6836eab6f50e4213559dab3a2b4c1988b0eab6b08a45ea55b3a98215ac52d55b18ad617eaad7d0bd087a42aa31bc7150e3618daad6c73706dd56ae33382eaab531cdc2fc55a7a97e4dee9bd85f6ab4b4fec9b055a3875a4152ad0c7352719567e37682e30321566eacd8b0d06622b42acec34906662e12acdc34906662e0a0b7d33f02de4c0aaccd599066a0d345865599996a0ccc5a55597846650baacac6b302ba131c2525593858a0b922e3c5ed2b26192c2e355938e2a1c343758e9b0c964bb2ac8d591066a0d34588559196a20ccc65c52498e62121492480fc8e4328ac54c471f8e421c7c2cc82472a9a02240e1558f88f2269aac6ce9d0d11562e54c835314cd55f61a3957c945728ac516834114fd562632582e4ab0f0ce419d8b22aad71cccab54bfb8192031c5fd4a2b866a0d34515543b9d3a50eaac2c5cb2af1560e25f8b1aab030744277557f874611e2abec33b1931171e2c985c70a3d55ee088842aaaf31c5438686eea85b0164a16550f8c86543aabbc1cf270d55d6aba8347069a289aabaca3d068a29daab9c39d00d955c61d691f2aadf0cec584556d8b163c5208ec11d031155ae3938ceaaad30ce464d556786723242ab2d0c9224a0b3c8d7554d811a5532960d2c1077d558e58e8c97068233aa655c3331955558642c80a48beb15ac39785f4aabf0cd4584555da88e340aaadc65b0dd1547ea8f8decaab318ac1605539aa7230e464c8339163d555e398873319cd55562608ce2aaa7033c0364c878cca199c6435551a3a23ff41d691ec9887312c62284bf1885553e1a98cf0aa9b1664123554b898a337aaa4c555073d07860f084f4aa7f1404a9f554799de2c7c1a08c98aa8b2c8c2608ce48d1b53e43465527865e0d141a38b12aa4b54942409526aa87120c59e5541891e121465e553f8a0617c2a9ec665182d54ee1a2834716a154e6a9c8af9066630a2a9cc345065e2c3aa9bd1dd244e0eac8fb55358ad64014a99d1f5075a4762a98c99d11960d144a5552f810602040e1552d8022004c06e51b980ca0e8a231c665071e46e4231552b8b32090a9edc2a327b554a604681c2aa4f11fc662552599b6123465e5523868225e2a90c3b91ef5547e31c8688a52b135494a8dc2aa3b3da4344509d8572427231bc64b0c6d546e47d88f90a3d546640187ccaa2b0e3ca8a84eeaa2f15342be5515a83a4f32a89c01f074554461008fbaaa1f2164344550d8a1a144c2f8550baa162b041998b5eaa170d141978ac482df05bc1215509a66e1a22a83c4d91dda1acc434c81510d1179e2f585e6aa0b0ae4194550395a60d345e455018e4e18f434354ff86a62b1aa76d4ed173a12045d254fd8ad60292a7dc47508e204dc1d154f9870a0e0423854f783320fd2a7ac9111226147a485c9091216147aa79c2d9224553c616990f4a9df1afc0b084a4976f53bc5e18483176d53be2478487176553b623f848d176d1bde88683ad220904ae064812a8d1b491423b46898d1a1bdc34454eb82d210aaa74c1690315539e06e81c2a9cb072c51654e38cce0294151885310ae065c3da82eca99f11dca678470a9c3022412154df9a32190c62547ff819604ae09587fea9bb19140cd47ff871e19a43ff54db869a2b42a6cc5710781134e26980a2a9af1cc427754d58046007406e413982720bea9cbcded1bde0ecc9ab5079825611826f6cded20f253548965357a72e4d5a2fac5f51ed21a32a6ac2d305b643e2383c3610cd21c1ca2354d39f520b447eb47ff8ffe0fd2a67c135085542c685490b107564312a65c1b305f5530e25c84b302da4bfaa60c73509dd52fe39a84e6a0f337b48414def9bde41e28dcc1a307e93f7e8dc8fdea92b0ee41d990fca8d71c8438f871b05f60c740e1545f8e6a3d14277542d8a960e62a01c17302d610aa8f8d1d5075647c28c2d19322fe0eac8c253f5891a18f434651f9a012477c1d691f8a7d700d40218fc2901304ac40446a78d4e511a9f3c7b505dd4e7e416880309de06649cf53e18d5a16029cbd4951f2e0b3c7ec4e9b8e2a1c3474d538b80ce0852887d12b1f560ee488350f3861e160283cd10f20f20b4c87953878e62214a9aec06b255d4d5ea4a8fac9fd73a743454e698cce39a27efcfff1fd63f7a9a6cff320160eac7f3533da15a37ec8685323885611e2600c01118014b1e96393231f3e0ea47d0532387620edc87e530f89261eea963cfa522020eb48854809871e4e2c23188090fd14b069f084ee806700cc7cf52a98d164a8e3f6885ca5430414160529b87660ee48df52958d7e4d5a947c023017d49fea1c842c90a7) (ReplayFast.packedGroup 6 0x588621b844f2429587e08f811b06d64d440e1816527bd556e2b78b76aa271b0caad5345aa264d1499e480983da09fa0ecc80903b2587c6af53f7a5de09fa918c56b2a3a56c2612d3f705f50766b10962b06d620240ec84dd09ea1c2c38684010322046c08f8c2529f204cc98792eb262e4d4441d943102d2059498a93df0a26141403583d724b609fc1f682610489309620588092c5610040c8962d18493c06280925a984b04840ec84f50e8a1c2ca2592f1031e48dc91a8c2502ca0c4408f81211e0207b410593de9e030bec9188ef71e0201b2b16c80902960642b15d6210816357cb14c40d0539589e03283a0984b0e041bf94f9184a518c4ef562582420642b11ccc7065e329a903d207244e127490a56219012587e0a78190ab631cbcad855e38baa1cbc2b585fb1096214440695e2ac3351440734c1b8ad6306ab0bd1d90876472ab0ac8112bc7200c2314e1f8a7a387c2e655d38c521092ae1c50d0af1547e2b5868aaa27570c8f053178a22544a62bcc5716c62e2c1a38ba698af30fc617834b189530fe1a18351198d309671a95d31fbd23e647c88fb0059202605e80b3081620246af829e901302f4059840b10122fe6184829e949315b45bb48098802053c05e88090926125c23d8a4917f22e945ce8b9b16c61cbc2b686430cca175460dd5e30bf52fe652480b9017a102c0598809092e1604249847b0156076426e829f05321d2cb0b83e907ce306c61f8c4103361754332872f0ada17ec5fc884a983758741b281f3183627644ed9301248650e40e18169084d306e0f9856d2256293612990ec949302e405e840b0166202424980ab03b2137462389d713aa2e8c92181f3053e58741b281c307ce05a40b184272601202620584970b02124c23d80bd016602ac0ec84dd053e0a643a5830908020fa41f396152c2e055c0a79317053e58741b282992c3e50c40e1830302d2058c2138c250de24b4c31c871504fe07fc4048a49183601d42b78a4c9837315c60d8bc698af01d42b88a4d9fc63fe421b90049493315c5248a4d18362942526c5d51499292660d8a4898af294c60dc1f3260129362b5872f2a3e3da42fd48098d62066c4048a73149a29ac5368a630e5e135c2ea87069013586460d8c57189e321c03a8571101158662b5868910c21e5c03a8222984b19649cb819b184a5862095c5d50255587eb0e83652862070c1818163057958760da818c984b577cb0e961b067e3092b0ec07514ed586e261863d265558665b68b7116d2130ca9a561786ca09cc13a96170a16144c2ce8723060619f2b0bc24502ce50c409f818cac2b55249dc839f1c460e8428580652862091413f4f2b96be3cac5b8561380c201da7f5cfeb06dd2a0e2e586f094df16542e64a4d8d8a1b1c5418a6f06220a0419b8a4cab671cbcad953fb8e6607449b0848f27f5021e04381beac2343cc14f560f8aa215f2accc5370a161654962857a90871cd442151f3a4420ecc8f94b4f866a2d3aab1d5992ac5583639a872b19dd582e26584bd1635582669f8d4d098e2d1ab03cd1319820d3459556058ade17daaf1cf690d05202e25e880aab9314d4af1556b8e6255aaaabc72f2aad4f362ee93cc884719cc211509d8d9642729dfc6c5277d4d762ae935c97b70d8c5ed4d03ab92344423e8d02ab7b56f4a60560387f23862ae6c5ff2b99572624595c8ac03088c3c887c8abff27e420b8a04a03709741298259203517c6046831d021a05d22a6c54d0be157e6953934b089610c486055f18a7e0e2aaf2c08f095a05d2acec0f52b39577680c825121a940ee81d95f8ab87485421f90d0a077092c12b903aab7756ecaee9086ab7710f422a907ca11741dc845821b215940be817901f0436413aacfd14f2206086c8ec559d8c0e17b27b7cf6f2b3a060410f95f2ab3b4ccc81a817b210652ce10c90928bdb17b4abc5165965612345a44fa79f4e57c410f821922c9155e2ab8210a6fb2c0c1998c708f4316443d08854a64f1cd49be85f88bdb172c2f69578a4472e2c6c08ba0a3c7095c8214fb79ffe3edc10d8fa4a2d7478c12a825b1f3517d62fa916b2256086480445f58bea3eac10d8fbc8beb087caf245ed881a1c6cae685ed2b8603cc2fa87150e1a567a2fac3090bda57342fa93272b7215c491194b3091e566eacd95baa9673ffc31bd1630432447a2fac5ed0e2a0a5c13a933f06560b7497445ed861211ec2c985a301e61c5438685cf0e3610342e282970bda17bc13a86ed0c72192c32782df05c618dc99f81912b8e0e14a5992ed264e17d4ace89b88c6f0e0470c839f003e119431b851e9ef33de41d58f7eabfb0ee41d691fa9ccb01fc73255fb886a111c90950bd889a111421990bc958b0c5456255f9a1ca094480f4ffb84ae092c8154f7584963dd27dcc44f086e3fea7d3cfb91f4e086c8025035a04a086481a55f5abea3dc4afbc2511f3557d67b9824d2bb13dce7b9821b1efd57ce812821d203157c6892821d21bd57be88b9081088244a2aebd15f0432575a911c557244557b6218911aabd711047fc55e98a6244b2af3d113043a436aaf2d0e1043a44aa9eacd5327aa395aaf1c52d0a4e44aaaf0c5290a5e14d48ef55dfabbe3e247c7843d1f2d577eaef8455087e3feaaefcfe708823f72aeec43f2235576e3e987b10799436688290d9043a3e7aaeccfcb0436))) (q (ReplayFast.packedGroup 6 0x3c0c1c38e0501f60b2c157809505350abe6e2825d00fa05ec05187630eea0462104ce41008610f478d949b1d5a0b3430e86390a5a168c1bb81c103ce1c641b3871106d61b7412c92910dd61e0c3c387ad107e3c1c7818e731d32162c18a82af106608245f14087810e595a813c4e1280d3d6e31782c4833309dc95741038a66523a075c27128d2040a072c0e5033203aa7aac72f0f921f2c42c88472c8a1a2a797c48f0e6a538a778cef108a6111c8914ef1a252113488e4edf835e06f40ac4a758d8e1cfc5548a749db70734064932f1ad93b4e2768827094d3b2636595049d871b1c9694ebd8b461baa753c5010a1a1972746c211041e142c7974e81a6f64d8a728c169277e2d6c1f1818e9c9701d47ff4e2b847e0224a944df38402031c2eb886f27a203a2157c61d062a0aba6d8c5d71b171cd452d96489ae31cd49e49648982315b411142ad855a368a5e7d0270496410a5b9c1ef04cd2d66169919d059e42ba5aac5272bd12026218844920b5027601d81fd290202723d0c5110a1215ea115c50b0a0615e2103c1ef101100165aa82c7040e0924715836706d600147468e6f04c2097c75e8edb1b6216242979287295a4eb43c586dd0eca3b7c6e782e31be5001600283151d4e08ac6dd8ede8457001418a8ea706d20d9ca4c8ec316aa1104728400596aa0d9c1b480051d4e526476182dd1b7637cc2208ede800b08ac5aa8207049238ac1b58365000a20f45ac803b006a36c414d8d7104ca03bc1718edb053a3b7c2c585f30f412d665aa82c7040e092471581fd105e14bca548edf29423b6a27ec6a30b0100165aa82c7040e092471587ad16b213e427e81fd000a0aca115cb55058e081c12481c10f0649843d68b5909fa0acc157800d040208aa5acc7ad24c22d541638207049247bc118829b001a0b8c6c582b296ab38ac0e0836706d20dac5aa8b5905922f3a5accb551c562dcc6d8803b05922d625b9c20704be52d25accb55040e0924715836706d60c547468e6f04c2097c75e8edb1b6216242979287295a4eb43c58341294d2d561b383691d4e51c4a4c93ff1d8611046f942079c562dcc725820716b237cc5aa8c111d4d2d560e08369059e2d5473bc20116b92d667158e4b040e2dcc0e0836706d24ffc7538b5504022d741688d9d1dbd2d561b4836b16a60a8c5aa420796e639dc75382071b625244a5a420786ca0da41038b7506d60b1c5b98e2b06ce2d64746948d04823b6c2c2852f066a4eb25acce771d4e0c545b942079cee3a9c1638b7305520a9c715836706d60d9418a8e8d25de5234a4882411d7a3b6c6d8858506f614bc943803b275a1e0c3c68335040e2d6273bcc111ca30b746f94c1186d20d9ca4c8ec31c56304421a8ec896e72dcc0e0836706d6392c73b4b7386d20d9c5b98e4b9c5609641258edb291a3a32706c297081e0a5257fc1c106ce0da457f4dcf807205ec0514d8b8c3a3b7a429c6a127311ffe2ee87fe8563123c3988571040202944298857032e4f9a0dfce4b0562185427181bf1b16137472841bf9c1a3d6c2998dcf0562086474085531de23b4c0df885b0fba1e3416b8d529de314ec9264e0d85620864740855324a106fe27084e307720eb40df81711de1373e12b82591b9e0fa47aa42b1837e087c10d8d8b0562052c70652a5ac924a94ad656a5898649d2b51c1d50162063a0b8c551073d05b60b8816cad43074c0ac569f8a821952793c4371e4d5a7612f94c4ad3305cc9e584292d315a6e0b996998da20ca2a52c55129495a5e74e8684ad2b142428d8654ad27150492d80170a3d5a4629c8654ad1f3b74a3b8d94ad1b0c3c14e416d82da00b2b45c1bb08f14f2e0b993caad131b24366851ead0f09c49ae567b89b6135cb3d5685889e3cdab41c03d2cea1fc41c452578c021c8a2d3c5892cee495c2d356818e8619bc357567f8092584ab3ecdeb0c8a4a1ab3dc7e30ea21fd43e983c900060e22b3ac4db09ae59d2b3cc01d25fd59de26d84d70b120f1a741c4db09b23a0ab3ac07d079159ce02b8392ace316241e6566f8baa132c421566d8cfe18f432c9220a92b1254b1f47a18dba14ac2d441e983d21e828bbc6470c9a179a84dc06b2cdd15de2bb85750a3d0b4e16982db05a2426a7e1d17722fa0ecc7e15053a09a414c1d5905e8def59b4a4a86f6a72f055c0a79396acdf15741d1566d9f523e7c1d58fa0acd719dc23b4def876237ba169d07705a643c2b34c50b0a0615fab33c62f057d537ea6e94deaccb3f4c7e883a91f9d598ea6e8a210c862572a6ec63d29b95986318862d0e45597e33987230c6211e2b2ec43921fd596e21e9116acb3113c22a9080acaf189c3128722a8770734399943b06dd1b8e35984c30dc54eee0e693baa6e7032c9b956558bba080443755a58e725692b29c7372b4b0744ad256518cda19ac28f5451839a5142b27c1cd01921cdc2ea936eac9b0c342c0564ba87a49c492e5451a8a203a2b24c73528911e8e2b6872f018e4aac3d18eccac8f1cbca2488291056216442386832c8b1c042fd56438c8e13fab20c46f00d20e92b1fc66f08ed58f62eb80c718d958ee026931aac73140428294fb299e10ac00e83a2ac6f0e7caa496358ab21c8ab19ce750af1544e28185132a25588ea319622ac634ba40c5562f8a7e496aab8d1d72ae2400ab16c4872bc558ae3a2849709e9) (q (ReplayFast.packedGroup 6 0x141c013851506fe197409094a1032246ec0db81670d421a443698723017a02cc2f2952b216645ec44183e904a6476a859c381070a539c1d591e7087e42caa73d211087e4322a6bc8f3070a3c0c25094d6a9c748248e8843d2439535e28c85070caa0e041c28e8700560dfc0e9813308e6535c995818d2cc6059cac954d78a32141c32a837f07020e140a6812125be598c8e2d1f7075a47728c7d12711e61284a5b85190a0e0dfc1c28a03142e463c4fb91c50caa284cb0d863d029e48728e2c3851e05463e1c08385082e479c1c7840313cd449e1c28489091a11fc5098ecf9e0627da479c60f1d9d23ae39e86ef0d8e009c28a82450de250641c083852b8e193c47586f3a31e1bcc89348eb91e623dc19788eaa3770dfc1c2920923a210fc8614ecf881e1284a0c873d0dde1b1c767848923761bc28c7c24b04b2463a441c907110623cc48181cf06f946ee010837f00320e041c280772aa21a94ae34ecf936e3b3c05e94a69d9f263428c85070a2a143c198890a894352dc28c85070a2a0dfc28783830942280c2618a170e7a16fc1f686ef0de202f4363890b131a04ec19889b6894352dc1bf8383099212f4505873d0b7e0fb43778095016602f420186c71146241c4f18989066226bc144892f04524f4209dc5190a0e0c3c184865a81c7102c1c1838511b2038c26484bd11ca520c46a40e388162364244837f07020e147678403119e038c90491ed2aa210fc1c790c311a204ec23940e39d9e102c46c840f10fe073c24484e910561db44128381070a038c8f3843f216605347f683b90c2a47d2071c403119e032446c81cf06fe0e041c1838507560eb41c780e311a2025474383ed117e18241b0921109424802767c40b11b2103c43f81cf091213a4412837f07020e0c1c291d1239246ec8e28ecf0942100c46744a191b213541c08383070a0e3c1f888d11d0e125445f88e12b8e1cc43338713106a12cc25088d4a96f05a49f954b586fe0e048ec8fe1295b0ecc8dd54a786fe0e0c1f653d198564f445ea526581b64992a50c1d302420632a47c2d721e952363188424a913074ca185481869a0abaa3fc2af2a4e5222a38c1d329d151a6362842aa86f50dc3d6c2d70f5950dea1b9087059a41d2a1bc2cb05b243eaa03c72309563592951d2a3077d0ac633382b0a7cf123c2b892c096b3023c1eb42d385a62d622cac5930b2a1c8a9e4d52f29cd427e29e86290cb93bc6863907f05a2427a65bcef120fd2d3eaa38b0f969e2c3c1a68cb6969f0ccc5a753ada202445421f907ea74718a42155107abc2572488385232209034e1b580d3011e070a997c35319393b563a08ed4a0c742bc22290aaa0af202482b843d20c54956121823f20b716741945043a15a11348f04f4788aa43127a0c31522893cd684182cb21f13cbe02083889e3740940be90829e0704cc337849508e93b66119827e86ef05741bb4eb1a516395a756c59704c6322274cd4c110521faca1b4e7d839e535a720c131271504e633d813896b32d648844e05891a48c26e2c56b1e5d360e11d86cf065935fe34884989ad70fdc84d4d65acc210aa5f1c50d0a0a15e257fc6150b012b6e1fb83a291e3150432e47ad85aa0b24851477589021a2a2d7c4cb1b0112de9d180e487d71994243951e879b094c2d7925525c90dde0e584c1259e209c25242098a06144c32e40fb835e06dc07d8e05031a08240bf8f34841308241bb8d7f03820dac1008ad886ef03ec70282d51c810abea3f95272b0e2c1a07dce411e6a03ec00283770a820d9c104836927fe3ab416487190e2206bc0db84f5055e19741e686290dc23c6c25b8f4107d60f7c6e2818f1e06060424e8af4855f03ec002836704120da49ff8ead05921c6438881af036e1bbc2e583eb055e063c47843cd8cba319c31484bd096e31821bbcf4706ce08241b493ff1d5a0b240e087190e220dac79a86df0dda307c1008bdc84130824756837705ba38121bbc2091d5a526c78d843b1e69082672083771e6a06bc1e68e99062a0d9c0db836b1c0a06340bf820886ef0ddc01a814b1b050dde79a81af0e2213d41e68e99062a0ddc12482c70e320d9c1718f470dda20bc36f8789196a1f04265835a879b0ddc1e6803b04be37121e6c36b06ce39bc7818775079a3d023bac26106ed1d8e03e8ed8879b0ddc12482c707990dde163836706d60abc1bb8e99291a39bca488f411e06371401d83cda96e3cd21bbc2af03820d9c1b4836b062a39f2157c25904963d04a468e9884132bfc56d40fb86ee0f3472082091d5a03ec7a082af0a7a010c29a838706d6371414d8eb11d320c541258d551e3618a4171865c879b39041048ead05920abc021853501f63d041c3836b0daa0ddc6e2829b1d6235ac74c8789062a092c3e08d5506b63c6c0bb810705c648ba1bbcf351c82082475682c9055e010c29a8719036e095c0fe843708a21e2c78d8e050eca51b46cb84b91ce63a62157cf47089e3cd2104d49b1e36082421e8f468413526c78d83671b4e0aba07dc36704123d1c07d8ead2936369c78d82af887e381207dce4101f63a64127852d00860b240fe8787107e35dc3708f3481f703ec0218e4081f70dac1b38e6f1e0608247a3852d01f635946e28e4100fa09742c482c9250e4eb43c1878b0f621d941e680a309360d04a368d551e3503ee1b583671cde) (ReplayFast.packedGroup 6 0x22564a58db907020e1474389cf1fea146401582c306262252463c9cf112b105caf9485b8a5a216a40ac5d70baa27bc09d89388eff0c3c071475b80fe1644aed45eda18e10fc90744a192ea3a1c4ff436186c20d8c48f40e381c62724a2f82e7124e20544d080cb0bba1dfc4db85ed118e072c4ce848909aa12841b18381070a057426084e9104a1ff49e6875b071e04944d3840f08f226ec33791c4902b101425045ed894217b4250881525ea25e240ac2e7124e032c2ee80e313921dfc4db84a1081e5ab44dd85a30b961cd447b822916de09b2400c4bd1dd11dfe20684a08ebb5a2c1ff44a185ce0a7407189c90b7e20541738927112a031c1b18381070a220ca53840b135e26dc20184d7039e12f44d0899d0942122446384e902ba20943fe875b28320fd4092838f2b1d128604a889501c627241738927004e145405e824311ee317c9e8822912f1116e23d95f883ab073c07340e381c620044db845b118e12fca9340e3900226dc39580e3112a073c276882503aa20044db8895039e0b9c493872b09aa12841b18385102a20d4201866112ca26844ce91e5138254543ae41d5900226dc071889505ce249ca1389ba81c7038c2d18801136e1cac26a84a105ce249c1b1837f070a075420789bb0bae1dfc202899d13421224273939f104a20e43fe896527221d744e041d588b602cc46340e388b6075407189baa3cb11ec23e94f9134d251e0e7942309d907562f98801136e116c46394b7135e12fc8f286d508b6231c0ea85070a2a0dfc1c180b307da1734a0d962512f20cec4a354d78bae4c9a8f2c2e7124e175cb5488949003535c22dc45b0626548a22dc801136e116c4d3882782665a9a22dc45b13821c9c40a82e7124e0d8c4b28385070625e49e59507135d12861c183850d6a1282400c81508b62704393896505ce249c1b18383070a13540e584cd100213ac412882d10725194250481585ce249c2eb85dd1376100c4d04801891226723bfc2e7124e031c06588950bdb10144d0445b87060e1422d93cb2a45116e22d89b7070a26bc2f6875d9e06269a2f6c4cd03961cac23e8eed104e13aa22dc40b137612444d385ed135e116c20688948bdb4fcc0d4962a88b7057426b81c705ce249c06385d70e520d8c1c08383070a3bb420b9507102e20543bf87a710020d0422d92d11ada47941aa875c85cf0b9c14385eca8bf220c4d745ed85ce10344db85ed118e132c0e5813b13420b9c20789bb0baa1cd4967899d1056211c4dd856f0bf517b6173828305ce0a1c1c083850bda3a1c4d3813b13420a2cb5689bb0baa168c20689b70e6a17e44ce88510ade12241c7880329ee517a2f6c2e7050e23dc06880210a0e009c28a837f0a1e0e0414582152d5e4bd412280f504fe26742be85ed0dee07cc4a356af937623dc283851506fe143c1c289c90b9a169407a85f51c6a1ab492791ccad5b02cca535551aaa206229b7c72f019217542b6936ead570be410a56a9839e4c9ab53c381070a124c23955f387060e144be93cb13a140d6af9821f2069598e4b78e8713ed59163308834ac37168c2fc55e991163a1c4504f698ada210a47fc73109ce123c44c42e785ce23fc1448f6894b7296c2734f6982763da44558e35114e22642b5889d070257841c788a11d72104aaf0c37f07020e148fa91bd086e47a27b4c13b0826078cb1548ff85ce3da447f55c9ab92284c39a8a1aab931cbc3988a0cab6717d43708fa6aaa3059c1625529a46a09fa7b4c2890276076420948ff85ce009c00c88ff050202fa4acc8bf1d0e234247fc28911fe529c28385150502173247fd4a70b4604ec0158021004e00642e585bf1ed2071c184895911fe243c06488f926f3581403a937892b3071c04d834f12b13dd67ba8f709ed3529c2e585bf0b4622cc46e830306121d0428c802b058254a436386ed0c721b1c09d88cf0e820dac9818327037209d439186610d262384397856d28863da4342552991760cdc461495992b231244a5496587020e14333866512ca3a1c4d342e785ce54a414288f6aa530b9c20589b707060dfc44a813b134254a44ce848907da02540138019049202fca5b89af097a551e0e784e910561db461555298b8616fc47b89c906aa038e071899caa4f52dc4d7551f84ba30aaa82c5190056141c1bf8019070a048c32d9344a38b270420cc48f2b6504a6094841908c123ce0ef962a892319bc24894f885cf04ec4d089bb0baa225406488f313921ca48e282e7136e5414636899ca38b471444a48f387060e144799483135d23ce893889511e6471603a899c91e726ec09d89a1019223cc4db91c5277a20143b880e92a0b071ca6bc1d9118d47164dd85070a1e0e144ce857d0ade401424e8ff8a24f008400c807691e7220c4d781cf01d21db441584bd26c5220e1c18385290504ee2f7813a894325e435993cb135d0b9e06481cf01d21db441582e727de26bca5b88c682770e041c180db07fd038e205802106fe00641c080e30942449c441829300ee5544283837f0a1e0e1409d830f029e15fc8dd932a9107449c25085190a0e23cc8c794d71106195424c94e891070dfc1c08385110653a4a8292df238a1ab4a5a843d075a479a8e2c37f07024712a82c021003201dc0a680b3032153a61bf838529c546ee1bf83852166472422090aa91071d0c0df94b70a32))))) (q (q (q (ReplayFast.packedGroup 6 0x227617380e3125e2ea406593a5120d069e2ea89c1104a212499a964911aa228cb0d96ac824b0d7c35f812509ae57248f286bb294e20d442481a68cc7105c83c41a7a3ca56c44e94125ab92270409281a7080a198c2ea85d7125612f443acf6105cd198eae486bb097a15b44e08a5a86fb20d441284e6834f1afc26b835f0d76202c25e94450cce069c41a882511fd069e2ea85d7113a04ec442412582c21afc1af81cf06fa1aec4e09649104a204c0e784d70daa12f476984a50836049443a81a70cce20d42ea85d713c204ec49641a7938259244158847104a073c1ba891b106a17e455686630b12159c94492a51ae20b9ca114125938259244188825039e0e041c288e1123620d43308479024a069c06380c91225246e2ea85d7122725a409d942291c32704b248825039e199c41a85d711c24a9417348e193825924414885929fa24a2455c309123521e619980e2902b0e041c286650cce445a35dc9db14261354adf88251226572450d88152bb61aec41a866113820e041c294b48d7756fc41588470eda20943fe89db142653a450384bd1226286c40a887906ea1acc35d86b7127204ec17389ef11c222acad48c2b1ada2ab412e85470a464a22470c93905ce53a450386bf132a146428385150a1e4bd44708349050653d249cd4e9140e1afc35d86b32b7e20ac42388250ffa4adc4ed8a131226286c40a95c9138224e451080e303a24934ad085232bd222ac20289ef280a0f345ea4a21927253a450386bf132a1acc51086b12b7e244c50d881513b6572450989c10a0e14543a095e911560a3497a816f11c2072cad08e6d1d7957a60e793ecabb70d741b182e7127156fe4ed8a1329d2281c25e89132b92551e4e084e6a9d353a4a5b88e0a9d3276c509888314420e141c193cb132a1ad41af891314362054ae484d513820e0499a8825106a1984a5ad5c712e9244e4ed8a131226220c51084c90a32141c32a8385070627041c084b3296a53a2489c40313de244c17389390bba0d8c503954714421acc4ed8a130e5612f44e085190a0e1954a7484d507020e1427395c72c8a2092489d547144256fc1a58912ab7f551c510837f0706170c1f680bd069a2382aa3c9db1426281c25e840313de27041bf83830b7e0fb420780952a8e22aaa5ac7132b8d27f633095c693b7102c28c850713b638d4adf8655144227f450394b711c2133c8ddc9c106fe0e041c2953729d246ec0a692df296a0ee41d695e093fb27f44ed55bf93b6220c50389fd880227f44f74fed9fc23fb41d5900493fb0e041c2882713fa0e3c20b91e7098a0764470558f8ae255da3aec38107060e1438987150eb954c64e086870d12199ca934db98a3200ac28a8db902dd370e3988dc289430e041c28665094135c60e78d70aa4f259c2b58970a8cb0e0c1c2883528ca1acc9cf49b787020e143328667136d548e0e79368aa2b54544eb929f12cd54564e08571255602944b855078612038aa7cc1b5294153dea53941b138247942b58d36a94f0e041c286650cce598aa2fc4d909ae27d24b4c381070a25a474389e0a88b0e041c295e881fb1cc44e08381070a1a1c07e84a18cce1282a11c381070a247c743892c92b30e041c286650cce25628adc9c112e9450605e8190a22f27d4743896c938311ec4e0847b28be249ca2291172846285a88bd44508f6517c493911711b24504015837f00320e144418a03082e13148e4915b0892048c3279212a84711eca2f8927288a445ca1188d8a8bf517c8a054818d8e1bb2a22c47d2283445c468847b228227dc6af81df09ea038c39f834d13fd456e1bf8385245a42ac8a5c4352391445e23d944528a6445c4fb94b713ea12f41878d8101c5445e23d9453296e520423e8a03082e0c1c010850f070a08548a5911722b6052c10c8ff6a29711ec1bf838508864c4c8a5814b04323f72a40c47b28a652dc1bf838508fa48b45018417214e111c8e45445a8be51140ec89f6a8ff10bc853545f88fe12044ed544bab7e2362159c6230565511624589fca8470d343bf541b86ba0d8c1738930a73f280c9e5898ca49b1cdc2fd51e58baa175c4f3813b1261471606485d518d9450624489cea24f23644aa898d03a604849a450dd860648ea6dcc30305812dbe4c293cb13e9272603e824d0b2208c24e0c381070a3a8a4ddc1b90e4526de4a08e87129d26be0789420934f415c82647af8c1e0a7a159c0ff062a0acc3d792e49343059c192441f89b2135c20f41e583ca14bc2c4944503f9267603b851c92f3471c21d90a892eb147407a91270a39259616b82d5218d23ee14780e291ef5204a3f489581ea1476283837f0a1e0e0428e924d1fbd1476283850f112a147447b924d0c6f18dc10f821d21b923de7db85070a1e493244ac2ff1296146401588fb112a259c16090f5054625f487a82cd1bfe23dc891489591f622541c29115070644444a58975065e259424e95f292eb141c28782e701c64d3c18290dd0afe087488f496592960db41a38f612a62277ca2589d291f722544a58965059223ea4b2c89512ca087c10c897505e2458a4bac5070a1e0c1c2bf48fb9296141c28781f3043e086447d91ab228215f4142934e92cb146401582c112ca086428e914092cb0b244a549278e8a4f3a47bc5190056141c00c865d2852048a44ac94b0a3200ac44a82c11b71) (ReplayFast.packedGroup 6 0xe048fb436186c2128607e81250a32141c28a850f0942038c1a3834d0696236448580bd224d128607e86bb294e506c393841b09b627041b682e712621774a3288572a010d8641386bb0c7a0d8218cc6bb0c7a0e041c28e8706320d8628c85070caa04941bf8381070a102c9098e352a6e231a18cc381070a3a1c24c40fd8632270407e84c91ec10c661b084a113821aec07e84c9063220a442c80e32a020bf44db436193821aec07e84c9063220a442c812506c2158c4b0436193821aec07e84c9063220a442c8563070a0e0c9e589c101fa13244b688750d761cc407e89c109920c64359915b105a139420d84db07020e141b0891f0bba27f441c44a193821aec07e84c90632209495b882910b2106c092851900560b1c1a382e709420b042b1891f12c20d4c45f93931341128607e83470606038a07ec4a10d7627041c28383024a26649e58a0b097a0c64414885901f9128635d863d13be176c20788af0942563a2edc9df13821aec1c28383024a26649e58a0b097a0c6441588470836287c2c6c5d52b61106e20d81250d760e0c1c2858d0bb62634a0d94a7142e100c9e58727141a274c50191e50ad6135c35992628bb716342ed813b0d76270449e8405080622bc50f89df0c8315ac6d845db93821aec26483191052216420d915b0d7627041c083852b8e1984a80458d8836049435d89c107060e144f9898113ce4f2c264831913c620a4412880d10b2204c2c689690cca118620b8461033e4db22c6c9c10ac7199ca80441b86ea14642838655024a1aec1c18385081610044f58e3513e626042b5863d2796481c4f143758802273218cc73109cd0c5e1c19204834f0e041c289851d0e25820b0c7130dd904960b081d9024905860b08317066a038a0b0c309062e069c19d88ba824b04940d3831711b20cd417388b701c6058419f88b282c30a3c14688dd284e21fa092c317296e049450184c302c10496a5b86bb062e146428381250caa0c4c01580270a2a18f4264833506320b9c162824723620c548c84161862e1aec31e86b50a32141c092865506fe0e04a538a0309ae058419d895506ea12949da841b141a100c4f3856307e2470421f8121216d158e39386b506be270441b88592a01106e31e872729ee274a1bad4a70e4e1ad41af85190a0e145428787ef10720cd48f280e3067e2834147890a86330e041c28e8728be1aec18b87270d6a146428381250caa0d7c1c1863d063227dca538a032d4a105c3f791fd23d620e41f891e513ce100c506431987020e147438319062e0cd419d9507129d0c6618b86bb10160cd419d950712a10c5e09281a711ca1af409281a711ca0c5c35d84a106be135439888691416058425e8319104a204c41a93c5094a0dd44f9813b0ac50dd620d858d097a0c64414885910f60dd41bf83810bba17542ed83f1127a287c1738331122e03f42e18641087a4a248df4869824a069ca5b88e48d7b076450b456390d224f218cc7312a8d0c5e1c183850d621afc95d8a0a834f146428381250caa0c4c1af86bb138200ac01385150682069c35e8a170e62072c27588250ac60ccc173824710f20b141bf838506320c5c8b79175087a45c243cc341024a0ccc071833905fa25722b1c73109aa12841af883510d2158c49e48698bba175c4f98403143d1af635d8125068221e435e872f10d121e61c183850d621afc2598a0a8d7b04941a086bd080227ca35ec12506821af4434c40b143d1af609283410d7a103445746bd89b61aec092834109420d7c2ea88391006032441389ff2722277a0d3c4a113820e041c18385098a132c5058a1727e612cc200840b03661c4c35889f3143e11e426d85d50e5e27fc41c961513bd04964418125034e1af435d887908161314413889d0d7e135c1af89d7139e1cbc2ea866510d249d244ec125034e21e420584c51c6a146428391bb11c2196a43cc6bd024a1aec2058e3510f2076446e88cb11a215ac1c795e090f3209c09246bd824a1af4200887783b2233a35ec1a7024a1aec4e0837f07020e0c1c286bd098a102c4f58e35139a15aca9a8e5d23b2053485946bd880204922b3c41713c1069e35d81a7140a04942008e3513a2278c2b595e1071e209c4fa41a78816049635d89c1024a069c50187310ace241c14888a3039e13bc41887cf26c223ea2b3c7310806278c2b3840f1145159e4e09449104a4adc19882e72b6a24ba1becffb2bb9069e09285bf034e0df407141a7834e0c4c1b689d3231e512a0d3c5bf06fe0e0c25e81a707da02f41be88eb22b50df64e08381070a4b4c38994b4834f12f435d873108061afc26b835f1382069c4ac88cf1ec20b9c45b85dd06f9069e0d3856386660b9a0d3c6bb0672202c201887911561aec398835f1382069c4b485dd252a0c244db41a793821cc41af8667252a1774184894c824b1aec4e08381070a57240928a0d140a202c25e89f91d0e25c42738829104a20ac3db8859256e211c0d382e72a2a24d20d3c66713821a1c19886391506243a092d5c90daa0d7c35d89c106ea049443b8a03102a13540d389e30276101449788a30bae073cb248d711b622094ad085630ace20d435c86bd2511069e26a881506be17540d392b7106a1ac435c86bd113923861999506913b175443b86d5113a2704ac0882b108e07441ba95a10bf60cc42b185672511)) (q (ReplayFast.packedGroup 6 0x3dcc7b845e98bd20b92348c94512b60cd44a1464181b617bc10345ed8d22239c320892506620d2c49085ed12751a4634888b50c82249435d893b0bda0ccc49046bb8c82249435d86918d221af605e85c316e51aee1a688b48d231904492869112760d3419a88b5124207c40f789a08d6b146c284962b0cb51a460f78691016a1a762e582668d23190414e4663817a099a320c6630c82248428d81f10a120c2448c833711ce0a3c499830f060624dc3d0891d0ada0a8c32d91b48cc7198c18489188cc70c3c32189368af718542bd4641861207c40f789a1116a246499f8353127500ae0b9802a8bdb07c40f7933e8bd3142428d96950bb70c3432e45778bd209fa2b3c30f061219622b1c73328a1147639880a48a330ca4192859d1ab114562ea80208a1f09c414b45078d221a7439144a19a262cac2638d0689230b6c426803f1d3d118e38d870d0d5d10be336855e88374d2c953845b0bd910460d6961c8813012403b4385a4760ca21c1c0190d961b3c2bb4381911a01d44bd437f90fa01d44644375915a01d44ee432d889210cc8e442e7888a110c21791ce8517131426784cb1a8504ee1a08c3c81c7072c0e481c7152500ae0f881ef0da20cb2013c1c9038e2242010c7371495006601589c112ea00640138497061a255200cc01900420d0c0714019938225d40138497138225d428c85070a2a143c015890b02ae04ec00c85f30a0e143c2be802706fe0e1414186a5029e4d3caeb95de827700642f98027082604ecb46402b8ac60e0a010c30f004d00661ba802b0942008420d850f042a009c4e0837f00320e041738463051601dc2b3851c8517102414584110922158c4b744918bb6080424845db8ac624c2248c5631262009c1c289e726e61e943db94471d9d118e01389671132102414589cd1252032c2ee820104de1e9495b87b70f8e511c41189cf0922274a173c0e305ce0a4c44c42e781c60b9c010850f042a009c4e0837f00320e04149888b00ee221428e82010d5a3ed47dd83ab1f650dd60158027114e1dfc07a80271382147424b8563141900ae06f84a10042106c01389c1003201dc28e802b12ce1a94356837501c60c2c231894086eb009c2b1849712dd00ae250841b0bb6270400c802101be01dc28e850f042a009c28c802b0d4a0dd417380e312520c2c10082c112963efc7cc82d11f610dd64e080190042037c03b851d004e0dd424b89d28bb7270400c802101be01dc28e84a10836143c10a802706fe0e042b3c6a50d5a4d342ed85671fde3ed410d8fa08bb7270428e80270d5a0dfc7f18fb304363e7a2b3c4a1070a0eac21e8ff88ac72704ad244a18042106c2878215004e2704037851d06fe0e1435286ad029e575a231c37f07021bdc16b934c88370c1c01343f18cd2198a1c1c77f004d0dd644c81cd13821ce42778361105627343b6813b0fa224a21b0c0c91e210c5e8b591d4834f1c5437641258772460a07ec6432875009e1b0802701fa232c092840f13ad049620289cd0baa1aec18b89d3024a57cc2628f6881fb009c1b0831701fa236435d85190a0e1454287840f2b9228348f2856b034e242c2fd86bb062e529c4e0884b10b21a0c1a4864301c60c244aa41a7862e479435d89c107020e14146897501c612649268e87109655844b740fd86ea0c5c1c083852b8e03f41c185cb034e0fc414383091b710fc61c08385062e1264743870b01fa16fc35d87310d8e2704071958110522164a9886390dd90e0e0d3831707020e141ba95c70e16502c07e4375938222520d3c40501fa220c18b81250d7627044c688c3131225f44c08dc31052209440688590ffa069c2078990834f049418b898d0d761cc44e085d529fa118c0d34361804e0c5c07e81250d7627041c193bf080a4bd4b56840f131a26244be89911302168cae484bd297e15ac2ea8f44804f0c5c4e080210032009c24c899c863303249dd402787020e1409984790e261c2c07e940907020e1409984790e361c2c18b8383082604ec3ae83ff036a009c18b81250d7627044c6897d1322223c3208922804f0c5c209813b01fa009c28a92f30dde172c1214317904e0c5c18c80fd11061aec1c2840106ea102c43b89e313d638d4262856b24210c6618b80fd110610042b389e2862f03f44418317081a102caff8e350632076435d856b024a0dfc1c095e12a0a0e3c18485db1142234407184c52c9e01bca9a4319824a231a18bc31701fa04940158021004e00641c2840d2be622644be81d927d202fc46588f9098a026c82c431781fa049435d802700320c5c1c785db130a4fa4206840b1206228453a8e3513f2234405f856b098a026c8324317870a0e048f380fd11061aec20581d91c6a47a42b58a05098a237207ec1250d760e041c18385083603f418b8999142e4f2c505831913fe105c2058a1f1c6a277c2b5838f23d10c6618b80fd104e285a18bc12506c2133c35e831709420d8426781d911a90c5e35d841b09b61c9c35989c10a32141c32a863d0942130c7ab86d70dc621942b1831707e220d4333921d06321ad236bc0fd024a0e0c1c2836109864e7c1b084c30dae133c35d863d0e4e106c26d85190a0e195409289c1081638d4af986bd102a28142ea856b1ec634da35ec383070a4f2ca5b88c28d6b1aec1c18385081638d4a9392068bb70e0c1c28b6e8ac7) (q (ReplayFast.packedGroup 6 0x27c03e91348c3f07bc1a688f504ce00ac4d584c706a607a40f8832502ce081c1498201062607b489b90df206601ec01d861f0f061e2c9308765139247bc97085d9102e1e9c437809e8c3f07b486f8d5307ca453a2f6c8f504ca060e0f69166804f00ac00f834d1356131c47a835303de168c1338361004e060a1b0c1ed03de44da0c1c1ed21be162c00f88f503de168c133809503e207b429791430056007c4d5894503e207bc192815b064e1ac41898317094a206c3bd8183022a17a218bc62317be3552149c963069a22f2013c0b5004d007e00f828d062e07a41b0801f051a142428b82930b9a08040f781ed06fa03bc18786410f4217d4129920c86c3007c14681f103de0d844d08207117a25cc1aa88ec86c3007c14683030d2223b2103c1f103da07bc19383250e26532a00fc01f051e188400f828f040e07c40f7830912ae0cec1a9898f1342236a103c657003e0d84103861f0bd91e9605e88268c3f07a42eb872b03da031c0e793ed27de51343d28095264a039c2d1876f2b66214430f47a583d2031c0f782670b462f6c3d28827060622f2413c1d718b11e96181896a8ebb168c9e94657803e0a3c18783090606142428d86570eba15ee2bd88868ebb07c40a594368af707a44ab857b0335007e0f48269003e0a62348c973067e257a320c1ed03de3e641258fae86eb2684471431783d2146c0f8850903da245418783091222195c47483030c7e23b410091490592438a00fc51b0a12145c2888375062e17b400f80752a35007e1ba831703e200940f78017003e02fc4d0833f0701007e00b801f00ee1424288830f0afe1b5a2f6c3090bd90c5e1b0820706ea1cac00b801f00ee00943488641017e183c18b469183d2146c28485170a222204a8d80c7039e03a43b6882b2892123c18794f48c8307c40f789a1067e0d444a1888d03d2073c9209247289a261c1bfc16929410dd600b801f00ee07a41b0820703e207bc456891506ea073c9208769256e0dfc4d0899704522f5420189f086ff2454456802503de005c320436183d209a41b0837e8c8302fc471809b1ee90d861b0828f0c4328740f481f103da1b8c31089dd06ea15bc7dd8fa91fae0804164897305fa256a310c5090a2215f21bfc40b05310d860f4802503da07bc00b836106fe02fc310835506a20df445c820105fa22f2310c36106fe22c41a9830911d10dfe1b081f103de268418487a486c30c3c1848361051e07a42f6837f0336255c181857b8f4624fa1bfc35303b20dfa1b0c28f03d2146c0f8850903de0c0c18783090f42195c2f680c70c420cec1a99437029615ec4d083608c4307a40cd8957127e15b41008ecd26b2088a2f6c1f103de221c19d8353111a268443e436183d207b446d88df06c222f22bdc1e903da263c4c9895f06c315b4a884207942a081c1afc30912a5081e0f881ef06760d4c4c589a111ad07a60f488270bda1d744c5820713660cc419a83331212285444188d6840f17b4143862083d317b40f480d10506081c143875d06be23d44bb87d1066e56744a2435f86be0cc41a58343132e56744a1435f91de0cd419789152b3a23a20f4c361061e1a44ad285ed0eba0d8434884d50c8222444cf8977039e03241af857b13721cd4b2485d5104a20ac9c687fd0eda211ca8f81e88af717b43ae89770c1e0a1447a87d1066e251432786f086c31a442f6864103da07bc310857b113222444cf89bf039e1cc473e882b0eda211c44d828511ea0d844478c2a91374dfc4dc48998d22569244bc8310f9e4d822bdc5090a2215ea44ac56d0bf51b5e0f681ef0dad1a4631086908daf1b5cafa888f84a24832432c865111e23bc1a788c0911f0cdc19c88b090cb23a44a1833d11711e963d288e912860cfc4ad47a58f4a0cec1a888ee8f4b245419b89968d23225434885ed0eba12244a4832f12f51a4644a888f058e17b43ae88650f4a263c348833311b521960f681ef0bca0a1413f94f910c92256244899a911f17b432088270be6104a348c5ed0eba02f444196250d21222e0999494910b0c3c3d046218bda190441382890825187e2b085fa83d303a40f881ed03de17546b69443277a4ecc2fd83790ac2148c2b2821d241a435c0f4861f0c4220d2441c1ed03de561405e952890ff0324a28487b91ae0ccc4c5487991222234199887c90ef21dc50084c511ad21de26584bd11a521d619a88ee904f10340ec882690d3102c14f48278bda209c1408869110221f43ae833d111921a62f6882705021b8c20585090a2215f443a8017004a02fc32081f103de21a447e890d1162032436b856f00ea071c7eb8fcb1f524de4164886290d31424288857d0dc607b40f7886906fe57d243ac017004a02fc28d85090a2e144444b88c92a3621a604d86d690cb1d7441b88f5118a0cf44bb4837906e22c419988ee906f0cc41a488c0862f07bc18b48278bda19042058865124e4c5c75c8837104e11fc24689fa90cb190498b847b09e658ac75c8837904e20dc4f688a91432556c4df48378ae220dc45289e9137201d42b1c0c90ac520de7aa88371136267c41cc1cd2b5920deaf1889f16ee2692413c9cb112e27544cd8a4913b12056632885c8fa323d44e2833f12ed1e9648689b90662263a3bfc56d00411d760f881ef064a0c9c0da8715040d1b8e00f801700ed1b5e0f686bba06a) (ReplayFast.packedGroup 6 0x9e0f881ef000e4cfc0f481ed004e0d7c4468297114a0dd40158339110e0bf41878889115208042b68f4122710e06014801702450dd60f4835f04d2221414e435f881a007a14bc40b003d0a4e39f8b5a852307a4134829c804f009c015c02b003d009e0f4800703e207bc99f830910ca0a3c013833912ae0c0c1ba830f03071e8c0cd4027800e07c40f7933f0612009c181895e804f001c0f881ef267e250c0f4802903da005c1008123022e41c41649088803f07c40f78007267e009c1af8183004e007c0f881ef000e4cfc4c788db067212a20c1c02703060a340f781e90bae0a4413380950526364443e88430ada0c3c45442938306009c003829717510a462538182804f009c46281f103de001c99f81831366007c4dc81e90b96099c04a80b510f2132c6c84027830607bc003869d03e207bc003933f10f6007c0c181e905220ccc4c785d7016a009a148c0f303e207bc003933f03d2007c46d85d7030621ec013c879004e4d8200fc293030607c40f78007267e0a3c2e0829104ce21e404a801f10f607a441187cd0ede3bf200fc18303de001c2e08267051e17cc1498249003e07c499f86d503d207b44d988c512ee0c5419c8201228e435c2d6883d108a1ec43c68d53227a0f8489f91430982528a149c18303e207bc003933f07020a4c1478963118a25dc19c82ff12890a4e0c1829303e207bc003933f0606257c1848374870307bc00381f1267e0e0446088bd065e0bfc45c438183de001c0f8933f06660e02254c30912ad129e2e58006852f1b1443b4183830607c40f78007267e219441b830911e9081e18188ec8307007c0f881ef000e4cfc0f48229040d007e14b801f051e060a00fc29703e207bc003933f0306007c1afc98b11ae0ce41af401f852e07c40f78007267e07a414684a7131e22342eb873525a24adc424961b003d129e0f481f103da07bc1878309060615ec1ba8201054644c21bac8bd067224fa00fc297051a07bc133801f000e07b428883dd07ce1bc43718375249e48321bac0070daa07c40f78fcd1f363f047e393eb059236a214bc375052e26cc149800703d207bc14885c11122099c04a93d10806267a14bc375052e07c40f78007267e07a419988d7094e0a442e0887904ce02549e884031199129e1ba82938526001a1bac01f03e207bc003933f106e23d214bc01f03e207bc003933f11de262c0f881ef000e4cfc14b897703d209a414e81f103de001c99f81e9111a031c46081cb0b82099c04a837504d608041c0c95f068a0bfc4a1437583d2223406387a90ede0e040704297800e0a44149c5cb052d007e0f881ef000e4cfc124801f040f081c41b8976840f09240c1c1f103de001c99f8182803f09240f881ef000e4cfc00f833d118a060e184886482b707bc8f190ee803f09240f881ef000e4cfc41b400782b6001c124801f03e207bc1a583550fa22684462415b800e007c0f881ef138a0cc41a48375132d009e3e588470f9a1dbc0f481ef2b521d7477e4007800e007c01381771d55009e149801f040e271448a88e30522009c0c1815b143a168c5048a1503a207a42eb84bd264d081e1498007003e07c475584a70306056c14880270b46081c4bb833b128a04842f44207866a261c4c584bf040d0a5e0f48269004e0a5a149c00703d209a400f829505260a72253c87511e90d8609882fa85271af4755420783a207a4a6b898e830705a4b51415b803e00ae20581e904d258a2013c1e904d207bc13380b50539001e00f81e903e207bc0158327064a081c358815b02ce009c4e289731412238c0e48201000e060c14984a6830707a440b881b0f4e1f3c9b993612b5a27c450a84071439001e0f48027040e25cc100801f03e207bc192816711c600ac50481ed000e0a4c86f818306260d8429783cd8b220f32149c1e904d2130450a807f881a102c14e4007804e2454103897303e207bc192816711c609940f4820103da001c8158181226d001e013801f138a07c40f7832502ce238c1a2895b122a0c4c103897304ca0f0c0f4820103da4b942c8807f0f3e1d940038293095240b481c84fb05c6403a254c5ed12290a4e0f6901921c605ec1719070800f0c4c97292610f061e743ac879f0eca009c00f81f1122a081c4b98265078607a410081ed0526435c80c80070c410a4e0f881ed105e001c01d902c804f07c40f7832502ce081c00f81e90526080401388c5116212a42ec826503e207bc1928167003e23141a388b900561a440f881ed03de450c89b90df0306162c03f86dd09f645a417190908bb30d1c0f488b1040209941ee802b0626146c0f8802903da07bc8ab90db226a44fc297858b062e10ac8aa44a9803e07c40f7832502ce081c149802703d200ac458820102b60c9c358831304ce0f6c4628347117207c40f681ef09524064816902b206219042c8807f0f3a498427d87590f06403c1719039000e20ba254c8c5068e07a446981f103da07bc30f865700761dec89a913f00f647bc27c85d91aaa0274254886f0f56206a3bdc1ed03de4b9489b86918986234a32bc1ed03de435497290da8c3f234c0f6879f0eca187c26190de8c3f22c42f6c03b0c41009e0f4801f03e207bc1928167040e0a4c100802b069a26ac26380270bda187a320c1ed03de40ac97290308c4307a413481ed03de170c14e80df2866)))) (q (q (ReplayFast.packedGroup 6 0x189431388988f4f570c32a418d831a1e9a2aac18d0aa9160e0c685828b7b06342de4507831a141a460c18d2ccd034e0c680d2917f06349e44595831a165245ec18d280d22ee0c68d6491730634a4448b7831a4b2a45ac18d1c5522ce0c68f5a91630634adb48af831a597a456c18d1bc522ae0c696328bf306342fc48a9831a54ba453c18d2cc122960c6965691470634b1b48a1831a4e2244fc18d2b3122760c68e929137063473a4899831a4b8a448c18d1e1518be0c6862e911f0634a18488d831a50e202ec18d00b922260c6928090e706344394887831a4c32442c18d258913ee0c684fa910706349374881831a4a722d8c18d0b6121f60c6926c894f06342534101831a0402391c18d0e45070e0c681c290f70634b30927e90f3122c7b04875831a1e9c1d14867831a07b437286e70b6e4c341f0481b8c2a593204ec17b04ae02723efd2870076525a38bc50d0a0a15f2387c48b09023152306c27104cd138e286865a89c31b7478a41bf804609120c6c18d037d137e61a8c37097e30f226ec81b099a12fc57a449d849e35da18bc315062d0f7e64283d6870b09c412f8298837328f451a84bf146d06c63068b30831b1c5c26e870f0dde0e14a68818d03620e14a68818d08a2110c701814f1e3d06361f2843b086e06e426e85cb031a137c760849d1c5e0f7c1f48db487bf095c0c08ace837313742e58385031a1c5c0dc8c8307c60f7c1958e911bee36d46d3825103022b1475443858e1e1c5c26e83850dd113760c684dd09be0a2c27084bd09862d2a270c4df09ba0a2c5a284c916810e162718385299a138422987de89c3387422884e089c710e421b84e187ca3b8a1c2cf33089e06c61f28ec6831b06c40dc84df031e02f443a8385031a075626484bd177d06360dc81b1031e063443a838517620254a2c84df09c6132425e847d1a4e21dc0e780c909c2219c0ea84ee90cf1cc439c8d4906163392270c4df18c20d0c672814f0ace219a0eac82b0eda07521c2c1b90362063c05e887b070a137427084df1766105c5dc438590ea21ec43c81b1037206341a8834b067e130c38b84dd0372137c62e8cdf195e0bf484e838490f721d40d881b9031a53340c780bd09ba21ec1ee83e91baa1b845e282591c7d21ee26e84df1772350c1a886df18ba0b8c799487989ba138426f8d3b082e350a43bc4c9156121d60d881b9031e1c5c3878aa890cf391416b8f4a90cb4aa41de48379036319a417c48b2669194617d82ff05851836aaf8b148b7b183492b45b58b6a16f41f046498ca219241f04827a6ba3a2a3adc75b1cad1af6a6282c4826b1af409a8472904705cc36894c506521e7494b93ca90372bdc2638c5c902f430c91690aa8fff031c36b47e5875241523e8c49f02b1197629c865c8f57310423e8c448f5314dc2e647a780d238523d0c1730da2515c21483288b07160c0c5479d8122167c121477b82ce1d623aec403053d1d660e9818c8e0f0a04a0940af81b200b2053c1d30366062405380af093d1b8e0ae81cb1da51b5e0e7936a8d7f14e431486a305c6196a35ec4711d1619cc16046b5a5de0a1473743958fca0e52288c5110aa61544036802c8d3b1b14375469197a230bc6188c130ffe30ca2e3c5530af915562aa9634803300642e3465780325a4a320c0192d1105b600c816c8c43006457d461f803259422fcc0192c3d17b600c91768bd30064ae245e780323a6a2efc0190bcd176600c94548b8300649ef459180324bb22c1c019274115ee00c92ac8a3f00649aa451b8032177a28bc01910cd13ee00c92c8832700640c944a980324ac2253c01924cd127e00c924287d70064922402d803200b21f0c0190a3d0e062b5945c86fb15b47aa4375a41a57647cd4363836e26ea196c44506590d7e333958e85d30db447b40878382021a151c72f07d50a5e0e892a4852b1ce4ac041038076040a148c53516a908a63359642840f1ce4b06415b803209a40f49350823b136438340cb8e4e4fd2015c6291e4500a622695fa804b0cbcac3401f82c6047200bc7330149001e103829102b607c40f78007267e23bc00f802b28b205a448286bf081a242439a84d5016648dc0f485d706c6146c0148509004a145c288840511fa4c5c1eb951b0196005c2d185f90b062144330880327224c8c48040178a12005c92d83ec82b70a540f482290056007c0f681ef0166406c1be815b07ca40ec14b825701ea08647ba4297803e51640b4851b005207bc87584370856439a14ac1e90522175c015801f03e207bc003933f06c607b4059840d28b2406c1be898b02d2101426a8735130e25fc4bd85f9019621444248803256e50149c88bd51306092c1288139203a408c4af849f05d2160a148c02b01e6081c01585090a2203d4207890d0afa1b5a103c01f005602c400381ef0d3900ae14a800700560a3c14881e903da07bc187820704020a5c11490d504b216fc89d429783d2080428d81f10a1207b418488e90546435c16b865b2291081e103833706120c0c49f429185220a5601581e904d20a5435e801e8523001c01581f103de4cfc0f481ed051e0c2418188ef1286257c10081f321aa094c2df90e0805707a400f8269000e0a440eb874128260a62013c30f0335007e0f881ef000e4cfc01388c1003e00ac1c088b9286e22e419788c503c61ad2015c3090055) (q (ReplayFast.packedGroup 6 0x30dc19c8c969a6f36841a28c26961b2c746d08b0c9a4f0adc1924caf8e4e18fc34249819302344a650d56903352cde57393cd166d3216244848b198904ee09d8c20804b00949974c839906123ca9d8b2099072c9c2428b2e98e739bc764931e98cb0ccc65345a18a36168262cc69d02e9315604682468eeb19943ba411d997a2f946398cbb0e56177408e496ba65625ac9a388c897bf13942448d02911b2bc4617834d189516ee44688ba8a3f16ec39e851f0952409a5edc51b0e452dce5b98b8a92cf259c3914a4d94b629325eacb891e55296e52d94ff17312f3e39e86ee94eb29d45c94bbf8dee0b544a84bb3974256945c54bb18c520b924c2c16913092ea62668bca96e72b241a28b6296df07241b74b558e62190ca84882e968b0d045be4b43914a31a2589cb13174212345e14b138912122c5d24afb95aa0d345e54acf866639aa4dfc6c7137d2b16ad28bc294eb536c5e246378c6e3eda4c2c1b706c6059c4c24a6f974e0d345644a5b868e0d1456b4a4d96c22dc41a68ac0949719ec24c4a4983fe0844443c1c1110d28867118a209103142c289867d110128869ae944f073d07961bd81e4943f1d0c30286970705209e4138138943b130c5dc4a1ba04609448754a1984ae092c81f4a17936e2bbc1a58afc942b0cf45774a13abea48341289034941b0b94505c42908352826190810d0589281e198834915d92816195816b121e0c9a156c2ad0535280e501903d04964082501c25104ae43a24ffc53d13f527f6aa882e493f7229432a49f9915e59ac1f04673808240322dac6770abd0fae1f5868d2cd619cc2da49f7a266086c8be49f586ce070a4f9c4952a9127c612c8a4c93d727ac7d549ef80962272476cfa70943128447684cb166127b625e8b449393272487049db84b2276a4f5c24b1f9927a612c82531f35279eaf38fa293c72f3c128825721dd23e647c902093c31404286865493bf092c8c649dd90ae1a124edc25321a92726125913a8483167412049c5938a2724583833f164527662ce872291ef23dc89049d7a6c2147674e851c91471d0c357871d114526261b3831d1311275612d911e88db063423681c291471d0c3579681114512be09883690cf63a1c4578723021e12ba451c7131145274e09c909b1d152746800921f043e4482257c1b308f212bc21549cf8bea096412e90351ee1273637b893904b625c24e5c32306c52726198834b162527161a48355067a32724e0c06d0c4126ee4dd8cc7067e32424dfc73d0dd526ee1a58331194d26e6452862f05c926de1a1834f06a22c8a4d9c3b7076237a24d5c04f2c5d26962298fe08b4316841f0499f811a09124cec72f0d15266e39887271a992666452865a932f255486649959a8e133425f8b4293270d9c3918969910225a24c8c71d037a11da4c7c61f0d5d26368f8921e93171334ac149898386261e084890e930b16543694983914e4bfa4c0cca1067631124bfc09b15f125f60c683a492f723541074977929e1c8a4b8c9711ef20ee4ad149758a1a4bfa4b9c887042925c6824904f07663dda09ad297026925be2288455225125b622888c892d7232422a932a92d31b2c1f04967a04e19dc1f048f59de223d4a78912292c7144c12247e58fca41241d7904e8fcb0ed43f2496192c243f41d7910492c30ed41d4910c90ef12f443b495f83ba22724aec8a712b7223497f495996a213245a4495788aa114c8e849558896113422391dc92a715541d1495192a242b47ca83ad216925464a883b907563e2a4a8cf89076642924a7c6790cea0f824a6c2450a260b124a5c72f0e62343a4a4c6930d3e1c8a4a2d11f22020eac88549439f4a447c1dc91009283440483f8451223924fe317923a927b1a6435587229277022406e4939a3f24a6c7f283ab1fe104967e18939024a3f1249cc3ab075a3f2a49bc09b162924d682f9521209924ce53f833f153124c62af84a8925f021428c823e925b020c05f492b8ab65aaa492c9250b9924a639d86ea923b24a448e8b1492530d2c1a48b30924f074c41d49258c3e13ea491c49f1171248637388a4923f22941f0491d86aa331a236c46d07411bf60a881411151054e0a881410385050e0a181530385117e31081c288bb20a4412880d1026117422f86fd033e129248dc23b0b41246632084b291f723eca4c49178a5e14cc8694915807650f23efc25b0fbd244e33794fa8e1f1c3c0cd46a78cce1a9a488c31d04cd243e31782c0921b319c1a68c36896312c4485c59b07ad2426257836291cf239c51f490786460912482d60106dd240e191824692031b140ba48ff881623cc2c0438386ce0e0c39148fd80fa1f7a47dd3a9299123e612c88f784ae4182049c16d07aa024a47acef105b60b3c8d648ef976e2e945ce8485174123b626684bf165123ae0b5802c91d319fca6e848b09924872473cb6b16ba0d7c5b146a784021a9a472c3690262070a471d4c52af5238639881cf00ea4f9a068c1db01a2070a46fc60911bb14dcb0748db8e7e13d246cc59111af056c13f479d84e21e7246ac06700c6070a469c1110c6a3aca468c61501ea5842467c6a50a02196a466c89d119706140e148c99192232c860844f214d232e21b8439215d2326ad790cc918f02340e148c583ae4d2228bc5370a2e29ba461c53d0e9e082431286270b7a17323d3c6550f4e) (ReplayFast.packedGroup 6 0x55c0a085cb04920d941b9830f0ace32dc03096032c260054487943712dd445e21c91c691c7238ca4c4cb7800e09242e585c90b7219642fe8a0b0e1e32da505ca0b286d429e2aa83e0976355ec5d8842a950f2be46358341185124065438333147516ae85385aa8037084444386c703fe0704108820f12f6221c00d801d1201442e201839ea2034d34afe91c107664782483c08d120d06fe2ce831f037e22ca87ed3fd00d9022e04585c094eb29d487e8ceb06aa2c7287ec34b06922d2a878ce0d0c0e09fa4e0c9c1031d43be2658ac8a1d72b1cad28ad090eb06340e1887501aa00b2873c18d0386022401650e18c865632463c089118d437e00a928e9eff02e4055849e827f04fc7bbc8a9276129be08288ac8847108c43a83a3003605d249ac93514de3dfc1da8f7694df0edc1dd904e937726ec5c58b7f066a2e9a48ec91d14dd22f623388bc938348d44e0505582d24b6a49bc937151527ae5cc95a5178927a63369054870727a44f541378e86001c1c188ac81b304dc06c50db9b321b746c950d58b1631ba06cc0d92ae54306aba958b145942ce7e1888c93b352444ec8c88a1572914ad28a4ea14f49ec1c4493392660d2c85350a98abe264a853ca9906622a22850c33d19712c461aa833f16214276142935c98df14bc63781fc914f229c2124c838e1e320c6a45091aac6122c7abd5911ead40c600e9030a11f15bc5e350798a8237c2838c109058141ae027889c9fb70eec7ed506384b224e2830c541293919760998e8b2cd60852324c1ef1106192432e50598416383282ac7130cd61682444c1ef00960214a48849f111141365c58345159125f62a8897ca09717bc93280db27ed41260639368a07f16ec0e1503d91360f8281dd42b140540d62f79034a073103c60089df88060e8a347c68f04b2277a347c68f22413e967d283b3221540d606d827ea06709c474682fd1c193a361388e8c8cfb1c8c2aa867ca063006c0ba88d4910716642ce8882a05b06d413f42c582120b12815c31d02e9409e14f8e0d01da09fa811c085203b09d4a95469ba6f65922347c25321d1197634d868f0cb92abe2638aae88e349cc91f847108e6156c9c5465d89f6229432e501b86ca0dac7065019821a0caa808c10905854006a2b92972d353fee80c817b20e13fc65a78fb70ada3d5a7f2d5ad06de555c6a549ed851613244f64fcd984e0cd46334f579eae326c1a08cf09f873f0c663835316293f2e8549101059e466240bd22d102e111ca3f4817a45a452c40b46d38d3e22943694997932e25527b1c443088a3d8a72ed14d2202086c8e949799cba4eb49ea89789f8f095c83549d5a0be275490f4e758a2639d27e2ccc50ada330a7e1c347068a2cc27e0cc97067633aa686d4632c46312a47cc4bd0992343247bc8f704ba23e27dbcb4f0ada56425fdcbfb28a11136add95d4886710cc226907c9f6b3ed490a843521a13ed6219844d217d3e8e219844d211d24c63be89309f371c5413f4f8ba22a41fc220912293c7406c4f14cab869a32aa369c6d312913dd67ba82d71ef30b248ce4f75a2120b348784f699ed244227b9c43320953da6880843321fd3d8e8a991e1043644227add199238e470c15991789eaf56445904d439d7a07f24b6c71d0e221aba4b5c50126bd2586161950d115904260848d428bc317842af48c992d62324229896c928b25844a24f4b8e8a1cfc32c46718ce21aba7a2cba50ada2e8a2e6c53d0b2a1b942e64f4189560fb2799cc452b4a30ba484c6c512160fb22ddc9090b753caeaac862b13eb043408489f5057d3c8e0cd85710ada311a71ac56f1cad37ee99e8dfb1c693c7ea8688a49e170d541a48c3c93f316742cc89488bfb17f44fc4ebd80863af277ec59d120d3bc62b8856f19d937ee99e8dfb08a2489a537ca6f17153b8e39d86ec92ef0da44bb4ecf863a52c41624ecd8a16140c2be4ec7a3a6431422a92209d83132c2648b308ce700f43394ebd807600fc8084eb382ce3152755c0612c053aa638987090d5d3a7e737969b18093a6e21b920e9d27569458a4e91869a32424b7c95527aa59644b790869ceb14142e64e6ba43247441d591ec9cbb47449ea911c9c8b15bc2b88b4c9c7f1c4c38a855e9c6b478422991d8996f32dc9ea89549c5f0b5416490a09c571cb443f4e1da1e20b2c83b4e1585ae4f524cac4e513290e0e3a1838290cf1714433409d85aa0272371c4c10dc51946098865081fb120407e4a5b8d8251a22fcc1d30bf1281e503950a936f26dc52d4a078686281a4abc44d12ad261e0de8986893b14bc24e40a7800e029a1c0c72f07010066003801885731b2c15c499b8e5e266a701c1cb25a91ece31587b281a30dac0684df78e825202417c731105d28263198a089bd3001c1f0488783fe221a6f1c55b0e45375607a86369b871cbc9bf489f83a658c22c9c593113d179e00385e69b732bec5cb4db581ba070a4cbc443132d25566da895520c536d68e891d708a642a26d0c76f0f29168600385a0932f11244cb4d499a9235566aa8347069a2bda6c8c2d7059a43da641cc83068a0d4caa08cf08c07180c30883629ae3001c2e092b8921b243457b4d65aa9e2c824b6c43b12da473a6aacc3706a62c726a4cb4b19d60d146334d478c6a500c9664d43821a070a15cc2b9064d34de09987bb0e3a27e2586cb0d1a6e))) (q (ReplayFast.packedGroup 6 0x13c413282e3032214f431c82610b96195403f86270c4a4b9c1b587230b9e3d5c7028b4e8b730ad417189790b9216e4184858122e209940c8853d0c7209842e586550e9a27ec97385cf1eae42449188b4e8b730ad413282e3032214f42e482610612172ca4e86550b720f6c313862525ce12ccae380070e9a195431389770b02558c4f68fa692f30ad44bc91798b9619624bcc2b505c645e4163853d0492172ca4e881712f145e618482b50b9245e41718265032213c49f0853d04c2172c32a807f0c4e1894973836b0e4609e419681b0a2f34f84171853d000e099417f85cb293a278432a83db123218940c884a12b8e45de91f8fa68b6b0e6c2da5171800a03ec1db83b51b1945be74d8faca2d71e8c60a51679e8e11d2891d115087a448a7ced0f921ae08747ce515b891235228abc139227249ca8a9cfb304363f8a8a5c72f0d4d44ee1a08c90a26f08746b051319eae123431b5117996633a41998b48a2071124871c2191b3125de91f821312ed21de43b8a709f8312a43764fb98c6650ba190c1c3064240427dbc6c5291914ce0bd906486af0a44299852923c10ad61ab81d905693b8e1329624996b32d47db4e9b85920b5c7ec821f236932d68988fc0930b087c4c24a87a5be3edc10f8ee2941b0c9c1928709035213d2196cf6f1f4d0ad61ab8261056a357c196913705fa44ea196c357056a357c9f08261065a0c240a790e3286e37ec543856f28c123feb108fb8865b0d5c15a837306ca1bb438a8cb4856b098474d88ff222e0ad489c82e785ce0cb215ac2dd22760ad4506830122064cb47455117a22e44de89c914aa22f0b748a748ff9d360d5c1309117226e23cc0ef88fea26f053ca1b93e11bf623cc79151179d360d5c13082e503be23cc0a788ff89ea1c2419388ff2207440c7f88fcd9f9a110c22291e0a2073fc490c9227089247627e6d221089e474a7e0d65d22113ee68e5843923c131966328cc69f6f44a4b2d91029dc7489c8ec843d24213a6e1ab873f0dda1c5438c8cb58d8a077c27a814f0926229c46449859f723f7421c8fe68a3b32dc14e43578a3a0d5c771898504c232d489c82e785ce3a6c22791169d370b9c74d91d6996b09841328cb522a626840e9818f02d2172c5828f79897a13246304cb592de110c2228f7922112d2e13f829c960b3f347e08347065e32d24acd1372b5914761329625061a0bfc1ab898504c2172c5a584cb099227b45918959160a53147db93610916147240ac815133945569dc8fdea29b3c0c93983108c5b04cc23a870b22990d5e77185c9000e099419683570322041c0e9811f031e05a43109315084e18b43dd806b0e2e3e9a7e6cfcd186d0d5e1308ee3065a18c44c282650492172c1ab9139055e0ba46c8813a86af18c4ab182c705fe0c3447190911eae487431e905d2312447490e8f612352040c18a87890f820d5a318d4c52af618c2196d4e3065a477421892129dc70984132814f032223248a79139286e3b8c8a9d153099613242e58afca2a72bdc26785cb18cd3b8e130814f1192453c89c8631286e09940c8847b130a3b8c7b08aef18420d042e58c3c8c630c9c192863128053b8e7718d48a29f0bfc89d82e49dc7053c8a786ab1dc6125438a87190d8a229a8a7d14f11c60b94188514f85fe44e499f8b0ca26b05a425a4b4baac653141458b419696130c5a0502d800e0ae4192859120592366a3a9134856f0ae415b88d8930b0c244c2514d8e261c6c4b3513b85ba44ea2add35d042225ec2ab855b036606d42dd8478a297053c464513f831e05942e0513da4760b040968158a27344e4abd4f6383224bc477b498585020dcc1b883650b92098413285cb06060c3c89e913f130a16047b18636a27f0c0c187819b029e0644464929721c62a1c2b693e11bf544f618783030b960a041b9837106ca1724130913d130a16047b1913e930b08444bd820f0aae156c28692e9130a4b0a7b1cf631f4d451e1ce8412a27f25bc89a8636a27b053ca1b913b91c6232289cd4c5259944d6108897b1412221a899c10f2bc9438e1938325029e1b2ca0188c89f5b3eb4896821d21c544c6227843722353d2e7d682cd1f39172689885c902a2055c7a586e709e93d2e89885c902a2055c7a5830d06120b1c0a5853d04c209244f08655293a076492792e7102e25e499c8fb71de13d2e7a584f49f37056c7cd513182ae052c130913105fe0b94471841aa26317240ec85c92262055c0a591330b9623cc2c08f23226a066a89bd38f0bed44d6763848d216544ce0a58157226244cca1b9111083544ce07a829ca263055c6af85c8a22355ec73192cca1eb420c16c912ca1d343a415f950d118143a61958a05036a543483842b3a22a43a488882b321e9449e0068dcea11338bc16a82c904364222890d297286d36466c89129059246c24b7c96f059a523a4b7d1ad0592448a2e4c0f512de0c0c0ab8151053a0c1c1b4800704c2172c2e485b90e9a253c20983db0bde036c81a926511ca4ee42dd927292df03d44b74f478e261c6c38e896693eb27d4160496f92de0a74130841307b632da4b7c96f02ae052c1409467061e43cc18485cb0ace3d1ca1b929708353d1e791819b091a48847a38e5c92df09944b782ff0606052c2e58191216525be13080f508260f6c65b829d061225ba65bd035247e49924b7c0f50296) (q (ReplayFast.packedGroup 6 0x276963809d1269261e1b989871fa2273c4774fd19bfe3f42815c1091222300a7f9d5a51a91023e087808e9fa7084400d896a9fa33c8c0cd89cf16da2d9c5ae914b16a5293638987090b990f7e5268a14811f023c25683de9f4b0da4472810920552d467e98fa495f72bec1a5834916a13d467a8912c9f433f447d04fd39fe647941d8910c9f4b45f47d291e3223d3e967d282d11fa60ecc8cf50e983b6103c181828706e643a248cd45701e6001c141826707b231542858918862f46248d4921b223a48242c58316a05702348155065a386419206cc47101b11b36a2b92ef048a1b3425951e5a9a6402a886d10d23f60b448d04ff3875e0eec7d28fd19fa20b447f951e385a246aa8e1d125244a23f4900519596a62d745b582b116c50b6617482d91f5934ce69995a51de146462b58f54a1d33c2c50490e89f8b0ae41f04ef19de23f12699cd831a66470a6c1c5710ada343a4c4d3c325d223941888ea908c6001c0ac812f28b608e41948989093e44f494b873b0a1a0e946c18636a123424489e4b19869e2c62838c25d2049360e6c190b29fd30f944e7c9e31d1a273a7d2cfa507760ebc7d04f51a0da46549144987a27a54344c34f4da0163e5416d8fa89b073d346c183b1201657ac7ca4f4d875e0eeca498fe89e17070c0848ece9c7f41c4a708f0a9b0747ec8f48441216920de1b38ff11e99137e00383291b0638fa263d43f098d120e41b84a12322137c4ca84832ca534ce2b78d1099fb34cc247848519f934ce6998f510982550a699cd0b090634ca8eed555164133f659384c119f9264e4c98a6ea3834a6417a969aa143235c7064b11962242845a8498b931655128c6c5f504a60dd28b4cecf04cd04d67458134a24325bc91d8964a14f0da44334a17a24223224dbc9b7142d044e003802d022602fa487d169121d42362ca90a696332c8458e84851631408604080dc89bb3e9c35d82af09ba060457e4aed9f4e1aec157818115da2b0419f8afc9a3b135426c84db1a393e36218907c9b5b470461b48eb864a36b44754f7ba0be3dec6f1c21f204124ee108855725b6378a13dc27b12753de62e18a2a98cf423410c8f8c98bb122c2408b3a89873de463384c318b9044e3108112862f092c18b499788f6265a40bc47b102d3b3e0468ece91fb096c47e50198e6a4dd25c4d019171117ae031918c8b6b17ac2da40d589ca03528ecc61527c109f62cc827c8963023c258439586f20e52466c04b11991e9e29c87a6862f0b2418b4bb98daa59b25aac48b16a9257e1b2895e968306044f6c9ed1681131e5e28bb9098e2b428e7d01d239d32d69d486c526ee4be2583c63d15ad286e50c90331f4d286650c8a1a949b0d3c5038337160d285e5268cb5142d40661a1833706a23272785c2c120320afa65acf0b14992a1e543834f068a2e4a543cad106862c724c2c10525423ee415e48ff996a2a1c4c288fea3ab1124af6416f8b2e05bc9f251d196ea56945bc51cf837e1c8a8e5d345089a087caef51c996c22dac2d78ac0821b0b0415f810d25e528565038c21142a2d8213ec27d29c1471e77b92a1026222e28e1cd4b2b4a33b27a3c70b1e8d47060e78a66a37f08cc77b51bb839e53928d8c15b05392a2608482bc92cb2594a79907e94570f9404347218e4228ac5448333147923b6476819aa333005402795929a7b351420b8d3c886710cc88d8435210d464626e8c5a9bdf4d5c6f788f48813017c20445b9a47e49942dc518fa18648742209208a31b09ec10751839f6648d4036517da3e6400a884c36912da0c4271fce3f07c10d5e278874c85230d5c14891090a4a44128bcce4702fa377a81fc46908ce40fa8b7c1cf249145b6087802ca2d30d9c15e51678cce54f289fd031255d44a61d58fd0944304e451050f9863e29ba86bcfe705a23f3a848c2bd0c660caa803c06501b93efe37286e711553ece003913f113d1a1e39886869f0b082c1884f5b831e4bc462a4e9b806e01047c14e91815202dc0e985c10fa138163738db59e3e196a611cc23185e0ccc5784d6585e250da69cc8d505ee36d2632c0250c6223220d6c1b5035a062240ac56b10291d3e17982f506420d8c0e142e985d21d3a506d461141a55bc5984a0d86a60ce465341b1836231945068e9096130d941b38024941b0c4c1a081b093fb330c68b834d1659266e10d8fb291db54ec6b242d985b2420a3a7c2d70e57402c10c916c8b9334641a98b2e85d30b5c166c21f04363efa157d16f1d360b347a590d7043a43e209dc21b1f09009609d82af05d200922dcd35d041e155c03183fe82770ba409d82ae813b02744a844a7a00e44a410c9168803f007c4fe40d593361cac39a8d50815f03540574361865e2c220d3c70d034d05863858160856b06ac8b342b385664f547ad426582f6420a0f0d089260103de1b08310810f0ad429e85c904c209942dc8a0d0b96427c3a783db000e3a9c48c82090d4a1a4c34f86a301ee23cc104869f0d46001c2098087206a5a32043c62703fe25dc04392650aae0c1414e40f7800e0a0c07b81e1080a129c1b481b722e208440c788ec990f4c4c88e4a0d861a16e2334cc87191e19a469e45b9856a16e48bc49799fbe11fe5ef848d08fe34e22dcc581056a14f4736826104ca0b8c0c885b912f2357c50685cb293a3fc440b933892f30c2415a89790b72) (ReplayFast.packedGroup 6 0xc44a2d840f01261c5c351883792b6106a049c07f03b60564a2d8051000e1f44098828325d225ec9e1812f0c6e024c4588816904f308c1b0d1e5068a0d823f6c0070fa11d7e9398d47104d1a465f18c6885a325bc96389b305a1124699b899c877b342c2b68d0886c733042488cba821b02341b1859d120501fe08680ed06ae03cc133828300fe0c3c18686a5060e125c24a814503b6101437883bd16123c2a1dec14f08f650dc7f98690816b0e841cf80111e0101fe0868357081a04340ab81db051a103c2c0814508f603b403f81c3038234cc4b0407f877a043405a826701da076c141840500fe1d7c16f87e88ebf099c3af87e99d3e0fb23afc1b720550ef624c810d051a055c05a8283080a01fc31c840f0b0205140a7847b01be0f645768541058e0bfc92d8011041e1fa46999065077a1d7ca4e86550c4a571a3afc47b081e1604146854124b6004410787e90c721b5432594192b3a1d7a3f4c32d1d262caa3afc47b051a0b1c92d8011041e005424c8007081e160412480df1a6641941de95c70abe2ec41f0849b0b0a0cb435d85f501424ebc3af91130f6212ee03e9670877b0e1c23d838d08ca24641de87e90fda1ff442e868926422cda03fc40d00fd03467228b2f0ada2cb203fc10d06ae043405a828d028a01fc068840f0b02076c13380ed029e055c45b88e50e221c6473983110dd62924172949b097620dc19689ec92c336343efc2191c9901fe086835700fd124658a966f19850d5e2078a2a85233154133407f836a076c0db84910212043405a828300fe0bfc8b4407f836a055c0ed810d016a0a0c146807f09321244488814f245610140db8109081e160406f83111a8e0b0c15289611d0e143428983570846315436a948307b20a4435d85f5282e0dd2248c10d081e28ac08680b505060a3403f8499029e1244172831102724d749578e870a161434133940318a912460ab810d016a0a0c146807f029e11ec55f8a0905ca103c2c0824901be50dc7918f331fa2254437b9101127205ec3ef800d092128260868283051a282255fc01102ae0434141828d00fe1264202840f028a496c280953f157e554c10884af0de20d5a55fc10d0506282603f8499029e3b3423582e501ed27ee849915d087e4542086c0f5021927aea6e8f3f16e11b6636c84cb09922b5a086c0f30219258e6ac892f0a2627d24a6c36306462762433c43f1fed208e0f6806b00591b665e284cf15a11b365788b63069230ba355d53f2a2d138e350858089bb140427142418d8a530a086c40d203605140a781db081e043418682ff06123834076826901a207a41208275011a186c26e92f90b2e0c8c1728e1f0dce14f44b384988c370234084831d12991376086830904820bfc74691d9029e11ec4e78fa71ede43aa175c109063a22ca120c10d04820c24186901b029e103c17582df1c3e5674ac48867204d0bae0a783e5229d09060a2810d0612383406891d901da0bfc18682c7029e11ec20789e304820b7c175923f04f2278c70682692036103c06f8f4509ba0d5c4fd854123ce247226ec9e308f6506499f95c722664194acd95a509962b1a175c27f2b3a56cc4f5424188f6278c8e88e0d04d20b1c80d82e50de20a84504835713d656cc0ff82790e4619841758f450f723d4453a86d9105a1b7c273416d9daa3162086c16d06e60a1c187901b09ba196433a86ef0d8e090426e816d061e19641b9901b050e19d437786270e2a2d0c181814f021a186a33ac659081e14f42028e048c37076c7e9840f13c6186c7a28abf1c5e3c6c7d344dd82da0dcc143830f0606406c0ed84dd0ab6126226ec16d050e0c0c80d814503b619d445a88231bee03b48ec88b71f8a137233ac16d203605140a780ed23b222dc33a94371f4e284c7b78ac08ceb1014874461ba32a066a105c08d063a258c808416d828a383406881db01da103c35586a50cb20c440b6850f0d9a03dc33a861b283105b635586a506221964706826903d2051406891d901da406c0a7840f09322bb40288c25054a082c13c933f02da2e044f18921214d2e067a291c917025592612c27f184a1c3438a8e6d0b8a1bba576c3e5080a47a2355c1451c1a034480d8aed0d5609d40468efd12791aae57686ab0d32051470680d103b603b480d814f23de47c413c85bb11912bb60a28e0d01a2076c8ec80ed081e0c448fb82750a1e1b3407b870b02c213748e08aec8d9b02347d28d470d9947de0a7840f23b247bc0768e0d23e20a94a1b91f39e4637ea8f8c27f034e26da8f7c3e50de226da8f6d54b163947ae315810ca3d3150432c925b0cb65064008850d0c5255fa8f3c9710dee04944318938a3cb559c58a4fc5863a2a227a5d2691f891a9e6c18d1118f62fcc67f95570d4d31067a582c905ae3f624a5c19b1e4630546208bd30e1e252a826cfa12099478eadc93031239252e4a586a6a1af2c9c56e8b2f165a2c044a5856d0d4d3e861a1834f16290b46b3292c721ae3e8416883a92ae1470e7ef8b510e1d05be0b78e12a11f10147114d839b0634427a2cf450ae2423a8cfc6f7024a09344b8517d875e465a79ace2f1e692afe55f8ac915a22b541588ac2a297284c4778dd49d9b01ac2ae840507452df65be8339158d2d66207840507da3b345ac510d9f3e0eec882506da77209fc81a95489fa3413c809845520d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x278c589831712de130a066c079023e046c2ec812103b604f445c81c302ca1bc44e082910d4e091414389e317a902361b1839d019a03b42418079023e046c09081db027a22e40e18c0302ca05a4411946d019e12c41878f03011a41b470644b180f222e40ed81c3019e05a40b2865909620a1c1b986750dde1b0c9fe44b19c1a453407b906d25f25062066c39d06c6120c06680790242076c207813d1172070c7d99183019e1aac187869f0d26383413c89490b9a101425883ec8d57137435382871f091a9e706850f86060842067c40f010e099c14885030a2627e432d40cd80f206d406680cf1ae10e7603c8363023e046c35380ed0906076c207813d1172070c0b281691f66208c28786ab061e0a1c6af8373116a452c1ce82e7262a543445d46ab80f2048408f811b027a076c0e1816502d2208c45c86ab0db204e4966914c8d5701e40b48121081e0c442319027133e0b9c28993148a1f01e409e80ed0a1d1a9e241836301da01e40ed813d1f66460c35386ab06064162355c079024204f40ed81c302d2460c45c93ff0d56222c36cc8b105cd1aae0ed840f06220a1c6af83730ab6470c4a58d0312dd1a9e09e80790a1f22e42078283010e099c73783ec89bf12340cd4483829e0d8a1d2c4c31f4d0d8e0c8807885230a0c1484357874a448c7b441bd933e09fa046c08d13f2091204ec543131d01fea70905b116901e603f901b00f101fe07a809d00fe01e407d81bd03b6103c76f9485000a0d8c224835686c75744351869086af07046cc82191cb1027607a80790e3206dc38e807f03b63b7c04e835706c6013c92d83d9080a02d425c963886c706f424195d106c5120e8b8871906ce1c441b286eb0361027603c807f1dbe07040ff83690e3a0dac1b2840f0f76120c1f98405081a25b404e448380f201fc38e87bb01f645c41b1830d081a340a1b1d17106ce0d94413428da0ae3dca03cc07f03b6103c03c828d28e614ec38b8cd724b61604b2690f328b64f0c974840d07ca0f6400a83070d46256c16084b500fe076ca2d840f286e1bc4446848322b6463a146c0f500f2076c14683e7080a10341f283d906c6137c076906b05fe273a26fc079051a0f9c202840d07ca0f641b1804f09be0c24076895e89bf0fcc03f81db081e137c1868b131e8a1bc436c921889bf143c66b850107e6013c83587f9239246e45a8436380fe076c0ac813106c60b1c18689cf081e037c5898f4513a23dec355911e86c701fc0ed81590262137c7f4836289bf01fc0ed81590262516c207830f050e261a1b1c07f03b6056428791c906c621ac3af8dfe86c71d7c6ea42d18a821a7c4fc891e851b0a3403c807f03b60b4417f836303664ba4ae883e706ae335c1418267081a0f6428085030422315437893a90d762d047d3436385a20bfc0ed80ed1076070c0978283041e1034186807f06c6340c6ea42d180f201fc0ed82d1036a41ac97442d180f201fc0ed840f050603cc076906b1076070c472812d025e0c44107835704ce0b4435385410d3e27e492d84050026388c78f84df048d1a9e1338ea9131224a401242d1951255644c44229a1664c0c413407981ea01fc03c8229081e43cc35380ed0b020c1cb2681db0e2e44f435187e925862274009840525fa0b444db8a15267e1b1c80e88848fd3516c41b46a7881a01e4114840f2c9a43cc2878fa10d99143e5d090ef244508a620680f304520a1c1878303061203b403c807f0a1e1a9c03f81db28b605643f48bb70e1e2f7c1a791648fd3423c7ef450f850e0c3c181830900fe076c207850f0d4f257c9618013041e375458989cf2856284a287d45b02b2252c681812d12ca1ecc6ff4229881a08a21d2d1d51ed108a607680f300f201fc0ed8229027a070c3538307061a4b0c2878935136e1fa439d83a52c7e3c0c33796030b750e963af83df04ae1b1c4a2855507491d7e8e48489150d143e03f80ed03b6070c18680f30a1e1d7cb1f8f030cde580c2dd873b136d1d7e82687aa8a1f103c2878b728d4f03b40ed807901e608a409e81c300fe1d7c35382ff1d1649cc33d8d471d9a03da353c13d01e601fc0ed83112ba21a9c49a87e91626095c4a2923f21b223f61db83b51f511fa67ef923f1ba91a9e079807f081e1fa447e86a71f9923f650d8b128fd3103c5d9850f9406143c6ea475f80fe1d7a114c07f03b6516c0ac92e902621d7c18687e9136e08a489e9303142a566c2448dfe8fd301fc0ed945b02b204c43af830d025a4ba43f487b323c51fa63f48a0b0f551fa65b98fa11e651d7e3af847f22aa37523afc40f1a062ecc6ea8d331ef6143c88f824d2315024606881171e4501e607a80f3081e0244043828300f20b7413384050fd11aae47e91fe8d4f03446c185af1de1027604e836388fe18da04ecd0321ae34cc35385af06c501e603f840f010e0244b2681db05060bfc186815900a2001c24f8079081a076c03f92e912f60564a2d910701be10147118637013a340a048c0f30ebe02441418405081e16043548697027a021c0ed86ab04ce03b408681c28ebf1034202840f010e099c0ed809101da04f40e18101051a4b0c141807f12320c1c3af83a112f2340c7998d33120656941b149199d9e1fa2481ccc101270d1459540918126076c028807f03de1f44048840f010e0fb2049c07f03b605649e1828d0262) (ReplayFast.packedGroup 6 0xd2c6104823923e4eb23d3c16706ce228402293488ef71dec08d811f061e04f445c815b1c1a04f43d388b904be48d2202c08904fa101444247a7860e04843cfc167130a0c92324c0792d190fe630a88830c920fe43c2c2750a991b2610d86c88ec33cac6ff474f8c5e1d3a364c25904ae40da33ac0790856109498a807728b516c6389870b110e19d22d4c70b05ea243a2c9c7331fd514de398848f00ea3c42213caa11536121454e439789ba0e8a19dc17b12310a0e07a9612801743ec0059149043646d410c8fd928e646748ec91ad0296112c85141718aa2041ca3c8465084e1414364817107f216c204fc06b0f4d002e87d800b050646d404f8285072e3f6419d89d1233a4f848d683b71cad0cee04f8283236a154c00582852b9646dc1cb8fd921f600d413891750b1614bc12482690fa61f743eb92610f1a20fc11681fd067612721cbc00b050646d404f828526e205261838580813f0a0c8da809f11a23f6204fc283236a027c2c082830c2a46d204fc283236a18540058283236a3adc0f682790aa605248db809f208e1ab48d690fb04e245d41278269072e14ec8ce83b707ba469442a879910b50e5e14185c72369052630585370b264d0a04fc283013e46d209fc149027d0a0e87d8ac321f614a4005827122ea09dc1348eb700be0a0c1cb824f0226411c117879f24c249f43ed883d0092379471a919c8227017c0f6804501de052c0a081510dfa044c8b681c285070a0c1cbc761236d0a0e005828300be09c48ba826921f6055c8d6927d081201148ce9047076a395c3cc822e8017288c12490fb158246d4294821f1fb2052c851803f001650dc0fe400ba6ba468c56091b521f6288c124821f1fb2519c0ab91ad075e01e4181829d0be6052c851803f0ec246dc2a385290f061e2c3c3878524c21d443bb8765107e1d542b983970012002c6e7904704be50dc8ba81190b16208c1a085a8872f4d748d183af0a8e12041cb4a23958246d45118fd928ce0c0c7064ac3843e3f62511c21f21f504fe03c813e813f2b0487d8abf236e096c01a8271144645d43cf807b0eca1f6c04f861500ea395c4e8919c958301e4a3785530a1d288e134827114452afe2a9860b2b95288e11791748f37182cb0847618296428c0ab91ad089657c48ce40a380f61e6c3b0883f24b2028c1a08d76944328848058fe7076a400a510ca21076e0ee49104a21a3c20eec8eb4a1b86223a1c96681388a0f010401e901683271c8c283930b03252856138829c896f12dc41c4a0b817a06441f98a82941318ac17091c6940f097c5a54a038e661a12226d5df089a08648af456396ca066c51f8b611312158a4e8c53b0b8d270602280f1114126ce2008c04934f51b498a86c10dd1263e3528e6c931328fc03a8b628a7f25e41ed80790c1e14fc3d78d5f0826499406d836b0a7a1414281850105ce59044c794031311263e06d836b060632dc4cf898986e2070a146c28d134d1ebe03c87ae930f17542eb8bfc92f3183c4b6c0790531258697f82e692bf060448c494b94262d8a498d035082506f60da816703791d3e3a789f4924314142808d68923f247c2258f8c923f43fc21a90768bff1cf429c86e50b6617fc490903c82bb05749c24919923e2b4448c840b15a5249603c829e923324645638ac912620c3c56a872f0ad62492498c91f15a217542008aca924b247c5688919158e2b240ef892500f2288c2fd884b10a2200c1878ad5091a252c56580c927222b34249893111b62c1a4a5c91f08022b42498c7eb10b20efc341838d0cc24c3a48cc91f15a2249403c8a2315921004565964f1db615ac1c6838f12322b52492c079124a288a494d1911071247e48f84891591249603a8ac8923f247cad28303158d247e561807914465694563830f15aa0d7c564491991162b322ecc4851cf90a8ead8884b10b20a8a2e6c9350bb2095c12885cd077643b2481c4050e45164e2c98924911b40ec47b486b8d76284c12e942b0be92196af88086906f39dc5a948238b1608c23d4c5930f5119ce75e867290132ef45e593b715a91fa692380e48f4f154456d46118d5218442c04487890e19941c788648ebf1c8c17a88c088ff11fc681471d83de127c122824302b622e2375caa101362cba36cc6a10f4d01de00a801d00ed037602d80dc87370e6c23b469f876e1a7a355c60f1ef22fe2353cf57091a06c234fc3a91fdd19d617c82108bb324d412b8942851b202414690508b9b095cafb457d8c1e021a290d2ef07d914468ef921f076e4022284c56f1aa112c69ae8a208907473c92a44698bae48c2202c59d04850f7e380938686572a244fa81670d96258c195439d95f633c41aa8b2086c7582c8f64317965e33141a68d1885230bcc10581c283b72b145cb40edaa062e52067ca0707be2df450a40b396c62e9c19d8b7e816311a44ad40a7968a2e62046c6e9265224c203cc079011a0dac1b280a703b602340db818f00f1029e0588e0c811b01e405980f5081e023414881db01da01e405381c302b205940b18169023e52140674291881e4f8404640cf8a2215f429b8b58814f01e409e80a6811b03d404640cd9f0a3832046c0f300f2076c1b18121023e046c0468cd713560fcc20281d90a02148428185050a1217648e38483027a033445c81c3016a05940b496390de20a4498a866f048a)) (q (ReplayFast.packedGroup 6 0x368c72c8b651c9a14940e08549009a00140f380fb1ca6391c36d83d91c6e0dec2c484391c76526c714861d04ba4a2207dd62f000901365af804d01f60014024818a835f2d942948e5e809b01345af418b96ca070410d82191b1901362d185f3000a013c024804d005e004c38c83670e2206dc1b5840b07b21ba425c818b035e16142c4858b048e3a520d7cb65038207fc35d8b650382096c637821b04323d320c5c005009a06bc02781b70316368c8bc89ed1c8d07961bd807d0ead03ee3078e52800b00142be901a800b406c5b2800501f636343ef81c081f700140e0821b226d00160f2824916ca00140e0836706d652a414d8095007a099c737814b01ea055c6dd8c3b01f617cc15583b50712086c3eb8e531c6e20fc26242ab9c9a3d744e88e2f18dd0a6e1568a81053507961248b65000a07042708d5b1c4a0a6c0218a811ba236bc6eb8ddb04ce0b5c2a4861d044e079415544e184922d94002836706d64f4c7378a1309c23d747298f6b1b260ee470a44e1800a00f42708b6703820b5c8714b67800a354c9ea8787107e2d9c78683b91af52d9e0e08f070432436a270ce4d1c6e39646b083b90b121382509cb6502ae052c50982e52936106a5b2c36b06ca01e4a374b5f80f230ea43dc1b502d221ea5aec73716dd2d665ac82590496425a5acd08504a641ca23bc477041d2bb6576917e96971d041b8827100352d165a290150302432a1e6c52d07992d160bf817b20cd2ce691386dd244914ce0bf853296172ce419a8b0a96830fb42018c048293073433385928053052401484530876483a59bc1c91d09255e4aa8957132e114490e4b0986122492583c56d153d2bee12c908285ef0bdc4bd4aed84b2094c8724adba56e1ed494f4ad79ee209747d54ad58ade3cd2137c5d704dd2256397889491bf012446f4ad3a65213fa568c3e1095216543774acd85e21eca2ddc1b70b75233654088cc927f361c49f47858b321e1209fca81027d1316296928482bb13140ae4acb8b9632d2190c719064106fe38481be911301e444445a98e3616a21cdc677073519ce1c3867282d705ac693427b80c609ea564c00703fe070439e8bda9197012c05f81871502232a560c1d100f246ea55fc1d32305108e286842286d30da469c4977a6c23f9215bc1f1056d07b60f68976917b22f44c145ab8a5a16aa502c1ef21cd26661b38a04932315044cc45bb835216ea484c6e5121117f64c885fc87d7001c1f54a1386ca4422190c6330641257e5408f76837f1c540df45a187c20f4c2d04917918e090a467d13307d9219669a86848fab013c925479ba72e2d42143c289050e40d41f486ab0826284c4a581d915921d5619c8b7e8ae71cbc3948d188ab310e47c74507abde141c843843b2235141e21c845320f911de1828e0c88e7409412890ec88b711d4239855907450b6e28688ce849b097c9ad421384261cc43998cc08427344439c8cc483330b6c8f041498052463a089d087022605248684113849a044c8699087042642bc0cc901704b64f5410f821b1f2e425422d8d6528cd116e10990af049a141c08990d30a5a066480b83890fa64984565424d88ee431c10990af076e0ed41264199a10e06640a4c45b02923e5a0ccd0d1210e06647cb80450436237c84a4507842642bc0219086829308640a4909488ef421c0ab8f97043e4764868411380f211dc7cb82130226066486880870f3511de843847707d2433480b819104ae257a23bc11310c9084e843821308b63e5c29d81130432171c84a421384263e5c07a82131f2e421c868821b08124252109c19921a1044e48b81131f2e066610f90868227421c22d90d10226017c10d90948227044c85b869708ed044e22d90d1210e14a420785f31c36086cb3f9095215e4af42ae909d2d0e066410990990226055c8698507076a431a23bc5f308b6434484390af0a8e0eac1c685290436425402f892b1cae1f543aa85730cfe055c0a08477218e102c68149178c2a43420a4cac10c2a05241898e1b04e209e484c8acd062a002a0a4c149157e434a0a4c9170aa6052410849178b46116c7cb826904e242642c59087006a245c127822d24c21e0c0fe82c70b8e2484a1b4acd85e252f478b801d11661aa4309933091bf017c93e424d9f2e116c868421384264344035855d278249f48438271042a011484c9017049a183c07a8f45060a0a7a34bc04924f9084e70d860b0a2e4bdc10988848c230a2418194668a0f162c80b850704aa16aa22dc45b28e642ba22dc1570c2a160438b80f500ee431c22d80f511be584c84390d3008a184480b445b870e222c97f845a8c23431c07a967f1d5642bc56690d124d652941fd815115fe3c0c70d883b15fe184434b85ba959b0ed472b821b0fa642543d8909b1ad60fbc92e90b8959709c4134822f21311d4e02b875328f52b1e2868007129e513c44882c2958b4ee481a962720d926564ca9608958746047e483ad22f52abe2668aae95375064abc84fa95032a0404a83e71c4a00140e0814b029e440c07d4a81812a0f9c6ce8e24944701e414e4a1d862a2d7a4e8ca811eb92616878829e83ab075450e8bc4923f5a6c0c880248bff14f42ff8fbe826b04d421448d196c62d9451f8b5d16da04ac5b348879912267c0c44883800e3a4242dcb8910b630f45b883311859216e36a8bd5067e) (q (ReplayFast.packedGroup 6 0x54646b648c7807e34c2461c1cd2c31220e003815b046a230a3e8c2711eb502de85283af215902a60e98007110602a405b818d030a1f4234fc69f1fbd230e24f81c28d3f230c1da869e9187230c1d883af1fc5230e7ed91bc918304840c4d6a1025e4ba40e98883031122ee2b688950e02267229bc1cf0a6d062e0e6818a916b169499346918d2221a639e82aa8bff001c2ff44fd8c2a13f215ac73f279e22ec15a83e7081a52e400986a127d2172c39f88530b0214841429410856b0f9c45a840d0b961cfc37786c30526561445d864b27d221a400381d904ce48f4200925b002600540ba9411274609c445e80b511820ad427a48c189e611b245ac8f3117621a439f88b5117f152432d48bda832157c45948b5ab0a1032014c8b5005242f408948bb87ca1bc245bc0d3053d156696e81130ab23e4a45ac029231e044c21c90ba90d317142a086f0881b034c2068868825730c46178c39182604ac61941438102020c0a1426584ca409243dd00f201a086c8094005800a21ea37ec0050df90bde00282f6916700145684153800a054a162c00505890fe600283f89163001454d45ff800a17fa0b8c00502e122be00288c6915b00144e047a9800a1ea2241c00509051b6600286d88ebf00143af4291800a0a423a7c0050e9d0cae002832a80ff001403f42eb800a0baa30dc0050c35082e002820a8163001405848ab800a27ba168c00505a122a60028a88914f001484648a5800a38fa450c0051325227600289fe913700148e74899800a24ea2adc0050ab518b6002862c910b001445e487d800a229a211c005084521d60028a0490e7001443a41bf800a06fa433c005132119f6002867c8da700143694855800a260a426c005202120ee002897c821300140844833800a29323fcc00513f11f7e002895a8a3f001428f47c1800a259a3dfc005137111b6002846c828700140a14789800a254a3c2c00512e51d5e00289488e47001449e471f800a25ea38cc005124d1c4600288d48dd30014461418d800a06322aac0050aa9160e00285828b7b00142de46cd800a2302355c005117d165600285948d53001445d462f800a22da313c0051169187600288b28c27001445845a3800a22ba2c9c005115915f600288aa8a9b00144544549800a2292294c00511411496002889c8a47001441d4521800a226a27dc005113100ae002802a89c30014317405d800a0172262c00510e50ff60028884863b001427d4101800a0402170c0050e45070e00281c285b700144ae429b800a3c0c33785bb124d07b66e481ec85170f3c932428780c220620f1c2e10ff1078614589ec8327114414d413799121482069c74b03c6103446d840107fa04dc37782932af2034c2628ec30816076418e8309050e189c36182db0cae053c9f081930606006c0f044c5800a3edc81f94d52745064e3a586ef05263b0c0ec819309263eda0c9c00503c6055c89f8192850f001460194d50e9d064e79193e1260227ec10c82870325101600288c7048d0a1e14388671f250a1e22884371f1d064e7c48fe108763f72069c309000a04dc1fe82931d86078c46d81d901a640c416d83030429034e20681e311b6100418e874b07fa04dc76186ef0502506431384930326055c3619579029e102c9f0847b05b6195c181814501a62764143918d11a10a1e79a918d1e89034e48480d307d9064e181948a826f00140f188db0e960ff40a7831d0802103400381d908160f941ed83e90b8a172c3558a4d131e196c6da8193026e18a4973827929060a1c2119548850f055c9f0847b09260c0c2028bbf050d1016468919f12950ff637881e307ca236c249874b029e1bb47db88c8863b078c24b88da84570c3c49240a7938a246456780a682df1c4c4b4413784ea05ba026c04d063a04dc0268275080904de0a38005009a0c7408282dd0b5204dc3c286a909c20ff4115813d1e150c7600286a905ba43e4442422b85e60bc4a35871e809b001416e81050b52051c26282f3009a148c270852517c608ac77b831f063a1c8c0e183fd0a991496002860521f22262291c2dd020a16a40a384c5009a01e4309837317c646fc14e44c585ba13141b98310809b00141798291118e4d6c139804d0c2608aa09bc0050c0a04da202c00505ba07bc7068405060a0dc403c8a89143e0a62270c005046609d453744c5a47624fc3028be287bf10642b583de8973192c32983e088bf00140e9845e86f70014232802a85070124141435b879e0ffa118c4490896044a001c315059214bc370858b06b61efc3e092610f1208c400181fc86d7001443e436784c2384a1b2c52d29562152156c52d07110aae0028b428537113c08941e78a76583a0e0d04d0d9906de0db825704ba44ba0dbd02904b241ba0d7c005122d062e2b8859281f73d14068809b160e1baa02ac00704be02ec475404d800a09f44814005800a01346dd80fb1c5251dc002805507ca394a02ac18b1b4600141f98d611cc2377ca578b651c9a15040e081e70e3206dc29183d924b638dc25c801506f601f42c493a300aa188c71d418ba0f2001207dc04d000a51dc0c5404d81f601345b28d6f1ec9013607d81af009a0a6c0c58b650382079c1b583650296383403c8e0f04920a0c61d8441109a3bcc2e18f250f060de42a589d1293620cc30e8eb4853735bc07dc00507ce) (ReplayFast.packedGroup 6 0x9547a143f99dfe095479643af9df20954772436780b2358c7218e3d076618a497f84651c6505f67878f5f04aa393a050c03b07b2016401d83f3013e02840be8e171e262d1401c85bf04ae39520bec3e50075028601d8103013e01642a083f3014218542e380591bfa3c24738803902fe10f412e881d10421d443b38547290e3b9474b855107f215e2050c05909b6135c26a925d04aa1fdc6f08e49103e05f426884470daa1b64721403b8206027c02c8ed106ce3b5c29c86150b8e399c0508ebf2cea1fec3f987670fc2151c75d85510af238b41fc803b0b4d02867688705033a069437d818107b6028476e43679da2040c04f8705033a069437d83671dba0604050c6e104ba10f4410881f0ece210448180a086cf3b4404f80590a7a0ebc6b9803107b63afcb3a87fb0fee183c3b3881f09c60d9c2d3cd971d1d138e26b84d50daa060426843af82ae3b44081809f1d960ebc75d8e2d0076169c76e825707b6138c75f45a79c5a169c75f825589b649743d8883d0ff61d9c382819d034a1bec297825b122a31b49424103820609546fa809f0c46182476846238206064212ac103032209522dfd67524e2527a12ac09f04aa05ec2df425587b20f9426d8e0b1c2e37f42df84cf1bc214bc12a460982fa16fe26d84d5164a100459545a79ad6086c73344e3acea1fec3b38762889f087c719443d89ae13540c086e109a1040e21e844e808f136c26c8103072635cc0298046887b10f4271814b1ae5138e21e80590c2a38b410c8e670aa6493a227c14b0c1210f61f9805881e73a0c0818d8e813f016404f8d9f01e60fcc6d9441f8daa19620b8c55124a20162079c09f1b3e03cc0a58d5681e703cc04f8d9f00b210c46e08da5043e1afc6e940ff8c4603fc20f40f39b8e027c0a78d9e813f01646e6809f01e6374c36c86a10daa17fc6ec84511b660f646d28dbd0a5e169c2f984e281e737340798db702e211446d9417180b2136ca3b8d5707ca0f649468dd91b7a1f8c3fa967681e7027c6e68059087611446e08db30c5211949b393e2813f37342238dc680b3016421e8dcd00b210f40798d9f08a6027a079c059087a027c6d280f31aae3734222817081e7016421e80f3290a087c6e9443d87ce03ca081c4db09b259ca079c0590206027c079843d1b663b74716844f0f064a4a227c7b107ba1126b3b8ebe887b03cc081809f089e10f42248f531e42392494987830ea21ec402b96771dde023c78440f381e635cc768809f088a114c765814d1be903ce04f844f01e6245c2244171829a371a02cc93b013e136c02c817108923b441ec8e491e1249743fd878d0a56096cb3e454789b61364a1641718a8e016404f893b0a563b44079843d1e42245c0b8803d2d060e2478487d3011e1d4402b8eee82e30eb41dc8eef1e9e18540b8454780b224ec04f85470c8a136c72492870f061ec492e89268a8f24ec04f852b00b2136c1ec8e4904aa3c2202cc09f127614ac26d86db089e10e4229854700b23b141ec8e3d04aa3bfa2a3c445089e1b6c29584db1d960f6472182551e09016649d809f0db614ac04a84db00b216fc4388de107b2151a438c4db07b2335c28294791c66095477245bf82063aec04783ec80b31b6c29580591bea38b42df91d91dad16fe26c887128f616fa438c03b0fce1e34948405987b2136c02c8de10a8f37f412ac25b1bd5016626d84d9290a335c2818505262a4ea449e8e391c9e49746f585470fe6092412a87e11c4e0e6443880591c4124f626d825b1bd63c3c0a6821f1af924ee081809f09b6135c26c893b1dba24f47a18f530872114c7968e1719ae0f64a4285051e263d7ca3c807d07923be43f987e128f605346ca493d8206027c2228f52811f11941fb83a11a3a023c279818c9277040c04f844f1ea5249e1ec8f088fb3087c72142ad870a0ab2304ced71ae6102610f8e2c82070f94204809f0c120fa46d996750ff61e340818e2c8eb73b5c1d98d728b7f05346b944098eb618247bc809f0a621f64b41843d089e03cc79089271dde51e423284090a1a0e7c2df840104561262493c3ad122f05346c447d987d2027c2278dcc8eb70f9404f875b08931124b42475b9d961114768460987ca0f6c04f8ebf089e3c222c4c07915391026a3c84650a1a442c73a4385a5163a0a079c44f08aa382a04fce5b013e3db41c28d9b07ca3b841ed8f1907d23774b3a87b10fa63a847b386090fe61f8402b8efb1eb203cc21b83b703263cc40b88f48870b027c7b695f1081103ce29a9682813f027c72d40f1807a0ab204fc0f1124e3b8404f8efb075a3ac402b409f81e637744938ee101e214bc1c296830432087c78c8e89013e3d9a1c2c0f31bba096c078803509b60e1478c80752c950e160788d6b122d015e26d84d900ae0eb41c940f38fb23d9c4938ee101e2135c079861504323a241c291d91d4a3d241db875b0b11249e3ec8f670a7603c430a85c7122f086474447d9843e03c66cd80f51b3603c47b3947308133b847ac815708863d22078c0f11dc2086c20440f19eb203c46ee825b0e0a135c0ce81a50df61354370818109a2208440f87670fb221040508e57120731b42d6440988123a22078c0f10b130f7478c40f1808a03c426d84d709b216241e387f30fc2584c40c8efb00a6017c1cc854b1d1123ae1af8b9291ab4e74b5048d19072)))) (q (q (ReplayFast.packedGroup 6 0x1c44355402d9a1a268485940098e9e50da000c00102e200b2000c0011c6600047778001007600b41f38ebb00860024775809f1df20164350853900a63b9c31480f32d22196c77286d5058e09646d44053800200ec1f384371d7500b600080531dea113c0164053805a014c07f84091dad014e016800900a61f6479e4053829e014c7a784511c21014e02c814f0d4a00b41dc805300ae10fc21b8e0a80af00b41dc838480a7136c26c846519e6100424c402d801200b40298d85029e36242288d5c80a7014c004800102ae3baa016c02d02ae00ec02c90791ae500b600480591d961504004803b1be23b2a004c0090059014e143803a805b000401d802d01fe00ec02982871ae5014e07f805900ae3b5c35180590c2a014a032c1dd28b5015e07f8408805b0f9c75d40098012078c02b81df00ca00ec0258059000e041c01682e304a9019601d80590c524c1404080830a45015e01d805928da012c032810300ae06a40c381dd2d3600ec26a83dd272a558a032c03b000e041c0258001010200b403284431ddd015e01d805900ae06cc17188cc80af016431485232609014e29c85510af1011e034801d009606140c38872801310c42218f208003014c07f80011d963b4415687f30fc2011c2238df4800300ec1ee809f00a600043f187f500120ea47a196771e09002602b80091e09015e3f187f509b6135cb3d84f9078d00262218f08800300ec1ee805309b6135c26c80570a8e023c1d483930722002400084f707121f4c3d883c91afa0e9c7384053875e027c02983971ea605342288e1680a7014c1d783ad075603cc05083b10a8e1f8c3fa96771afa3c240a6819c8763359c73f814d08a2379a1d7c05907561a8429c80ff055a1fcc3f085472676399a1d5c05302ae0ebc1d583ad1b1d0ebe07f875a872f03fc1cb809f1db90e5e02983ad013e36521c2c0f31dfe0e5c1c28e3c872f00ec1f48f2c870b59dc3f88e5686cf1a8457f42ad80760fa41ee84491db9014e02980ff007601641f483dd1dba3afcb3b87f30fc2151c7418e671cf63b5a029c0530fc61d443fa87d31cae027c72a96771cae38e4079c3dd0075014e01d84db09b20e4c029881909b613641c8854500b2214c07940ff87ce00ea023c5471cce011c01d83b1074e35ca050ce7b00b1027e1f4803a811f00ec6c283a71cf100ee01d80a108a20e5c79b843f1e42023c777809f070a3d3a04fc03b014211441cb8f37087e3c840478eef00b218a404f85390d421b6432d85ff058e0ab407f87e70f1a4a1c72440ff80b2151c73d8e7e81430e5c050803b00b2382c70384371c02023c6fc83851c220d9c40e87510a8e39ec6f3408f811e03fa1c2c03b0a4e027c01e83ab070a0e221b3c0590142382c1cb8e0709ae135436c86d506ce13421cbc0a103c600ea07fc0a1007603fc0f1c44b0886382a07fc0a1007603fc784819d88a237f207fc19d01fe13cc04f96750f621f4c050803b00b20ebc70584371c02078c70885271d425a0c6ae83ab072e37e20f1c0ff03c601621d7c0ff00760164228843f1e420ebc7a781e383c6124cae943af81fe13cc01d80590a4e3a847978d8907563bbc1cbc465298e0fec1bd41e38c5213c429c86d90d424e5436282410afa119c301419d814200ec79b84511c0d03fe0ce84db0806135407f83671669069629e86e70b6e15541f0419d80f203fc382819d034a1bec26a81e306cf028404f817b0302382a156c0a10076385c2288f5281ff0644050c0a100760e1c07f83ec83c72cac51b8c6d168d03fe02c82ad01fe0b8c84f40ff80b20ab4314930501fe078c050803b070e136c26a86c5272a06cc1f6853d0dce172c2db8acb000e3d1c1f087c1114e1484b3585df029a2eac8cf8cf6855b02840f180ff055a00ec1c38059290612cc1f687090e2a3c0c44e42ada796135426c8cad290644d469d8341167503fe0f184d709aa136c69284d91a5e0164a3686390e0a1c0c37d8f031a8203fc23d8d070806306c69f40ff83c6135426b84d91a5e0164a368f031a82028404f92732472341c2468f051e3a3abcb3a880701fd078e02c84db09ae13640ef840103c651b468d8f03092604cc75192eb0cee236c79c95d10cb1078e02c840103be078c3149305092604cc47988db13c21964ae88f391d71078e050840127960764a4184b3055a1c4c24992ea81430284200805905c6078a156c4db09b22ccc69183411951078e050805909b6136412a81e300f23ae44798aa519e6348432c840b01a6123468f8929199109560ec92c283c723cc1cb40a180b20b8c12a80790826028426b84d509b634941ed81e300b231341568d2b0cb23a9c1a98495122646e459a84ad0e310ab639e8b5a81430f6c0f1825509aa136c26b8d2507a633dc0a784db09aa279402c888b0f7634a47a3848d0a723d0c77580a11e79095602c8255079e51b212ac3f703c63a8c1e783f703c600ec26b84d508060f4469f880f09ae13546838a01070e01643378f471a82053429c856b1e4e54d20f1c4d709b2135468e83cf1a5d05f600387c0820728240f140a1813e00ec01e83ab055900ee04f81030076028402c83d907ca05f4a3b805907e60d9c6fe8e1704aa37821b3c0590a82496c00a83671e12392412a8f5286cf0164223843b06ce0fe431492ff087a11941d783b32d1e09546be443d9e0a) (q (ReplayFast.packedGroup 6 0x134608a895685d706d4175446f836a16ea085c10b08dd00e63398038833b1cdc2684089811206721c2c0430709169e0da85a6841706d410540b1837602c229ec40f0a7917862808ac68bbf092443545a1800e16822e4ca07053d05b63a0816c8b8f0b1c50b41f183e222822e0d237157d0de61bc87528b7f092444640a384a6028a03fc07f038516f62728cfc8b6f0db44bb42eb83520baa168c0071e9507be0f782d08b670eac4a145a78352186a105c1a9041502c60d580b0886f169c86490ad086e42fa2d3d61708a2539a2cac2c505c911be23789752c81164e00593ff0225164613a82450d860b822bed42902c626fa1cbc39704ae2b5a0d3c1d908fd02a614f80a90e82064c0b081a726321044271827e81530a7c3a094192af2064420880a904fd15e63f290528aeb066c6628345165d15760e481cd144d155676a923926051546012854f8466099a2a3c6a30d5a51cc2a2c14b00b100de33685750bc100c601b8dcb1f3e00c480f40f581ea01da042c007010a104a01ccebd203e00e483b453d8bca178ca6a45278d425a42239c4730496095c820439d873a24742478a748a43146c7e3912a8a37096483844fb95f6433a042c0af010913e668c8355165d13de2e4819a89c716549ad88af25f209d44e581c289c316c43dd44db8c161ea226cc19b16e223a45b544d7827a051c0d744d59582038c58e428b8516104a033c06704cd00fe0218e9a8067010401f803289a31ccc3968d50895b22bc44d447795462a2c1a68a2e889f043ca754449857a3ee4160436986d2485422990be80130b1c004443d86e61d32127d11b049e461a21dc2d505ae044a21cc24f21a9035606a84ee834b20cc373854903490e761ce8db8886310a4172442f8a9e13ea204c71f02d222621fdc29f046e0a7201ec1d727b900de01e803700863dc21f0c6010bcd040ea0c810302c10c86671833119610b6e119829e85771ccc0c3c0c9118505be39f93ce811b02349848fdd08963fd2046cf891f2210c47c7408587b20ffa029cb631896169462340478fd239f2002c30d000900ee3478bb2800b011c1f383fb0c2a001401d86a50d3e014c1878c5680770c3c1d38607008a00141fd840f007601dc850403b881e0aec0428045000e01dc24f87f9011d00161fd83e7008e1d0c20780070c0e00ec0229279103202fc24f888b00b6074c46581c3000a232201dc30f061a011c1f383dd08160fec30a8e0d0c0e00ec217860f0e86001c2a1808d030e05bc4f490a910b505be00384e107c205bc11e875e830f183c3a180070a8602347068187036a09cc192885a830f183c3a1840f0a8610bc4c2816f0e465a0434f88890c6e50dc3d5416f800e1c4c0b789d880cf061c466403b8e86185430783e707f6150c1ee80470806103c303803b04e227a435782770e86222c0aa82db11fd00ee706847707f216c4185830506e2300403386f105c23a34108803b0642268482a44058d4a1a7a1fdc28f04be185405e83dd07ce183c3a183fb0de2150c4f486af029e0c3463243fb851e185405e840b07ba0f9c02380530d4a0c341fd8025275207848ad8e6a87f70c3485943f980c640821e4d3192d410206040806887631874172429b803a164a023c74307ce100c023829b003a0ec43528495029e27cc42a88c887630ec4201804721361a8c143863685370a1c84d92fd0c6e12541d04047850e0a6c23d800707620c3418786a300a642cc0e98f7f0156056475380470b810a6e23d840308161d0c1d886a300a60c34187869307921c5414d8ea7073d0a6e75391b90536456a1e4c743078f181c17043b18806185445143af876a0eec4cd43ab91fa44321cbcf8104b23dc21c9d56b0d150e4651d834d15790e1601a95c0837306e45578ab109822ada1b4c4390876044a18eca3f16d62d4c0e7848f209239f2179c8690cb10aee0429420855b412c14c424d93b627220f4c0230576091a0f1c46b0cf90676139823e82c718ac0ce865303c60b0c0b18da70eb1078e0f1923918be067432985030c56051c179888f049a3d8a0f1c16718be0674329850303a64ae412688e51e55067607f8e6c83271b94373810305c216f42e5896d0bde01e40ec8aaa8207040c77181718c1e2c22081c6250a7a196c07fc64d01fe1b9400381030b66187c2de410381fe1b943ab80ff0c8e193408180790b960a62081c26903d2164207fc77b01fe02f407f81d300f21a4c91b81032d1a13142028266820748dc07f8a0b03a61a4c39d8b5b000e191c326859105c20c743618191246a063c0a580f302ca083487e40ff861e074c34980070c8e193439d80ff0456383428d84c505c20c740c8943525ae03ca07fc6a300a608aa079c13d0bf102a6a0589d88003000443240a1800220d204fc54d06d1023e0e988af0e3901664cb895512ae064c86140579d82344c2678b2a80a7193400386470a361a4c448874300ae2764327860f0eae1b1418e84c50d4a0c3c70680531be2016445e869f04ee01a44138f7f2d4101a609e8147119901662ae8ac504fe18b4a3693c280a7183c3a1840f000e146c02940578c9a103c00386470a361a94349860f0e86193c142830700ae0114b0994671179015e4798007051e0a1428d889100ae4d7405488270c6e122458640579be21a7c05e882680a7001c02296131032017c45e403b85ee) (ReplayFast.packedGroup 6 0x764044866703150226ad2833118e1007e08f811b05fe0c2403c801f011201d453c408980f207643338075152615c41588731270e029452c819710ae1ed417781ff1266010e03381d300f202a439e83e12942040c2088191129a261200fc11f02360bfc184806703b2074c03c8043152631dc2b886670112088c3ca878f0f261dbc3da885d01ca56ac3448393012a0a8431c9589003d022608f830903b20bfc0218c770ae2325c03c8a9300ce074c0ff8089054e04840c28985031a0622044c1d900860c2417f8c77136226d403c8a93011e049c044881b040a07fc08f85710132046c0ad82c700ce05dc0c785850b2e1e043bc811909f5063e03c8245133e49e431786368313046c0c4418d858a144c443412783b2010c18482ff18ee08045f5811f0ae2325c03c8a930236019c0e986190552049c1628189903646ac0ab8fd6824f036c0938ccc813302640fa80e51b4208920c2c7b90ede06120adc57103ee08943ca87930f8a2174a6c85310d11049e15486b9024e056c0c2c0e5012a06b20adc76b0ed21e443de822504960c6a093c19f032a0bb410b92d8811f0c2403c81ff02b5010e08f811b05fe0c2403c8731024e29fc53c88930ae2199c15880a5270e296442f885710c2065c3e287b50f2e0bb417794d9077e048411282a903fe081429a8043071a412c546838f151e04cc047815b930a019c208408f870e046c18682c700ce074c0bb88af048a07acb3487730232023c85841278e62073c79483df06be31d42018c78823f046c186830903b201e408f8a9700ea049c0ad41658b2209fa0adcce9152e180c96c875d19a1049e0ec8ce900f2180c3b6882b09d20dfc25e8320823f5694093411b861a0c2408d811f0912019c0e980790f4e07642468ce9024f0cc46594121854e049c176411f88f6019c0ec81d328b611fa08dc1d9162503662b881da811f055c033838705fe254491f808f01b203cea598f9481b30ee409d408fa1060ed41dc907f02ae3e0a045d08520e641d483d83150799021e0cd84df09162602040c067228101a60c48067823e01a4045828f010e019c05e806880d71d045ad4067a46a01a40458281024201a41b581b300ce01e4003811f06d618840b2806b011602041818069051e0c3c0ec825f2a9a31549f88513029e052c1b985c1228e19f2040c069011601ac08d811f03a602f41338281011e3acc0408246811f142c287408b80d2047c045808f010f58bc043408f811604f4034808f0236047c090807923622854033408b827a01a404780bd0236047c09081d3011626ac92d85010a0615ec3e88066811704f4034808f017a04840e980070b860fb406c871101160daa06cc5c3036a05a45a08066811f023c0ec807901b224c414e40d9811e01a43078662811f023c1f980d8811f023c03481d9023e046c0e9888302d2098403581210de2036498d814b24b6141477b82af074903660e9811b00d2047c0478883046a06140b48261000e18840d9823702b60fb49b2814b00d902be2a38580811f01a412f81d31eb601a4047807907f6063c0b48503023e496c5a0408f84c6165c7ad408191060bdc457406b810201e4003811b023e059c1b580af00d601a414e860f011e02f413d8266811f1dec0908079010201ac188811b023e059c09e814b029e07640e9808f08fe51bc31b408f9d1621d48ab408180f2001c08d811f02ce0dac057806903b20a3c209406b80d2059c08d811f0242074c0ad95972506239436589f480d3064c0798303010201a40b3855480d303cc1b981d301023944187814b029e064c09e81210236047c0ec800701b20dac034845f0de20594abc89a70206544c348886725d6023c4f190fd00d61a7c5ce8b9f16fe2e844058ba481b303cc181812100f20dcc0e980811ca20c3c0a5814f032604f408d811f000e06d40ad80af0e3e48cc37890212af2269c081818d0d2211e40d38636810303cc1b98303061e052c0a781930242046c08f81d903a603640ad808112d901fe0da827d121e01fa040c15b036a1c7c91a808103aa1e7c28c85a9090507569ff81d528fa18548c641d58cb21364589896e81b303cc18781210cb20dcc181814f032604f408d81d903a60dac034888f02d24ffc06c8e8d0812278c13c81d513d61aa46c8921d08e21c3a06cc36b02d2048403480f3061e19640a5819303b203644f181d513d6129a06cc14b027a047c03c800708be01b4079830303a6223c1b5816902ca0dcc187814f023607640478627203a144c2ce82890d5219f406c841281e7064c09e81210236047c0e98079000e38340ad80f300d2223c22780cd0891113e0c9844f01fe1bc2227c13d03a6046c08f8e0d02b6223c090885a8893186c4c24193832604f408d811f0b2e023a0c9c0070f5e0dcc22481930c1e25b407986ed25ae171425444498f5e11cc187812106061e7c1b9811b0892052c08a81d30dd2136c4f58593089e0a2420482af143a0dd2227c1210dd2053c08d811f12da39d40ad836b089e0f941734473823e58bc3d789790296053c18781210236047c0ec828902b616041b580690b9a05a450c8473077a12f46c1461b8236047c04792ef07da140c92d403b8d3e00ea304cc39066a30a2301c1d1039e2a5a19dc25d067517fe3638bce86870d141a189188bf3032429b45e78d9e246a2ddc1b305ed))) (q (ReplayFast.packedGroup 6 0xc547ce821f03eb086c7d841b782ae01dc3d98b131bfd021e187830306120a3c03f82890e9207742ad84dd27320644196891880ff098c147808703ba0c243a4830300f20c3c205824f286e07d49a489190512236403f815715fe06da131c07f028a055c0438303061e0a2414781dd04c63a340d788af2cd2177a03fc08708160c2414782890e920c0c18781dd055201fc0ac93c328b60aac2dd86010c160024387863680ff0774187830306120a3c017840b0552021c144874900f2050493c80770a52584c2df81b500fe18041f580090e1d0aa603c82a8855723dc9e1945b0e1e002430289ce810f0aac2058309051e00bc1448303061e077403c808703e2437c496869528b64244a1b824f0e1e0fa4347408780f2001c7bf81d50a5206d40b3832b0c4e50dc12783e90d1e1bc404342ab88160c24147802f05120c0c18781dd00f205142a680bf2c3a01e42a680bf000e248c0e1832b0c4e05a4a1b824f07d21bc426186f2836f1aec16c82e902f63fec10e8f82822b0c3c57f402f851e0c24181830f03ba01e40098015005e052c0a0804502ae04540db840b0553093c5898964849f239c0cd41b78e920c2418781b70487181415541b7802a0c0c3d981dd061e0c24147801305120044107802f02960504022811502ae13740db83a3048637fca768eb91625090e0cd8b63106e12342b89162836f01e42038b131bfe093a08ac15705121d242df81150c1e4e044f141158c1e01fe4f181b7203a090c03f96690012066c340852080a30b140cd402f822a0a24181828f061e00bc307805113c6135cb3489ce80a30c3c14483030022083c017814f051e2bfc31b840b162500be187830306121d2400a811500a201e4147802f0c0e243c4339436805f0a242f9860f005e0aa2162cb63106e26242b88fba85530a2420589cf049d00be008820f005e004cb34824313c620dc4c48fbd1f5e43547cc411587d20452153c60106120c3c003856709ba147a08ac115009601942498133051e0a241818011002a1d24184830f03ba01e4303890f054e50dc2b384dd0a922f3ca0c86c50856277c23c42a795fe012c008820f049e46342fa8d590c4e24bc12c85132616500c28341158816012c147828906060044107801506120c3c0ee8079093211fc97493c312c6424431b81150c161a3a08ac8ef0c6e37fc2b08114849f066c4c4831d16c504560cd9167147e2dacabb8b6281f3189c44081ae81630a243a4830303ba18442dd81d50035023629a825b250e231c3c5800d0eca4fe2020c0410ef22d5c228844b011a46a40ab877908aa01045ab808d0016046407c843f089611448d48fd5234e18a4a5d93a308ce43dc10f8219235e450c29385390d424cc43628ac8811b01043bc811901f202c4566824f0162114404685391f4d0236058898f049e02c40208779023203e421f844b022a0e1c153808d222a08645669158854f093c0588451089604541c38ffd128208648b082df11a5093e05880410ef2046407c844b08a21e3408a8387049e4e8c0ab89411aa60a9c12c824b2436462475683e327510a9e12b905c849f10fc225845102ae4822058c0b102ae0aa2058c78d0ef20aa40208119001a10fc22a84510ece02c46a9911b049e47647d6424f91a60bc4471903304be0a9a058c7790552010408c80f9087e112c22a8115070e02c422691cb0aa60bc497d82710d5a4d0c12792168163092431a84290162119423382ed05ee0c6c70682c504e60bfc2d3862e858b55ec31a82c50d790c6e1b9837105fa12b447142f7885218d4160830309263cca176d1d922010b1617f913885530e1c26842a7a7f241a2150c2a122523f5a150c3ad0772468213ec3dd07fd098e30789e284c3019c01e41f583ea1b32122c74103ae1c1a10bc77b061a3432102c5d50e6a507a0fbc2dd031507d615e853d115107c637e942083d72d840cd8b6b27f62d8a0eac0672d4106b60a8927900ee05d445641a78b3a241a0cfcc5d169211f459e4195800e3f020c9c39f07421434b3c418b820a019c09140ed80f20a7c0c58919061e2f1c0ec8bc100ce03b45da803d024e2e140b4880b1775062e03c8a5101da2ed40c98bc9032a034c4798b9517462f1ca7686650315065603c8a51038e03b45da8bc1099611f4274882910b206541848b6d06060c3c334819f178d06565e085af1729064e0c9834d172903b60ca8bc101da0c3c0ca8bc103b224640d38b6d022e03b45e38643035a044c0698566835b06545e08bc700f2124c528814b0b022e8c7a2848d1c95069e18480ed83b203b4249816e833f190c343419580f22944492830f178e0c0c5bd835f1745064e184835316d9063e03393dc831b4b344e941898e563eb20c2c56d0efe0dbc380969682b705a4093c0670eb1048603c8147027a257a08fc07903b22a4c06c80950102330403a80e50ed61e4408f8ce90ae22e4c00f822503e630da08fc0d900f2047c05e829e823f001406c411b882a3c0a06cc067032102a62848d18813355f4304408f85ba04142d481f0803f0bfc186830903b201e408d801f01b2023c04c8a4f14a6275c5204099ab4a2f0c0a48b78811f29145ba88eb172d007e03381d327ba007a044c075008d007e08d82ff03b201e408f801f0112023c3e488592b4a29ec2b88016811f4d841988a848113007c08f811b05fe) (q (ReplayFast.packedGroup 6 0xe96201840b1a260e941d68d0508fa56921d6ccfb026612541958d8100de075476043a5839a34641b787cd105a102c689848b2891068e0e781a303b233021c9c39301f201e4184830d05fe2a7c6618d1518fa073474287c90f9a203441683ad165a20bc68789fd03be0a4c46d8d0908f6124c1d243ad80ce450458443a587e234021c9c393165a311c03c81d903a62a7c68781cf074a0c3c1818d1518fa190c2458e690cce345c343874110be394441688011a110e961c9829f16590e4e623834519860ce465180f906a63b0c68b437f8c5601e4181955900ee44f21acd42902c61bc20a1c1e11f4d03be077814328410cc6139823310990cae0e7934125b10ca61b983090606243a0e1c5bb021a070a190c2ff068e311214fc07900ce450414f431d9a6e11fa114c06728e1068e0e381cd1629042e7f69533077252b2014c42900510426539897f01d902160a3804f810a5214042814f07e63aa4186819500ce0c3c027830711e601e4324829f10da104c08483d901b608d4259810186d604040ba4109863a104a042c8f300f219240848283009201dc20985ef010904261878079053e45041878079053e192418680f902121a9437883e70aa104261878079053e1924186804f060e23cc974815928b64a0c20983d907ce16e4932883b021612d47d3832d045254e456a81a2809f04240828067009e0c34091431d87b21472084c31d06420c1c084830d252e00a2084c30702121eca190c3d9092a10a418e810906520c843bd830d060e22a2194c4b3061a49da190c3d900f223cc209831d061e0c1c31785f10a390c7603c88f30826036c324431b8046004c46b8235053d0c562198f8a84633b1c1189042855f055c02c413588360b1c09a82ae85ef15bc6c142f3936e059c42d428da39a0a3412d835685df14ec2bf418b809e062a117c52f03f907de178837106e6236203dc04b03ed003e03d800f045d0bb69cd941d26c50b6e0ed8bb307be2e4cad6919103b50b6629990c8858b01dc294927902e90abe169823111e90aae1c281fc8553184c01442a78e8e4f3a14cca031d3a3a12135c25f026d098e0e681c91471090e2ea8242849f175495a93bc806700cc83b424da8321312121c72f0bf5088e4b082e7020e01620f6c3b1062107a617e8594837707a432841b781f23b0a0d7c0c90baa1ca463641a58dea1bfc2fd41a395ee12f457a419580ce1f52090c067024105c65f295a517e505966fd910112a2115422994ad220226944a840f980f2059407c85cb0c1e22da0b2cf7902e2059407c860f11e61ea403c83e5053e357c181814f0b8e47ca0b2c0f90c1e23cc70f40f981f2183c03c8f79053e104c1ed83030b7105863a78f3481f33de403c860f053e0dc41b98299000e0f6c209926501b640d42f7859702c205140e188af09c6069c07c846b0d3239d4181867c82c301e4307829f05320f9420990350b2e17bc06d83db24ca0dcc0b080070a7e384c0d280f9032a008c28685b512c105863058a2b00f257342c088dd0f520ff43638517055a104a09ec0cf0d8e26da07cc5c5034a07b40b08df702c902fe07f860f0de102c616d9034810f019c44f405183be124ca2d402f8c1e01fc033828f03ba01e409e895f029e052c184874906060c3c01780870162090c91c89e312320a240288659267e1d544f18919067218dc2468b86816301fc0a7828906120c0c1878211016225aa043c11506120a3c03f806703ba01e409e895f005e278c0a582890e920c0c187808706060c24144807f00ce4b0c107408780a20abc303893e805f01fc033828f03ba04f4184802f05120c0c26b86270a26167491d8329036a149203fc1a3010e183c03f868f13c60f9c379844315d901fe30781dd06060c2403f81a301f202fc2b08087051e0a2418781af0366050449789ce834702fc043807f05120a3c1848303061e07740ab8145034606be98581ae8347183c1448383043a093426e821081f301e43d98f2b00ee4f0a05fc30f00fe0c2414782890606077403c80bf0f66522c315812d00ee056479d930b0d8e229205fc0bf061e2bfc79a40bf861e0c240cd808700fe18e4144830300f202fc5348c1517a6199c063820101f21a1442b8861256e1e5c135824b044103e618480bf061e066c39387311896034c62240bf861e0c240cd808700fe18e40178289060603e405f830300f20c24531828914ae0804187819b0cce021c03f874903ba215c43092b70f6a1e5c9b9944705de088c5358a6d034601bc2f1826b05e6089c2ad82a7231903e60cd863900ea03e40db82230f2621743428667037506de07c819b0c72093c5e6835f083e06da127c075018e08040dd885f0ede197c57581d90a6e30620ddc07928ba1a143448c170cc211ec03296130f7503e60cd86390e4e1cc407c81b70402307c0698c18836f2f740698bd681f301d4111879310ba02fe2468688810f01fc04381dd017e236c2b340bf80fe021c18480d31e75021e03f8309061e196403c830f06060c24147824f00fe077404388ef017e06ec0a28760817f0c3c147808711de01e41818309049e01fc144874903ba03e48f584991bfd021e36a8079061e0c0c184828f049e01fc01782890e9207741b68133036e021c9f184dd2616156c153854d2732356405f910723d605dc79a83750bea35dc42287c306b2) (ReplayFast.packedGroup 6 0x27e002809e8aa7214444a453f9656026c2c444d58396071c227438581c62b041c284d48a7b105c0ea4539aa465922287c50f174908fe2c8823e8a6b19bc24f42bf857a35e415f45338ada22543808cae870b073414d403f85fa0a041074033807e0e14019453181fe4c2a04fc077017d01e603c809e844f01e4113431d80f221da084c0790211001e003831c863701e418d426380f2098a162c079058902c603c80b08a5301e430141f180f207c225cc0070971149e03c855c813b001c04e452580f24c7226ac07909a911de03c847687f701e41fd428b80f20a2a1c8c079072106e603c81b8855b01e415640fb80f203ea28fc0791309147600388b08a2f01e42e4442780f2109a289c0790ac5037603c80dc8a1f01e4375450980f236b213dc07904f513fe03c890089f701e428e44e380f2437a26fc07912bd136e03c893689b301e486044d780f242aa268c0791801131603c8720897f001c2fe44b380f249e2258c007129d038e03c80e2895f001c32044ad800e17b2254c0790a51129e03c952c893f001c346448380f236aa209c079082511e603c8a6488e701e453b446f80f2299a235c07914d1119e03c8a6288cb01e4538445f80f22952229c079147d113e03c8a4e889b01e4522444980f2294a219c079148110ae03c8a84884b01e4521441f80f229fa20dc0791449104603c8a60881f01e452c440980f22972203c079154d0ff603c8ab487f301e454543f180f22a8a1f5c079148d0f8e03c8ab287c301e454a43cd80f229ca1d9c07914f50ec603c8a34875b01e455043a980f2297a1d2c079144d0dee03c8a7c864301e451642b380f228e2150c07914510a7603c8a3a853701e451b426d80f228ba135c0791571087603c8aba83ab01e454741c380f22a4a0dec079152d06b603c8a32831b01e4518417180f228f2087c079156d03f603c8a9881ef01e454840df923a5a740d840cd991216644ec40b997522f0a05bc6c90a4102ae85880b707520ed485a409f84e216c414e82fd06e20dcc2f58557038500ee30786f1013e0f9c01d409f81561cf4307840f008a05440458b5b0589022e30785fe8077022c30a8005017e1cf4201803b0c1e02e42809579179e102c363809e817f00bc188409f881e01dc04f83a3053612c204fc69f060612640a28155143612bc04f40b98116001439e860f2af222fa045c0ab00761cf436a840f000e183c163864f0bd2194c3258df10612185417182df0806102c5e7824d2832383412f83dd0d8a1b1c12480ad035a02e445e80bf0c1e441c2f985f51f4e18dc2d688450f1a111c155808b20ed02fe207900702aa0dec30785f30bea0dd49808385087102e66f8800721360fe405c80df0c5e043cae340b9a99e1a7c18e8425056502ae01d80bd008700bc706403b8c1e103c2f2800505120a140908043007602e405581d311aa14a41d3824d037902ae01d80b9000e183c055849f0afa1cf414281210bca0f9c2a48653179e0934a0c8411116609ac0b8403b8086183c27e8285024217941f3840b05120014201840f21be07c405f85ff179e0934a0c86c504d62ec49e192eb04fe11fc9dc803a817f103c0f890df18021cf4188813100ee1a7c84d878920721b0c2f040438bca102c14280050806103c0218c0121be033484d892b01fa02fa066c0430c1e13f41448157050a0f9c20585ff179e0934362826b1f4e46341b1959b0b5e2462021c40b050a0a240028163019a010c1888a4b01ed033600280b9000e183c14480ab093e0a1413b8271179e093406684b902e34b5c22f40cd819a117a07ec6c501bf4e8cae340bf8e7a0b84525878481270a848cd919707663f3a03bc40b0126020403b802f1716024c17f8c2f017e0cdc64840bf985e2e2c307857d187d024e017807719822c54049876d10560c1c10980be812701dc58a8079151633042018cbb1856026c5c584d501260c1c17f8213198a30bc1428be5017e209495b9373043a2d5205fcc852669024e03c8a8b25b2100c65d4077881601dc17f8c4500ee024c201807900ee076454e836d060e084c0988cf710fe01bc0ea847b064207641b682131a2605c407e4077860e56946c080bf09ca183c03c80df00ee0bfcabc847b0e7a224417086c50b7a49cc201818c80ef1cf4307857d0c0e0b84360847b000e04c40e981d524f201dc32883a708fe160c237927281bf02fc3079418817f04c413680790e720744272836f2b4a037c3e6847b105a075403780bf084e21fc20183ac817f09b409895a508f6075403c8739044e360425f80df00ce139474580bf050e51c42018cf484db139402b8d8081bf00142728d8101be23e46c04227874a2a8a06fc22900ad02fe099807907de104c39c847b06da037c05f887f00de0754142891c81bf01e42458aa0817f037c1f7841308f609b405f860f08f6089c1c694190f7509b606f83ef08260e942648d80817f02fc30a866f09fe181c3ab8d810d8a132c25e8b28844f07341b787cd10064f342458bf482e307341b6836f0f8e4adc3e688032b4a33dc06488c3012a05c45d9809b01b22caa0b8c0c9050a05c42ee93cd04da59549b9838d044e31ec0ff8e8705fe286c09c8d4725e503f620580fc875b33e467b85d919e503f60e6836d06de1f2442c87b708fe56946888cf719fe1dd407e887f1e66087417f944718f5))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac406781ef0806102c0ff909b0d3e01dc113891d050a08440d5966b013a3604b03409d823a3302047c6150e861abc336866b006e00ec20188a30d3e5a0430380050c1e00c404e85430b0a001430785f300b2023c98291cd051a0d5c2d58f7518dd00ee25980370c2a181c20180050c1e0fb401d83630eae242c1c8c30d0da200921b1c037000a183c1f6861500761d0c04e830d0296167c63241ef806e18543a1840b000a183c1f6803b03de02741e981e083df181c01b8757061a15f4002860f07da166c142817507aa1b44a074175800a183c0ba403b819e2b4a01bc6070e8603fc01b85490a82176a01bc30d0e8618543388ea9006e03fc20580050c1e42cc1798a4922b618da01bc6070e860014259830d01ea237c34b804905060c1c0a58151121e00dc02d853501fe00ec48f81ef05510b3636e81899f5a0b340c44327872206f218bc0050c1e0f1a173c0050c1e273214fc0c501d1048e002829f0d6900ee002860f04ce147a01ac2e505fe0baa002c03502ae01fc002803507ce1512002c00515fe00ec01a828707ce0e9c0a580ab024639742288e6a8247111c225959e807700d40228525096600bc201840b000a0a1c01d90b30362048c16f832708fe1c4c24f41e98f7e07a201ac6150069089e6638d130e72089a044d0630ded012e2c19218806b102c03f804b05fe0c34017803b07ce100c0448035123a06c4b0381230afe0c5c25084851f4e360465e8285247e138201ac07f00960bfc18682c7005e00ec30785f30d3e16cc91f85f50c6e56cc12c839d075e16b412f884506ea1e3421c8d53006a3f8a044c04b07ce11ec20183dd00fe0bfc186802f00760254091809f08f607849d48f57098a0224ab14123812a084c0d8960708ee15fcad284a106c632ea04fd1770215012e017803b009611ec002807f0816027c01288ed09b235242bf85712b4a01d44c590048097012c2c883e700b1012e2c8804b00ce048c08383e705cd164601d80050cb106e625080750371160e7fe821f22390a7e0b9829e87771524b4f4397872e0eec47b4581823e2c722bfc3dd275115f607f89b68af7288c49282710cc5158ea1b857b05ea0b1c2b192cd2af61b440c785308af70b1c94b856388760c52298c9251cc6288a295c34d0319095e84d91b904fd04660bd87770eca449c08c400d84ae05ec6e7800d118d1476021896c8457099c1154509843e4542237c52b0c764a2218dcaff0d3d0b860588a22854f23cc15385812431093e24993ce835f0e8461c8c2f05c211bc0f58aef038e06bc61781eb15de0b841d08c3901fe066c2b5824f2cde30da127c46f063630bc07f819b05c20e8461c872f0ad6025407c80c9056a0fb41e1824e863730bc17083a11872142428e80ff033605bc249831a8a3b30bc23781eb15de071c1d08c3905c206be0d78c3c8a1307ac577846f074230e417080c9186e1cd427dc4cb128d0c6eb168c3285c330c427d83a1187230bc07f8c3d03d62bbc2008c3705c20c6c9f78bd1104a4994409828b07864edc61a44fb986211bc0f58aef038e30bc27d819b074230e42008c3708321bfc0f58aef01b617bc1d08c39185e1cbc2008c3705c20a2c1ff8c3507861b8a27dc19b074230e42378bd10bae07ac57781c70832100461b44ad8ada12466c594c10e0212421d0c40b074230f42378c370a1207ac5778c2f27de20ac3b68403278e30c21d0c40b185e30dc23780ff0336100c2fc8c3086c703244a342e1987215bc170431b986e11bc39a85092c790b8661b846f18720e3439a850900ea1224960412b8e020082080c41307b2499207fc0f90de2033e27e830f11e603fc067841281ff1a9407c873b0dde033c32686c70d8a040411a8df1124a0b843268df101f21834095864f01fe3e9c31b83630ac62c3211ac01327c5040607c80cf04560c1c3248101046a13ec1ee82668203033c11583070c9204042dc83dd0c190406256812b02024f0c06785170a610406067864f01fe1cec07c8147061e0c1c11595790dde15ec36386c50c920c6c1d080db02010e8632780ff019e03e40a3869304560c1c2bd95790e761bbc36289a71e06193428e855f25860e822bdd2c3041e183413b88aa8a6304ac32780ff0e7603e437786c707da24241fb869f061e209a067c60f0e761bbc36286c7007600bc32780ff0a620a7c13380ce8a63183c39d86ef0d8e00bc32780ff27c6004c067860f0e761bbc363803b050a0b82095c6a501f255e4095413d82a2013a095d4770c9e1d5c36280ff01f20c3c09e812b007605d614f8266825703fc327814b0e760c1c3ab86c70d9a1b1407a84b3061e296c0ba88f30c923c0c40b81531bfe2c3406d8531025514f629e80f68ac7193c07f836d0912209a298d5a50c9e03fc24485af15e1094e3078252841314c410441a3839a068a126c60f04991576363886c835706ac2dd455b8c1e2f3a09fc067027d155607c86f08aa303e4969435981f20d62257c25f204501ae07c806a825704ac237445b81f24ff21e3c249139d0bce2a889b685c31b94a0841e383c60b82129c4af0b41000e1298002853f183c5a040af80fe4f8449280af00d107ae03f829e83a7100c22d407f80ce45040338191007601fa0c7c617078d049e07c81eb03361c3c2b889d480ff019c03f8127003e074c0c789ba824f019c03f82f3024d) (ReplayFast.packedGroup 6 0x14170413d800a04f2080c005020101e6002807885cf00141c94085800a0212027c005009d04260028108859f001417b4263800a098a058c005016102a600280a88133001404c40ed800a03b20cec0050339035600280d4859b001421e42bf800a0fea145c00505150ab600282ac80a7001402941e7800a079a07dc00501f50aee00283bc856700144ca428f800a145a146c0051a790a260028d82850b001469940d1800a034213dc0051de109ae0028f4484b700142db4253800a3fc2126c0051e45091e0028716847f0014722423d800a2c3a103c005040d08ee0028b4e84730014aab4235800a3df2113c00508250876002874c8437001457c4213800a2fb20fec00517b107be0028c4e83db001466741e1800a2d1a0edc0051915074e00283e2837f00141f041ab800a0f320c7c0050565061e0028b1e82fb001463c4175800a33b2098c00518c5049e0028ce68247001464c410d800a3382085c005181d0376002826a817f001410e40b9800a31aa055c0051811029e0028ae4813b00146a24093800a352a047c005191d022e0028cd880ff00145a64077800a33ba030c0051a99012e0028d2c806f00145114035800a2492018ced50e820c0c366402f800a1922003c189000e18da009c2f1057d000e37b89510216049449c809302fe000a005c2c90015001e7d1847b062a086c7da4005806e00bc0188157000e092403f840b000a183c009839d11ed00c6003809d006200d402582e509fa0c5a025c007013a0184a428316806b004c017800704923834307800513c609cc04e807f00c206fc2d380350c5e14841cb891c8027001c307800513c60924030873d0c1e1bc42ad941927c61b1c009823e806b00dc03b4023859a17d2003c061011e0a14002860f04ce022c303861507b2185c2018037013a00bc1dd80070a02140c1088035048e31540114035806e018400280310c1e099c04583bb07b2100c03f840b275208e40f08fa70296037401a8152800f00dc03080050062183c133808b0776027403f840b19ae496c1c582e50f7e00448cc84a705d60c7c09185e70c5e1e240f080070095022e307808b0de2093411a8246811f00dc017807f00c200c420580050c1e185404786f128ee2c4c17180a71765023e201840b006e00bc03f8919123a023c0868b9701723602030c02f013a02fc2058061015611ec0ab91d9062e2eca055c061081600dc109807f017e100c30a812701562c4c5d9412799f20eb4662850f030d02ae03f840b024e14fc05584da824f102c0938cc10b120aec67b4127881600dc10980050c1e02ac1fc8cbb190a3ca46f189d48157122cad24061806e0274030814f02ae11ec03f80bf0816001430a8317014f24640ed84d70ae201d49994061817e00dc04e840b000a183c0308615014e0c6c2d98935247e04c2053c12700b212cc20180051212156a030c0bf1c1a179403f80310c2a185c0558133024e018434f85a31d4603d40a880a70cea00dc04e8133097e59ac05f8e0d0bca168c1298655047a07b2053c60f0a861aa416f969b014d018604e80bf0c2a185c055813308060014307923f02ea12cc0308f3903a61e242858f41000a116a0bac005006e102c30785b3126a04c631b85f504b62c4a093c615017e027401b840b02960c6c18b923f023b2c4c31b40ab880600dc04e807f017e102c08e869f029600142bc803700fe02fc205860f015611fc19d898c823b48fca63839d0c6d02fe0ba860f017e001401882850c2a150c133811d07d9008e91e802306d607b2091c6d1047605f4b4c411d8c0e185c09186b518e61e8433b9298817f0014307803105be100c05f83ec813b0bfc0184077885e0bba021c0ab128a0b3c7e5917d233500c62018615013a00dc20580050c1e01dc018811d13c61484021828904e601fc098867b031e055c47b812706862c620c7c09d00ee00c408e80050c1e1854290804313c609cc098867b006e102c24c83968263183c00289e3031e069c3178153072d00c604e80770062185401b840b000a183c133828f050a06ac09886790cf60bd41cf81ef261612c42a081431afe052c4a282d5015507be3cd93970377052c2b141318262063c17d86330b3a0c7c0dd41ab806e102c0cd83a10e664fec232807517f50476017809d00ee00dc205851300fe2a1c0868bad172e112403a832a821b123c9fd84d70bf22e32018c037023a066c08684032136027403b840b000a0be40c781ab005e00c41d084b300fe4fec4848d48806318543079107000a1a7c01882e70dee25c40fe814f0f1604644a841ab806e181c30b8867021904763038617021a1524201909b013a01dc30a8037023a50540a1cbbf029e1a7a08ec09d0806426c086811d05f2063c01b840b000a12cc03f805f11be052c0ab802f121237fc32e8c82821b100c84d809d00ee18540a182f10219050e0178555074200dc0cd809d00ee102c9fd807f12190476178809c821b50dc0a5879a817f001430782851d3e099a04ec0bf006f00bc03f8036807710148804037861a00dc142857c806f100c01d80370c0e1d0c002860f1c1a1a64133827b021a18ba047c44f17562f145c980751c5500ee07f86150c0e00ec04780370e4602742058142813b183c3a1869d0721023e0ab803680771a9401bc61503de00ec7d38607011e185401b803b0eae)) (q (ReplayFast.packedGroup 6 0x22ea084c099008e04c42568452814b199c2b6899c8137161c35986b725110266098809b033606ac02380ed013206bc14081fd018e029204dc1730133026409888970336122c14a409986da03fc05c834d01321dec10d4047849200d4124851d013604c40d5804703de0324187819b014b14dc1734047804e19fc04d81ab049204c407c82e715fe123c03a88e1008e0e3404a810904ba09449328101230a075c1e894348137029404d80ff033604c417d809b026203fc245819a814b026c12480f9014a0e942aa835900ce06441f38209026e0592052c09b01fe066c098848b01fe066c39a9335105221641a481af0606119c2b680a48137056c04d81310492014c12e848908e65924415876d032603920ccc41708b9056e09880f902b603fc3788639033209342358639033604c42459646833303fc0cd856b091e0656a8e85f682b7026c098847305f203640cd856b091e1a6a06cc249061e00d204dc13106aa1b5404d83a508d6056c24485a501b2569c0e8856b004e06ba0adc15b063903662d294c11056211cb02409b813603640ca822707de169409881cf01f202541f383dd0332312462141998b4a1cd40e788b51d02480c4a38e0923b6174406183cb1d4106560ad809a830705a40c18190813704c404d8afd09922bf42d28e810ade2bc204dc13101360d540ca8c61098238240c98056832b06541aa8249079e0cf461693cb2d364a5c18189b6832b04c41aa809b0e6a314c06484fa830712d40ca83ec828303fc6a4877b160904c60988465188a06642b78141030606bc01b81eb0e6e073443f8af7120a31340ff80b10666309a0c1c13108ca0a04187830303062f5a0a0cc45026215bc07c8b6b006a04540a0900904b23ea20a0cb6b006a045462281310ade119407c830f028214840cd809510320a1c0f883a701ca016c45c876f055a21441218c4c8307060c60c419988ca01d46224173861e06ba0b7c1d90a4d04960a78d5e81a7103415a85cb05261cfcabc824f10fa05bc9f48a8301a603fc0ec812506ce18e4173847b029e10dc13d80d103920cccae78ca4824b103415a85cb052605cc13380bb0e7e093c541816f06ce13cc9f4824903b21b540cc8269158a0b1449c81250dee127441e884524c21e3492f8143045d0666069803682e726cc12f83ec82cb2d6457684510de504d608b818e825f099c1198036802300440b28f57026a0044678816516420d54097413582ea2fbc0de813519d20594a128b2082cb004467881bd02ea04d467484c926c620ac42381730baa35d40b24173802233c466893ab19360cfc0b2cb97010f02f41144011826a33a429481bd02ea004459093d9277e33441e180c9040a4e6c23d88050ee2039c96c809500de021a008c13519d206f40ba8165026a06640b981bd02ea33a407c93070de255e4265936310561db4a128bef002201bc0a580e504f62bfc04a82d8802333a40de817526c620ac3b681b5036606a407c95d106ce0bfc7d3860d247e025413e8010833306640b98ca0833305d409a8ce9037a05969ca93830786334426582ec826b05d42008cd10baa06f40ec8b21038e04d46788729019231b46624135826a172c149413583b22c840de81c70e7e05d42008cd10baa03245cb809b01ce1da43fe83f5198a0e3c1278cda825f398c5cb40d788023342054c79901e101b60e38df280bb0664856402b849200d2014c2f90b4a0b9a008cc2b19a1000e4798011003a0c2405a82f903b203e40ef802913c238c416f800302b24ba434f8e410cae3b24898400383be017421b8003006e09cc015405d9c62278432b9079006a00dc133827509e21efa014c43100b9007617c85710151004605a82f911e619640088165070e0074036802916a101b69cb842900bb141c2ac821f004b0da486492270882484200ecc5b033602e4629872f0ad6121a008c2f911e602d4008865902ae1a5c09a82310ae2066a008c8f30cb2077c0ec812f0022056402d805d1abe0aa40b980248023007400888f30cb20be40ab816524b6141497f850502ae04bc00e855903264e5c1608921060601b406b8036832701d423940b591e62bfc05a84930266095423a870b279d02d61cf80b5032614344f088c9029e088a12ac31500a2124c84d825507e63e9c18b818884ab0c5402881330926426c07c88f303be076417c831b074646e412a83092ba2150c01a8037063e37a4210842304660ae218fc2370aed0c6e24989e114423e9c18bc4450c6d0c564798f390a0227841c5814b055d0be61f88217198e0b9c17c8b7719f6015c2008d1285f30be468c830b8ada0b9a17cc217198e015c68981d916620c341a28c4a85ef09a401b421785ce0c24181830f190234642b986670ada537c342821710ae2b6c5fb42178612312c02b8d1303b22cc4140834f174d015e272821700ae0bda10bc3f1039e0b9c10b847b298220a43db8315092a34143bd8ca705f20c2c1838c4b27b6320217cc21707e20b9c0e7847b298220c43e79361198d085e18a82f9061e085a17cc3f1062e01bc173831b0ffe2fdc7048b3101360be45d3431b862a0c3c1868ec10ef6343218bc2f71d82019c1e442f7862a0c3c17b43159a32122c1f882e71a320bee0e784ac85f30a0417bcd81198d0bd62e893ae800b00142bd42ef800a14c2115c00504550246002809085c3) (q (ReplayFast.packedGroup 6 0x13c3a28043121e55642314043804e076406982d31d4e4c4484584011e72010c08b8b1480bb048c57f827b00ba1a5c141805b03be0e2ca3b8eb90a0a54943ef92212416052c22090c480bb09ec57f81df03b2048c069910523a603e40a591df2a4a04c401a803704d2017409b904f10c627dc11986a6826f0a1c75c405d858e196402e4131a57e0bfc17880270cb20b4a091c157024604c406982f9099e076458a41318262125c13d4123811615bc0918131a3b24012091c08b01a623cc2498aff024633c466e962d0802334a091c56f1fc60f943709008811710040f681bf05ce01d4069807703b223cc0c38aff04f6048c249808b071e133c8fa94c72009048e479827b02ea07640c382e701a601dc267848d054d04262ea8d6d2566494a04fc09f006d040e1778122813f398c20f4089861a009a01ec60d006d00c601894368053092428e8009849200d400480890cfe03e457f8571005200f4081852107ce027a01ec089001215c4014867f15fe03e401e851104b216ca01ec009011219fc57f857107ce0422014c0890cfe2bfc07c82490612052c07a85210606009c01e80cc80130b9c044856d026200a4069822701b6002481a802b0cfe2bfc08180890cfe2bfc12c911f01a60dc43a0824908fe148c0d38aa90a3504c6044867f00562bfc173856d019203e40f9912a821303e42904103849200d41818249006a055c13a8273011219fc31783730612053c0d3820b004e50dc79a854903c650540a1830a8113092401a830f011103ee81a82568113092401a80f90492042404480fb061207c40138521069e034207dc08906e6042407c8009049203ec8c6825d0d7600f46448b110b3a2aa2066c2bd1e690226124806701ce022400f8027060604c41b9810901f200241e3918d06a20cdc0668103197104c60848089001209240ab830901ea14740ec830300ce009c07381f3057a37fc1138f3520960ed41418e1c81cf00f446240898112034c17c824901ce00d2084c24901b3045401a408981b2022207dc0f9001204542fa40efa06a089a075c06b0305022607580891a220eb417393631056211c57f80ef0bee096489240ef8ac234440048fa7075a0b9c124806f0296382404a819101f503ae68883ad05ce03e4004824900520be427c84c91d020d2c19f8561198a329401e88c5029617d2044cd11097a132c6858b2f0d8a4f5c11340098012022407c89e2817309dc7954089849209c428e4009849200d41848249001200d404480b90b720c3c07584d109ba0852075c1d9044d02e612483030069027e1c18aed077227c48c9824b221d002612480350a3a048401e827904ee0dcc1b8800903d2009a04cc88511910226124879d07ba0f6c4f1406b879e089a01ec06b027e147401e811500a601ac26880ef011202642bf83e90802027c2638fa7060648fa04fc09f01d617d47d3802904b20acc0dc856f1f51027e1c181b90de50266035808909a2426c70c84e306e20dcc3c4809904fe06d419480b881330264191846c811301ac077805307ce020c04f808905f2039e1a880c98612009a04fc09501da246404f83eb1736071c2ea80c901ce0c3c3b785531749027e03583e701de47645df8951004e05fc17e809e811303e48ec8088810717bc06d827c80d701ac0b38083135e06a40d984df25d102e628c8273064901ae13081f109c60c240ee83030242009c0359437212212bc194406b86120c3c035409984e61472035c65900a71b1c3a08aa8808f19942408460804f04240138099035e0c3c02394dd01a603e405c8659033601ac1818aff049a45ac9148bd30502014a084c047004e02640d7830f0336123405c856b29ba034c32c806b00ea2bfc5dc81572015011e0238027013206bc187819b01721cbc03580d305f22bf40e391c50802314a05cc02703b2009c04c81af061e034c05c94dd0cb2086c2678099035e0c3c57f824d244d026601388f300d6073401380d303363a140ec87cd0ede026418c840118a60d345794099804e034c0ce819b00d6073417394df030901ae013806b061e06bc069847303b20d341d2406b8132066c0d5802701a611cc08481af02de06bc0cd81ab0ada026401380d308e601ac36d8958821315b46af847b0dc21b7c0ca4099833606ac235856b0132009c08a80f901a611cc32c8b38813306bc0cd802701a611cc023852729ba01ae0d781ab004e034c23987290309011e0ec80278132011c098806b004e114c9b188310f9e042441c81ae8213011c013813108a6073c187819b09160422013c131004e066c09b81af00d621e2013c027026e06bc07f815b08e60cd43bd847882b701ac0988099026e056c0d74027804e04dc0d7813100d602641d2815b83a24b3c41887cf107104de09b802701020a0456c406b804e04c426484bd00d6056c0c9816515f9056e035815b0262009c04c81af01020a5c1d2406b826212f4264804716e22da40358034826f009c0238131026e12f417b8173032601ac5b441938aa21b141228af482e70bdc09881370992009c0238afd16e205963d284c282b704c4245819b0912132407f8056826f009c023813708a602041d24137813204c439a81cf2819009e09881cb0132132c96788310f9e009c9b081ae804f04dc013407180e20a7a09bc1310916072c04c84cb259e20ac423882910b2) (ReplayFast.packedGroup 6 0x20941c68bad10264994145904b07860f74761940110110086138827504e615bc007805d0e6e0dbcad2802112b232cc3e487cd07fa174419a832f0f221dbc03a8225275e0292023cbc3039e1122008c56f00ae00441408bc308921cd4a608075238a20a45d68791008d015e39b836f2b4a14543e483fd1a521e4403a8047a74e40d2021c30905fe022c7b082890b1234440a48c7a801f01cc0218011001e01f40238057091212f423e9363104a204c03882f9162a32f408d959480e301cc0218011001e011c02b84bd26c62094409847d09121dec03894ef192101c620a8f031979011e039800f008e015e24482e6808f01cc0078047091232fc0438034808f01cc03e800f008e122402b404780e6010c0e7807d040e003c015804727da12245c580c5197d011e2649362808701cc007848907f1003e03e80c300e6081c02181eb070a02644c584eb104a204c3fe80110056003c03b89c713862c8c04d8ce5008e3374781888b082a0e34a7783071ada327491f80b119a5011e415876d00e2211c412881302ba128c0cc81a50d6e163c2b485650ade011c1ca400f83d602640218073040e0e144c584eb10561db400880c300e2211c414880d01f200ac04f810d16362e444d489ad27da2fa406b80e507ee222c66a8cbf02020294b02856f012e210c1a08701192a04a411980b1001e022456140e58132010c0f5838500e6081c4c584eb018604349f68be924ca0e3465f80e380ea3a6206bc09903d604340618073040e010c1c28ccb238a32fa04fc0c300e6081c02181eb0132262c01580d7070a13ac0c3882b0eda2c5404f80a481af030c0398207008607ac1c28099131613ac415876d104a204c3fe801100564edcaca83c3082a3c0c11a93ed1dda10745c789a317ce035c66480e30682324a071c307046632da06bcc2b1e5211646b683c5012e0de2061c073040e010c0f583850132262c27588251026004407e80f70642565420a8f030a79029603a80e4813f15bcade85d10baa139c4158847034a20a43f580750a720f040d080c31da64fe49388c9e813301cc0158099014a01d45c5808700ea073c10382e709de4fb45f28057013e2c52052c04300e600ac0df844d01fa0fe42b781eb070a0c84ade85d7081e398c1a0841e8137081c03b80fd17e257a4b244099806e01cc10380a51e52073c04d84ef10561db407480c101ae2c540c38b171d3217bc1c6809881af02940398207039e13bc415876d01ca025411440a581360c840b4802b089a02f4628409b80e6081c02180e3013606fc07e8e031056211c1fc856f258240641c6828b081d026e03982071e52010c07184ef10561db407480c7013601dc6698bf1079e499417c838d0ade4b0204dc04301c601cc10384ef10561db407480c7013605dc01580a50ade2e2c062cbe51cc606c2052c3410205026e03984cd040e010c07184ef10561db407480c71e5200ac04d822701c613bc415876d01d2031c060835b071a4b045c58be5013f398c89d409b8b9e2ab40f685ef04250266021835b044d01ce008830d0086004403980ff19d605dc6aa407d81fe0042039c0430b01011e20b84bd26c620ac3b68071108e2094409873525b230ac176944300e601f404d815d094a057c269401184f6010c01580470116009c00882390132049c4d889b50b02330408f80e300ea471466680a503fe30443c9879110ba212c04f85f6814b010c1708b0c8133004402381cf0116009c13d8099091e39f4a878828813f17ec29987010ba2174c237868480233314015827b008e010c67481cf02ea1cd48e280750022019c8a08b968023004467181750e6a26f459091dd013d022e023827b008607ac1c2808b19d205d400889bd198a2c8439a91c519c6477403a809f8dae38244218e81018a025c37f83770dc610740f2408b808607ac1c2804704f6022c6608099990a1244173408b808e01d4045809905fe0e34021812704f631dc24692a301490266021808b03d60e140238239024e4714666963d17d62c74163827b24ca0f0c0358cdf05fe31dc246866700ea029440a885f10c221743b787ef0f2e211c07293b7044a0bd4ad8408b808e07ac1af808b05fe05f2046c0c70a6d022e0218aff11c20e3424780751cfa20a43f594d9070e089c1c2827b01f214e420c96470182173c31c83ff00d61bc410e898b200a39ac07a814d013102261d3803c808f06f41fc8043038606fc0f5838507bd010e01580d30116010c03781d9011215bc03a80fd0642113426788f315fe06f4246863d011a07541c0885f10221fbc0238341013e03da046c63d03be124c0998bb92ba24882044c08d01a60be40ec8b1506a60222046c0d305f2331431e827b01161ca41fc8401197604246e1838d10963ae442c8cbd2a4a1994341404391e6010c04681d9164102360218cc5011606f40698cf10e52071c8e280d68087022c091811702ae045c0218131027e04dc13d8aff01a6123407c911f218a417c90f845524421964163817b011904fe07a827b15fe54948628455244252ec21f920a8263052c08bc131029e045a098c08b15fe09ec09f8123880204c208bc27b15fe3e5408b812308a2401208bc27b15fe3ffc0ef8116827f12347ff413187f2068c662936f1975045ea2d952480bb00d476c80368087048c02e854702960c3407a830703be)))) (q (q (ReplayFast.packedGroup 6 0x57c4a3b816c80e70a0caf8805b006e00d41338233027a0004038401f801e131411d801f04a6593a038c10101a607640d8406b816e4f5202dc02900de016c187800105ce0c0c035806d8ada09ac1d68c7f01020a04068806d004101ae08a804680b7206402d83a7006e0a3c38685ef02ae4f3c113406182c2009a02ec7352819015e03380e6809703cc8414021806e1474040802f00020c240138bf515ba00841a982f901a62d545f94025804e37fc221908080430c2c5fa401f99562c2a00ac0d909fa007c8ec948528e60084013801503ce37ba00ac02115fe03e429d802f048e58ec92d80150a9e0b0a010c11515fe14ec010401f95fe045429d801f00430f9c180824701f2099c01b82332332496a00fc01f05f204540138347001d007e57f80d3005e079c0804017810a0002008cf551a21000600880170042005c008801f1d7203e409984930002077c0ec80d315fe00dc01295d105fe48fc7ab81890bea02c436e80b4803f007c012c017000200440ec80d3004223b200fc011002e04dc00081d901a60c2401b8035001e5644119801d81f2099a00bc017001e00d401b80010022077c0ec80d301f25644476823302d6099c00e81570112011446b870d09e9007600b80350022034c0ec800111da03e401b800f2b2208cc133809502d60ae4731842d003a2bfc1938075096e0a347fc401d803a0d3411f40178022076400b823f01a6007c00e40178022049418183090022034c32c802715fe37ec1ec8ded11f60092000c01103b2034c57f85710002005c18480270c86123432c922102ae053c805811300ea04d2010c74b049d005e00880010e960764014801712320a0412781d901a600840258ae12c5a100456f404b8612009c31f848d08d10086574804b167d005e39780010022034c0108075038e4dbcb1e805706120a0400b840117fd015e01081c700ea4dbc008802900ae005c0698401175d015e184800080430004008802900420c24069801708bd008639780010ae20044069828100421044955884915b60c0c1bd404b8bae0a8a010c001003f0c2400bc353004d00060258011002e003c01b8035003e1ccc1ae857103b2034c0108347004e015c26282ff1cc60a841d886670d6601740cb863d0d0a000442b85d50f6a0634a2081ff01610176333800f0e660d7448295ad03fe1f1c05880a10baa14aa02bc733039a061436e89588043003c0ec80d3004205c2025c011006e005c00f800f0e6615c40ec80d303920d344828b5d03fe1f2c423858d00421314058840680431234494401f801e1ccc2b881d901a6098c1b789050f921f340ff88590ede007c18c80210196012a010c00f016208f200fc0d3019602fa00bc00f0e6615c400881d901a6005c131807506de02fc3e488590195005e0088aff00ea1234037801709263ae4200909b0c6d005e00781d923222cdc0d6962d08020632008c0110042003c9fd80110042007c1c28037001e3a1401a801700ae074c246837c80af08cc00783851d0a1f343b780f927a6029200bc00f070a3a143e488590ae22c3417f937d091a005a029c12b05310086008857115fe0084023c1dd02ae0c240a580271e6a0dfc21d90f480430c24013801f002215c4014802116aa24641408047014e02340c7404787be073c20d82b106060a82010c0110ae20c24013801f00520084181804712322c0c0f082810f462b8a023c029002215c400f8309004e2bfc010807506060dcc0ee8353008e03b40ed80610502006ca8880aa808f00a40088571003e0c240138021038e0d4c03a872f2c7a011c5e282811819011e1138aff004e0ce418183730052011c28e8b8300a617bc36393331332053c138811c808f03e41408ec317c1008607c802103a60a6c140872f06a60ce4204810f08563b5418186390766199c56d89dc804303b448c84d507be113a00fc01103d60084040806701ce14740eb857115fe007c1818f95044e0c2406d802711520b2c7eb401f8102019c073857101ea007c013830301990086040806701ce00a4076830300ea109422784331b8a007c0134011808e07ac02380350042004423d847f0266015c119863108ea3a8c238871b0cee03ea02bc489222d011e010801100520a045894021802200dc28e80810042011c049810b01ba01fc03a81c7018e03a43b4876d256e20ac27686f910de0c0c100808e808f122460583fd169201d40e38df306063232010c0210912024a010c4890906302c1fe8b490bae071c63687291a9e01742a84011802200dc28e80210ade011c02b8071004215bc0358843039613a437f85cf0bae261c41283a9102601d40718539071a03041ff835b0786213c603406b804215bc014848318160ff45078a110bae01d40e38c6d01d24de437a87290ed61da46a787eb256e204c1e083bf04de4b44296854b0406162c11383ef251235dc30c883d0ea21ec41cc8e6508ae213c6a0806b048101c6010805701f205e4265848318160ff49bc963d0dc21c946a786ef00bb1b149904057853a2b9c6d88b48808f0044040851c804303e4049810b01ba031c03a81cf01d21db441580d509d21d0437786c5013a1304122807e802300a4008809301da0a04ad2800e802300a4023801100520084023c0470502003c29481cd07f9008613880f9005200841408bc308921cd4a6080e3238a) (q (ReplayFast.packedGroup 6 0x16013830d000200240a782ff08f607fc00282e7001e00341c295a5050a004412d400d85ce034c02882f9001a0d343e4883904d9003600382e70f6e1e44110856d2aba31fa005c00722561b748964009804e01f40138309000e009c005800d029600dc004801304be08cc13981530322233c4114013800e009c007830d00de099c04a8045017a004c069838504b61f243e68791105a1dbc11286f105be00642ae827f0182038427f856d03a6063c2658ee8802740d4013801305be007c436816b1f35004e81a802705ca150c15b801e801300dc1868001050600241198070801b017c01f80888017009c005801306120c3401b800104662304171800c8027009c1848027061a002c013800905c6150c000803704ce019c16e8013001b1bc40d8400b804e0c24003800d004e002c12f80790d7617d401b82bf046609d400e85b321b203c43e987b1005a03fc3698757093612ec4f384ab104500b600380270b661aec2fa90d901e21f74007803b09722304016403b804e2304003825304ca0104841401d806e09d411982bf00f2097c186800f0c6e0004460801d097200b60698637065a50640cf855f02660e6c1c682e7164a2344136401d800e41841299083086a4462006c00b004e01e418480370466062417286f1000e0bfc18680692932094c84184412231002e0038249004e099c00485b30066002c14082fd001a43642fa83750b1656cc78a400d9abe083c2ab935d044e018c13e400b804e002c006826680270154168820d2059003605d80bd015a00dc16f863905fe0c349e192e90fda0c940e281df001a0064147923f0106089a006c00f04a63d5c029823a80170164004c3e704cd001e07c8009006a003409080c9000e1eb400584fd00d5003600480350612002406c800d001200d41878027059200240f981fb0a3a0004135801d1b96001c8cd8fd7208a46cc1c482190fae4514051827122e500360048035061200ec013400980120c34006800906120924163800127aa02f401b800f00020b9c57f82ff07ce01b491f8083044e034c17c834d01a209b45bb8b2480130034004830f01fe097c003802d007a009c01d8007003a016c01b803d004e00ec00e80130d3d00260068027017a097c124800715fe000403a8147008e0dcc140800715fe011c013803b001207e41818567003a1b5400d837500da55b42fa4047804e00b499f8360801b099c0268077001a0c3412482c727aa01e457f806c801b0054133807700f20b1c026801d008e0a0411986bb0bea14bc943878b0eca0054163800d00960b8c0338a83036101de026807701fe0be4133802f050208cca314077804e0134133801d15fe01d40a78077050208cc034836080ef00dc0138aff0012001c00e808106060b2403b807b03ea3f5a03dc0070432087c8a24077806e2d2c4b5821080eb001c717821f001500ee01d8015000e087c71783f3001101ae10f8e2e809b0004186800104ce01ac140823304ea08dc026405b89fa3dd462083b712dd013601e802701fe002417986d328a603aa01ec027000e1a940a794368077001c00e8c4107e6002a009c30711e648fc077400b800e007416a82c91f0d002600382d70015001e004862b000e004a004c0070012062c003843b004d004e00488f1019e5052003c00707ce0022003c07d061203e401e830d0002001c0698009002a0074ad982f8800f00dc07c826704660bfca4c801d05be0b740048015007a001c18682df05fe00dc13a827301f218bc17586f1059900260048aff0026002407c802709fa10ec026807b0455004e40d800980b6002402d801d00ee009c009803506e20dcc01d8075247224fc13c82e880eb009c16a843b0172012a01dc077004e0b5416b8013006a0dc407c805b04d20074178830500ea17d4036804b031200041ba81211b4e162c35d8313015208b2009c077004e016c00e8281001e01fc95e8013054a1dec07f82d7068a0d1c01d8b3080ff01dc02d802701f2007416a82e9009618ac082806700fd012e00e804a80ff051c198922f04cd01de03b807d861200d203bc05b003a0b7416f8077239604445d88e63293101de00e80f9220e0b1c16e82ab0f0e20fc3c587db05be0bc418085f500da0624011800101e23c1c22a887b07ba319a03ac273052101ce58982da80d700bc000405b808e00dc02d806b005e36fc18192a080d7011c02d803703ee009c035862b21b901b603682190a1101b600e915280d70074174405b808e009c02d84fd0875016e01b81f7008e009c00e82d50097012c10f813a808f0c2401b4039861e000200ec0f900da016c01a8267003a0c3400082c700da00dc02d8047029600e407c802b04e201cc17284fd220e01ac6a1908b205e04643c54073803a011c0a582df055d0076039806d006a00dc02d80f500ea0c1c00e8233057901d6013806d0296055c2b1806d00e603d401a803700b603e46018911183a196200ec01d006901ce013807309fa01b401a8037029603e402d860d211101ce0ab814b0ac601b603781dd01920b1c0f9815702960c0c187811500020b9c039837f00da3cd2039c14b08760322023c8df008d012601b860d0069011eaf8801500b602dc039804905020c3c1358015008d0126024807303ba12a407a84b3002a0c3c000851d010201d4173830f008e0c242b684f680eb) (ReplayFast.packedGroup 4 0x1c23f8c868027001418783030012000c10b8007058e28341a9900101a212848924011800a00241b88065278605640968003061e0044014830305ce0dcc1b882c725a655e4362935300c237fc16780d104d6109c0e585bd00250046008821680270a0402e802080230b1c27b83530c7e09b4595916f164d0026002800301a6085c18782e7058e0c0c01484f706a624641368b0105021e8c010400583d6001c002814f0012005c2d9400980060b1c00e800505ce000c008838500120b1c0a780370622003423f914d020e4444917804902710016001800500260064000800f000e0b1c1d595a50281006647980008027000c1638013003a00d40078385058e0064974847b050a43842ba401d81fe42ca00cc2c7006e42cc60e83608027000c008c2c701a642ca002c2c7000a004400080ff0282003c8ad95a480230b1c1b081c107ce04ba006c007050a447a004c02b00e5001606981df2166013c0004003804e00240ab8309006a00240a79141000a00d401b800d04be40d41138007004e001401a800d04be0dd4004814f07ce00cc01b82690bea00ac186800121b20d944f3903502aa05142a680d300a2000c06f80231c620f5a006c027000a0c3400082e7001200d401b800f08f6099c35d82330362034c3788043070a18e40c095cf165d))) (q (ReplayFast.packedGroup 3 0x1c002814b02a2055c00182c700120c3c005801106fe3cd4a3b8e1d01220092005c009061e085c2b3800300160d4c0684009801203fc00480d3000a00dc01a814b02a2055c00182c7062200342b18089002e18ac198915708fd005e2ae836080133f0c0014005801200e40024009800a000c0048017003300a407f80670102004413581631e69005e004800500060b1c10b83510027020402b80b280230b1c3be80308013004c0028029061e0c0c00182c70022053c00482e706e60dc496981b70de21b14a458f35059e034413582bb0502130400d8fa680230014004801100260c3c96986f128321b141f9946d25d6) (q (ReplayFast.packedGroup 2 0x476400a80ff2242001c0028c411eea0edc7e14007802a0162002c2c72541000e40d80268003001c00182c7000a055c0048001027a0c3c017894503d60a1c07f82f2801300a400182c70012002c00c80128017001400481d90296055c00182c7006a003c1a3856301120be406781630622003409c847e8013) (ReplayFast.packedGroup 0 0x3e400084fd022a476400181bb01f2000457f8307022a02bc00184fd048e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36559 : (runProg 6 (evenMask 217) (s36559,get4 s36559 0) p36559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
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
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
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
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h42 h76 h82 h84 h88 h92 h94 h100 h102 h104 h106 h110
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,Z6876,(R u1 Z3 1)⟩,⟨(R u20 Z922 20),Z4694,(R Z7812 u110 110),(R u20 Z922 20)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5495,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u88 Z2889 88),Z6147,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z221 65),Z3986,(R (R Z7049 u82 82) u110 110),(R u65 Z221 65)⟩,⟨(R u88 Z1210 88),(R Z4839 u100 100),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u42 Z2245 42),(R Z5616 u100 100),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3085,(R Z6280 u110 110),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z434 65),Z4290,(R Z7252 u82 82),(R u65 Z434 65)⟩,⟨(R u92 Z1424 92),(R Z5117 u100 100),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R u113 Z2525 113),(R Z5776 u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3241 63),Z6608,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u30 Z691 30),Z4484,(R Z7457 u110 110),(R u30 Z691 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5358,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6008,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3467,Z6729,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3749,(R Z6912 u82 82),(R u65 Z27 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z4732,Z7847,(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨Z2121,Z5521,Z2121,Z2121⟩,⟨(R u49 Z2930 49),(R Z6171 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z271 u38 38),Z4028,Z7104,(R Z271 u38 38)⟩,⟨Z1235,(R Z4866 u100 100),Z1235,Z1235⟩,⟨Z2312,(R Z5668 u100 100),Z2312,Z2312⟩,⟨Z3111,Z6344,Z3111,Z3111⟩⟩,⟨⟨(R u76 Z497 76),Z4322,(R Z7285 u82 82),(R u76 Z497 76)⟩,⟨Z1492,Z5146,Z1492,Z1492⟩,⟨Z2541,Z5826,Z2541,Z2541⟩,⟨(R u127 Z3261 127),(R Z6659 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4524,Z7602,(R u15 Z732 15)⟩,⟨(R Z1813 u100 100),(R Z5378 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2750,Z6032,Z2750,Z2750⟩,⟨Z3525,(R Z6755 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3814,Z6943,(R u1 Z44 1)⟩,⟨Z1071,Z4786,Z1071,Z1071⟩,⟨(R u42 Z2146 42),(R Z5545 u100 100),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u42 Z2979 42),(R Z6214 u82 82),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z300,Z4142,Z7162,Z300⟩,⟨Z1285,Z5074,Z1285,Z1285⟩,⟨Z2352,(R Z5713 u100 100),Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z6540,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4372,Z7327,(R u92 (R u76 Z599 76) 92)⟩,⟨(R u30 Z1510 30),Z5183,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2575 113),Z5864,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3294 127),Z6682,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4548,Z7740,(R u79 Z754 79)⟩,⟨(R Z1844 u40 40),Z5412,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2794,Z6079,Z2794,Z2794⟩,⟨Z3602,Z6780,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,Z7029,(R u65 Z118 65)⟩,⟨(R u88 Z1106 88),Z4812,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2212,Z5580,Z2212,Z2212⟩,⟨Z3018,Z6242,Z3018,Z3018⟩⟩,⟨⟨(R Z374 u24 24),Z4184,(R Z7186 u82 82),(R Z374 u24 24)⟩,⟨Z1324,Z5096,Z1324,Z1324⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5744,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u30 Z3197 30),Z6567,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u15 Z634 15),Z4424,(R Z7388 u110 110),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5329,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,(R Z5962 u82 82),Z2647,Z2647⟩,⟨Z3375,Z6704,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z793 79),Z4628,Z7767,(R u79 Z793 79)⟩,⟨(R u102 Z1957 102),Z5450,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2837 127),(R Z6103 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3644,(R Z6844 u110 110),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3716,Z6881,(R u1 Z8 1)⟩,⟨Z935,Z4706,(R Z7833 u110 110),Z935⟩,⟨(R u104 Z2066 104),Z5503,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 Z2897 104),Z6152,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3998,Z7055,(R u65 Z232 65)⟩,⟨(R u88 Z1217 88),Z4848,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u42 Z2253 42),Z5642,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R Z3095 u28 28),Z6291,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u65 Z446 65),Z4298,(R Z7256 u82 82),(R u65 Z446 65)⟩,⟨(R u92 (R u76 Z1432 76) 92),(R Z5128 u100 100),(R u92 (R u76 Z1432 76) 92),(R u92 (R u76 Z1432 76) 92)⟩,⟨(R u113 Z2529 113),(R Z5780 u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3248 127),(R Z6615 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4496,(R Z7479 u110 110),(R Z718 u94 94)⟩,⟨(R Z1735 u38 38),Z5362,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2706 49),(R Z6015 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,Z6738,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R Z6916 u82 82),(R u65 Z31 65)⟩,⟨Z1025,Z4755,Z7852,Z1025⟩,⟨(R Z2133 u106 106),Z5529,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2946 113),(R Z6182 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z281,Z4042,Z7132,Z281⟩,⟨Z1248,Z4890,Z1248,Z1248⟩,⟨Z2321,Z5681,Z2321,Z2321⟩,⟨(R u92 Z3115 92),Z6412,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4332 u100 100),(R (R Z7289 u82 82) u110 110),(R u15 Z525 15)⟩,⟨(R Z1496 u94 94),(R Z5152 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2545 49),Z5833,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3266 63),Z6664,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4533,(R Z7623 u110 110),(R u79 Z742 79)⟩,⟨Z1820,Z5391,Z1820,Z1820⟩,⟨Z2775,Z6038,Z2775,Z2775⟩,⟨Z3542,(R Z6761 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,Z6992,(R u65 Z65 65)⟩,⟨Z1076,Z4791,Z1076,Z1076⟩,⟨(R u42 Z2150 42),(R Z5549 u100 100),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2995,(R (R Z6219 u82 82) u110 110),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z309 15),(R Z4150 u100 100),(R Z7167 u110 110),(R u15 Z309 15)⟩,⟨(R u30 Z1293 30),(R Z5078 u100 100),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u42 Z2360 42),Z5726,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3162 127),Z6550,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4382 u100 100),Z7331,(R u76 Z604 76)⟩,⟨(R u30 Z1514 30),Z5188,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u49 Z2598 49),Z5868,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3299 127),Z6687,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4552,(R Z7755 u110 110),(R u15 Z761 15)⟩,⟨(R Z1893 u38 38),Z5416,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2798 102),Z6084,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3616,(R Z6789 u110 110),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R Z7033 u110 110),(R u65 Z129 65)⟩,⟨Z1129,(R Z4816 u100 100),Z1129,Z1129⟩,⟨Z2219,Z5584,Z2219,Z2219⟩,⟨(R u63 Z3037 63),Z6256,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4258,(R Z7197 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1356,Z5101,Z1356,Z1356⟩,⟨(R Z2476 u40 40),Z5748,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3224 u110 110),Z6580,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z648 79),Z4440,(R Z7394 u110 110),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5335,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u20 Z2660 20),Z5968,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3392,Z6708,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4638,Z7784,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5459,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2847 127),Z6108,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3652,Z6850,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,Z6891,(R u65 Z19 65)⟩,⟨(R Z965 u84 84),Z4715,(R Z7837 u110 110),(R Z965 u84 84)⟩,⟨(R u104 Z2076 104),Z5509,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2902 104),Z6159,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z239 65),Z4006,(R Z7064 u110 110),(R u65 Z239 65)⟩,⟨(R u88 Z1224 88),Z4854,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2274,(R Z5653 u100 100),Z2274,Z2274⟩,⟨Z3100,Z6312,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z452 65),Z4306,(R Z7267 u82 82),(R u65 Z452 65)⟩,⟨(R u92 (R Z1442 u84 84) 92),Z5136,(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨(R u113 Z2533 113),(R Z5784 u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3252 127),Z6620,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z4504,(R Z7485 u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z1786,Z5368,Z1786,Z1786⟩,⟨(R u49 Z2719 49),Z6020,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3510,Z6743,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,Z6924,(R u1 Z36 1)⟩,⟨Z1048,Z4760,Z1048,Z1048⟩,⟨(R u42 Z2138 42),Z5534,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u113 Z2955 113),(R Z6198 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z287,Z4126,Z7140,Z287⟩,⟨Z1259,Z4897,Z1259,Z1259⟩,⟨Z2341,Z5700,Z2341,Z2341⟩,⟨Z3124,Z6432,Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4356,Z7294,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u30 Z1502 30),(R Z5156 u100 100),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u49 Z2549 49),Z5854,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3270 63),Z6671,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4537,(R Z7629 u110 110),(R u79 Z746 79)⟩,⟨Z1827,Z5403,Z1827,Z1827⟩,⟨(R Z2779 u38 38),Z6062,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3559,Z6766,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3831,Z7000,(R Z87 u82 82)⟩,⟨(R u30 Z1084 30),Z4796,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u42 Z2154 42),Z5564,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3006,(R Z6224 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z334 79),Z4168,Z7171,(R u79 Z334 79)⟩,⟨Z1297,Z5084,Z1297,Z1297⟩,⟨(R Z2372 u38 38),Z5730,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3166 127),(R Z6555 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4404,Z7359,(R u92 (R u76 Z608 76) 92)⟩,⟨(R u30 Z1518 30),Z5192,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u113 Z2623 113),Z5872,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3318,(R Z6692 u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z768 15),(R Z4572 u100 100),(R Z7759 u110 110),(R u15 Z768 15)⟩,⟨(R u102 Z1900 102),Z5420,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2808 63),Z6090,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3620,Z6809,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3885,(R Z7037 u82 82),(R u20 Z147 20)⟩,⟨(R u88 Z1156 88),Z4822,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2236,Z5594,Z2236,Z2236⟩,⟨(R u127 Z3051 127),Z6263,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4267,(R Z7217 u82 82),(R u104 Z392 104)⟩,⟨(R u92 Z1369 92),(R Z5105 u100 100),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u104 Z2497 104),Z5752,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R (R Z3228 u94 94) u110 110),(R Z6588 u110 110),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z659 79),Z4460,Z7417,(R u79 Z659 79)⟩,⟨(R u92 (R u88 Z1649 88) 92),Z5339,(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u20 Z2667 20),Z5990,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3399,(R Z6714 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4646,Z7789,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1989,Z5463,Z1989,Z1989⟩,⟨Z2855,Z6120,Z2855,Z2855⟩,⟨Z3661,Z6854,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R Z6901 u82 82),(R u65 Z23 65)⟩,⟨(R u20 Z973 20),Z4722,(R Z7843 u110 110),(R u20 Z973 20)⟩,⟨(R u42 Z2087 42),Z5517,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z2912,Z6164,Z2912,Z2912⟩⟩,⟨⟨Z259,(R Z4012 u100 100),Z7081,Z259⟩,⟨(R u88 (R Z1231 u84 84) 88),Z4858,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R (R Z2289 u100 100) u106 106),Z5660,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u92 Z3107 92),Z6330,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R Z480 u12 12),Z4314,(R Z7280 u82 82),(R Z480 u12 12)⟩,⟨(R u30 Z1456 30),Z5142,(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨(R u113 Z2537 113),(R Z5788 u100 100),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3256 127),Z6627,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4512,Z7592,(R u15 Z728 15)⟩,⟨Z1791,Z5372,Z1791,Z1791⟩,⟨(R u113 Z2739 113),Z6026,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3517,(R Z6748 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,Z6931,(R u1 Z40 1)⟩,⟨Z1057,Z4765,Z1057,Z1057⟩,⟨(R u42 Z2142 42),Z5539,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2965,(R Z6203 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u102 Z291 102),Z4134,Z7151,(R u102 Z291 102)⟩,⟨Z1268,Z4901,Z1268,Z1268⟩,⟨(R Z2345 u110 110),Z5707,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3137 63),Z6448,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4364,Z7304,(R u79 Z557 79)⟩,⟨(R u30 Z1506 30),Z5171,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u113 Z2569 113),Z5858,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3274 63),(R Z6676 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4542,Z7736,(R u79 Z750 79)⟩,⟨Z1834,Z5408,Z1834,Z1834⟩,⟨(R u102 Z2789 102),Z6068,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3578,(R Z6775 u110 110),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R Z7023 u110 110),(R u1 Z104 1)⟩,⟨(R u30 Z1094 30),Z4802,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2191,Z5575,Z2191,Z2191⟩,⟨(R Z3014 u106 106),(R Z6230 u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4176,(R Z7178 u82 82),(R u79 Z344 79)⟩,⟨(R u30 Z1307 30),Z5088,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5740,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u30 Z3190 30),Z6560,(R u30 Z3190 30),(R u30 Z3190 30)⟩⟩,⟨⟨(R u76 Z613 76),Z4412,Z7383,(R u76 Z613 76)⟩,⟨(R u30 Z1524 30),Z5316,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u113 Z2634 113),Z5956,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3324,(R Z6699 u110 110),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z788 79),(R Z4582 u100 100),(R Z7763 u110 110),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5428,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2821 63),Z6095,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3637,Z6817,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z194,Z3966,(R Z7044 u82 82),Z194⟩,⟨(R u88 Z1162 88),Z4827,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2241,Z5605,Z2241,Z2241⟩,⟨(R u127 Z3062 127),Z6275,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,(R Z4274 u100 100),(R Z7224 u82 82),Z406⟩,⟨(R u92 Z1376 92),Z5112,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u49 Z2510 49),(R Z5766 u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3234 63),Z6595,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u30 Z687 30),Z4472,Z7448,(R u30 Z687 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5348,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2694 u100 100),Z5996,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3420,Z6722,Z3420,Z3420⟩⟩,⟨⟨(R u20 Z878 20),Z4684,Z7794,(R u20 Z878 20)⟩,⟨(R u104 Z2009 104),Z5482,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6135,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3668,Z6871,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,Z6877,(R u1 Z4 1)⟩,⟨(R u20 Z923 20),Z4696,(R Z7813 u110 110),(R u20 Z923 20)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5496,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u104 Z2891 104),Z6148,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z225 65),Z3988,(R Z7050 u82 82),(R u65 Z225 65)⟩,⟨(R u88 Z1211 88),Z4844,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2247,Z5638,Z2247,Z2247⟩,⟨Z3092,Z6282,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z437 65),Z4292,(R (R Z7253 u82 82) u110 110),(R u65 Z437 65)⟩,⟨(R u92 (R u76 Z1426 76) 92),Z5123,(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨(R u113 Z2526 113),(R Z5777 u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3242 63),Z6610,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z693,Z4490,Z7458,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5359,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6010,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3488,(R Z6731 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R (R Z6913 u82 82) u110 110),(R u65 Z28 65)⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),Z4752,Z7848,(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨Z2125,(R Z5522 u100 100),Z2125,Z2125⟩,⟨(R u49 Z2932 49),(R Z6172 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z272 u38 38),Z4032,Z7106,(R Z272 u38 38)⟩,⟨Z1236,(R Z4867 u100 100),Z1236,Z1236⟩,⟨Z2317,(R Z5669 u100 100),Z2317,Z2317⟩,⟨(R u92 Z3112 92),Z6346,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R Z510 u106 106),Z4324,(R Z7286 u82 82),(R Z510 u106 106)⟩,⟨Z1493,Z5147,Z1493,Z1493⟩,⟨(R u49 Z2542 49),Z5827,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),(R Z6660 u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4529,Z7604,(R u15 Z735 15)⟩,⟨(R Z1814 u100 100),(R Z5379 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2753,(R Z6034 u82 82),Z2753,Z2753⟩,⟨Z3536,(R Z6756 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,Z6944,(R u1 Z45 1)⟩,⟨Z1072,Z4787,Z1072,Z1072⟩,⟨(R u42 Z2147 42),(R Z5546 u100 100),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u42 Z2981 42),(R Z6215 u82 82),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u15 Z302 15),Z4144,(R Z7163 u110 110),(R u15 Z302 15)⟩,⟨Z1286,Z5075,Z1286,Z1286⟩,⟨(R u42 Z2354 42),(R Z5714 u100 100),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3152 127),Z6546,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4374,(R Z7328 u110 110),(R u76 Z600 76)⟩,⟨(R u30 Z1511 30),Z5184,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2593 u82 82),Z5865,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3295 127),Z6683,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4549,Z7743,(R u79 Z757 79)⟩,⟨Z1871,Z5413,Z1871,Z1871⟩,⟨(R u102 Z2795 102),Z6080,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3604,Z6783,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,Z7030,(R u65 Z126 65)⟩,⟨Z1112,Z4813,Z1112,Z1112⟩,⟨Z2214,Z5581,Z2214,Z2214⟩,⟨(R u63 Z3023 63),Z6244,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4186,(R Z7187 u82 82),(R Z375 u40 40)⟩,⟨(R u92 Z1330 92),Z5098,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5745,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3198,Z6568,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z645 79),Z4426,Z7389,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5330 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2652,(R Z5963 u82 82),Z2652,Z2652⟩,⟨Z3376,Z6705,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z794 79),Z4632,Z7768,(R u79 Z794 79)⟩,⟨(R u102 Z1960 102),Z5453,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2840 127),(R Z6104 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3645,Z6845,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3718,Z6882,(R u1 Z9 1)⟩,⟨Z960,Z4708,Z7834,Z960⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5504,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u88 Z2898 88),(R Z6155 u110 110),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z233 65),Z4000,Z7058,(R u65 Z233 65)⟩,⟨(R u88 Z1218 88),(R Z4849 u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u42 Z2254 42),Z5647,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R Z3096 u28 28),Z6292,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u65 Z447 65),Z4300,(R Z7260 u82 82),(R u65 Z447 65)⟩,⟨(R u92 Z1433 92),Z5130,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u113 Z2530 113),(R Z5781 u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3249 127),(R Z6616 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z719 u110 110),Z4498,Z7480,(R Z719 u110 110)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5363 u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2707 49),(R Z6016 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,Z6739,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,Z6917,(R u65 Z32 65)⟩,⟨Z1044,Z4756,Z1044,Z1044⟩,⟨(R Z2134 u106 106),Z5530,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),(R Z6194 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4044,(R Z7133 u110 110),(R u102 Z282 102)⟩,⟨Z1254,Z4891,Z1254,Z1254⟩,⟨Z2338,Z5686,Z2338,Z2338⟩,⟨(R u92 Z3116 92),Z6416,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u15 Z531 15),Z4340,(R Z7290 u82 82),(R u15 Z531 15)⟩,⟨(R Z1497 u94 94),(R Z5153 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2546 49),Z5834,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3267 63),Z6666,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4534,Z7624,(R u79 Z743 79)⟩,⟨Z1821,Z5393,Z1821,Z1821⟩,⟨(R Z2776 u38 38),Z6040,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3543,(R Z6762 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,Z6995,(R u65 Z66 65)⟩,⟨(R u30 Z1081 30),Z4793,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u42 Z2151 42),(R Z5550 u100 100),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2998,(R (R Z6220 u82 82) u110 110),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z320 15),(R Z4152 u100 100),(R Z7168 u110 110),(R u15 Z320 15)⟩,⟨(R u30 Z1294 30),Z5080,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u42 Z2361 42),Z5727,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3163 127),Z6551,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4384 u100 100),Z7356,(R u92 (R u76 Z605 76) 92)⟩,⟨(R u30 Z1515 30),Z5189,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u49 Z2610 49),Z5869,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3300 127),Z6688,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4558 u100 100),Z7756,(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),Z5417,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2799 102),(R Z6086 u110 110),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3617,Z6790,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,Z7034,(R u65 Z130 65)⟩,⟨(R Z1150 u24 24),Z4818,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2223,Z5585,Z2223,Z2223⟩,⟨(R u127 Z3045 127),Z6258,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4260,(R (R Z7198 u82 82) u110 110),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1363 u28 28),Z5102,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2477,Z5749,Z2477,Z2477⟩,⟨(R Z3225 u94 94),Z6583,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),Z4450,Z7395,(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5336,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2664,Z5970,Z2664,Z2664⟩,⟨Z3394,Z6710,Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4640,Z7786,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1969 102),Z5460,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2849 127),Z6110,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3654,Z6851,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z6898,(R u65 Z20 65)⟩,⟨(R Z966 u84 84),Z4716,(R Z7839 u110 110),(R Z966 u84 84)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5510,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u88 Z2903 88),Z6160,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z244,Z4007,Z7065,Z244⟩,⟨(R u88 Z1228 88),Z4855,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u76 Z2275 76),Z5657,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u92 Z3101 92),Z6316,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z455,Z4308,(R Z7269 u82 82),Z455⟩,⟨Z1447,Z5137,Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R Z5785 u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3253 127),Z6623,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z4506,Z7486,(R (R Z723 u94 94) u110 110)⟩,⟨Z1787,Z5369,Z1787,Z1787⟩,⟨(R u113 Z2727 113),Z6022,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3512,(R Z6744 u110 110),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R Z6928 u110 110),(R u1 Z37 1)⟩,⟨Z1051,Z4762,Z1051,Z1051⟩,⟨(R u42 Z2139 42),Z5536,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u113 Z2956 113),(R Z6199 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4128,(R Z7141 u110 110),(R u102 Z288 102)⟩,⟨Z1260,Z4898,Z1260,Z1260⟩,⟨(R Z2342 u110 110),Z5703,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3127 63),(R Z6434 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4358,Z7297,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u30 Z1503 30),Z5166,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 Z2550 49),Z5855,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3271 63),Z6672,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4538,Z7630,(R u79 Z747 79)⟩,⟨Z1828,Z5404,Z1828,Z1828⟩,⟨Z2781,Z6063,Z2781,Z2781⟩,⟨Z3560,Z6769,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z88,Z3832,Z7004,Z88⟩,⟨(R u30 Z1085 30),Z4797,(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R u42 Z2155 42),Z5565,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3009,(R Z6226 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z340 79),Z4170,Z7172,(R u79 Z340 79)⟩,⟨Z1298,Z5085,Z1298,Z1298⟩,⟨Z2401,Z5731,Z2401,Z2401⟩,⟨Z3175,(R Z6556 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z609 76),Z4406,Z7361,(R u76 Z609 76)⟩,⟨(R u30 Z1519 30),Z5313,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u113 Z2624 113),Z5942,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3319,(R Z6695 u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4576 u100 100),Z7760,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1905 102),(R Z5421 u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2811 63),Z6091,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3632,Z6813,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3886,(R Z7038 u82 82),(R u20 Z153 20)⟩,⟨(R u88 Z1158 88),Z4823,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2237,(R Z5598 u100 100),Z2237,Z2237⟩,⟨(R u127 Z3056 127),Z6270,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4268,(R Z7218 u82 82),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u92 Z1370 92),Z5107,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u104 Z2498 104),(R Z5762 u100 100),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R (R Z3229 u94 94) u110 110),Z6590,(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z660 79),Z4466,Z7420,(R u79 Z660 79)⟩,⟨(R u92 (R u88 Z1650 88) 92),Z5340,(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨Z2668,Z5991,Z2668,Z2668⟩,⟨Z3412,Z6715,Z3412,Z3412⟩⟩,⟨⟨(R u20 Z875 20),Z4648,Z7790,(R u20 Z875 20)⟩,⟨(R Z2001 u40 40),(R Z5469 u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2859,Z6130,Z2859,Z2859⟩,⟨Z3663,Z6855,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R Z6902 u82 82),(R u65 Z24 65)⟩,⟨(R u20 Z974 20),Z4724,(R Z7844 u110 110),(R u20 Z974 20)⟩,⟨(R u42 Z2089 42),Z5518,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u49 Z2920 49),Z6166,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z261,Z4018,Z7097,Z261⟩,⟨(R u88 Z1232 88),(R Z4862 u100 100),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2295,Z5661,Z2295,Z2295⟩,⟨Z3108,(R Z6334 u110 110),Z3108,Z3108⟩⟩,⟨⟨(R u76 Z486 76),Z4316,(R Z7282 u82 82),(R u76 Z486 76)⟩,⟨Z1473,Z5143,Z1473,Z1473⟩,⟨(R u113 Z2538 113),Z5823,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3257 127),Z6654,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4514 u100 100),Z7594,(R u15 Z729 15)⟩,⟨Z1808,(R Z5374 u100 100),Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z6027,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3521,(R Z6749 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,Z6936,(R u1 Z41 1)⟩,⟨Z1058,Z4766,Z1058,Z1058⟩,⟨(R u42 Z2143 42),Z5540,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z2969,(R Z6210 u82 82),Z2969,Z2969⟩⟩,⟨⟨(R u102 Z292 102),Z4136,Z7158,(R u102 Z292 102)⟩,⟨Z1273,Z4902,Z1273,Z1273⟩,⟨Z2347,(R Z5709 u100 100),Z2347,Z2347⟩,⟨(R u63 Z3138 63),Z6535,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4366,Z7305,(R u76 Z593 76)⟩,⟨(R u30 Z1507 30),Z5179,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u113 Z2570 113),Z5859,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3291 127),Z6678,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4544,(R Z7737 u110 110),(R u79 Z751 79)⟩,⟨Z1838,Z5409,Z1838,Z1838⟩,⟨Z2790,Z6070,Z2790,Z2790⟩,⟨Z3579,Z6776,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,Z7026,(R u65 Z115 65)⟩,⟨Z1095,Z4807,Z1095,Z1095⟩,⟨Z2209,Z5576,Z2209,Z2209⟩,⟨(R Z3015 u106 106),(R Z6231 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z346 79),Z4178,(R Z7180 u82 82),(R u79 Z346 79)⟩,⟨Z1308,Z5090,Z1308,Z1308⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5741,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3194,Z6562,Z3194,Z3194⟩⟩,⟨⟨Z618,Z4418,(R Z7384 u110 110),Z618⟩,⟨(R u30 Z1525 30),Z5321,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u113 Z2635 113),Z5958,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3325,(R Z6700 u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4584 u100 100),(R Z7764 u110 110),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5429,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2823 63),Z6098,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3639,Z6839,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3970,(R Z7045 u82 82),(R u1 Z200 1)⟩,⟨Z1167,Z4834,Z1167,Z1167⟩,⟨Z2242,(R Z5613 u100 100),Z2242,Z2242⟩,⟨(R u127 Z3063 127),Z6276,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4276 u100 100),(R Z7226 u82 82),(R u1 Z414 1)⟩,⟨Z1393,Z5113,Z1393,Z1393⟩,⟨(R u49 Z2511 49),(R Z5767 u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3235 63),Z6599,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4474 u100 100),(R Z7449 u110 110),(R u30 Z688 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5349,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2695 u84 84),Z5998,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3458,Z6726,Z3458,Z3458⟩⟩,⟨⟨(R u20 Z879 20),Z4686,Z7795,(R u20 Z879 20)⟩,⟨(R u104 Z2010 104),Z5484,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6136,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3670,Z6873,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3688,(R Z6878 u110 110),(R u1 Z5 1)⟩,⟨(R u20 Z926 20),Z4700,(R Z7814 u110 110),(R u20 Z926 20)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5498,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u88 Z2892 88),Z6150,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z226 65),Z3992,(R Z7051 u82 82),(R u65 Z226 65)⟩,⟨(R u88 Z1212 88),Z4845,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2248,Z5639,Z2248,Z2248⟩,⟨(R Z3093 u28 28),Z6286,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u65 Z440 65),Z4294,(R Z7254 u82 82),(R u65 Z440 65)⟩,⟨(R u92 Z1427 92),Z5126,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u113 Z2527 113),(R Z5778 u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3244 63),Z6611,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z702,Z4492,Z7459,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5360,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z6011,Z2700,Z2700⟩,⟨Z3489,Z6732,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R Z6914 u82 82),(R u65 Z29 65)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),Z4753,(R Z7849 u110 110),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨(R Z2130 u106 106),Z5527,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2940 113),(R Z6174 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z273 u38 38),Z4038,Z7128,(R Z273 u38 38)⟩,⟨Z1242,Z4877,Z1242,Z1242⟩,⟨Z2318,(R Z5670 u100 100),Z2318,Z2318⟩,⟨(R u92 Z3113 92),Z6347,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z512,Z4326,(R (R Z7287 u82 82) u110 110),Z512⟩,⟨(R Z1494 u94 94),(R Z5149 u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2543 49),Z5828,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,Z6662,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z739 15),Z4530,Z7611,(R u15 Z739 15)⟩,⟨(R Z1815 u100 100),(R Z5380 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2768,(R Z6035 u82 82),Z2768,Z2768⟩,⟨Z3539,(R Z6759 u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,Z6968,(R u65 Z62 65)⟩,⟨Z1074,Z4788,Z1074,Z1074⟩,⟨(R u42 Z2148 42),(R Z5547 u100 100),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u42 Z2984 42),(R Z6216 u82 82),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u15 Z305 15),Z4146,Z7164,(R u15 Z305 15)⟩,⟨Z1287,Z5076,Z1287,Z1287⟩,⟨(R u42 Z2355 42),(R Z5715 u100 100),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3153 127),Z6547,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4378,Z7329,(R u92 (R u76 Z601 76) 92)⟩,⟨(R u30 Z1512 30),Z5186,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2594,Z5866,Z2594,Z2594⟩,⟨(R u127 Z3296 127),Z6684,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z758,Z4550,(R Z7744 u110 110),Z758⟩,⟨Z1886,Z5414,Z1886,Z1886⟩,⟨(R u102 Z2796 102),Z6082,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3613,Z6784,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R Z7031 u110 110),(R u65 Z127 65)⟩,⟨(R u88 Z1118 88),Z4814,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2217,Z5582,Z2217,Z2217⟩,⟨(R u63 Z3024 63),Z6254,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4188,(R Z7192 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5099,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2454,Z5746,Z2454,Z2454⟩,⟨Z3208,Z6571,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z646 79),Z4428,(R Z7392 u110 110),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5332,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u20 Z2654 20),Z5966,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3378,Z6706,Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4634,Z7770,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5454 u100 100),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2841 127),Z6106,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3649,Z6846,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R Z6884 u82 82),(R u1 Z12 1)⟩,⟨Z962,Z4712,Z7835,Z962⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5505,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u88 Z2900 88),(R Z6156 u110 110),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z237 65),Z4002,Z7060,(R u65 Z237 65)⟩,⟨(R u88 Z1222 88),Z4851,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u42 Z2256 42),Z5648,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R Z3097 u28 28),Z6310,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u65 Z449 65),Z4302,(R Z7262 u82 82),(R u65 Z449 65)⟩,⟨(R u92 (R u76 Z1436 76) 92),Z5134,(R u92 (R u76 Z1436 76) 92),(R u92 (R u76 Z1436 76) 92)⟩,⟨(R u113 Z2531 113),(R Z5782 u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3250 127),Z6618,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4500,Z7481,(R (R Z720 u94 94) u110 110)⟩,⟨Z1765,Z5365,Z1765,Z1765⟩,⟨(R u49 Z2712 49),Z6018,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3496,Z6740,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,Z6919,(R u65 Z34 65)⟩,⟨Z1045,Z4757,Z1045,Z1045⟩,⟨Z2135,Z5531,Z2135,Z2135⟩,⟨(R u113 Z2952 113),(R Z6195 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4046,Z7134,(R u102 Z283 102)⟩,⟨Z1256,Z4893,Z1256,Z1256⟩,⟨Z2339,Z5694,Z2339,Z2339⟩,⟨(R u92 Z3117 92),Z6430,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4348,(R Z7291 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1499,(R Z5154 u100 100),Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z5836,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3268 63),Z6667,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4535,Z7626,(R u79 Z744 79)⟩,⟨Z1822,Z5395,Z1822,Z1822⟩,⟨(R Z2777 u38 38),Z6042,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3553,(R Z6763 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,Z6996,(R u65 Z68 65)⟩,⟨Z1082,Z4794,Z1082,Z1082⟩,⟨(R u42 Z2152 42),Z5562,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3002,(R Z6222 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z328 79),Z4158,(R Z7169 u110 110),(R u79 Z328 79)⟩,⟨(R u30 Z1295 30),Z5082,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2364,Z5728,Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z6552,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4392,Z7357,(R u76 Z606 76)⟩,⟨(R u30 Z1516 30),Z5190,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2621 113),Z5870,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3316,(R Z6690 u110 110),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z766 15),(R Z4560 u100 100),Z7757,(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),Z5418,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2801,(R Z6087 u110 110),Z2801,Z2801⟩,⟨Z3618,Z6791,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z139,Z3882,Z7035,Z139⟩,⟨(R Z1153 u24 24),Z4820,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2224,Z5586,Z2224,Z2224⟩,⟨(R u127 Z3049 127),Z6260,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4262,(R Z7199 u82 82),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1364 u28 28),Z5103,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2478 u40 40),Z5750,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R (R Z3226 u94 94) u110 110),Z6584,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z657 79),Z4452,Z7396,(R u79 Z657 79)⟩,⟨Z1606,Z5337,Z1606,Z1606⟩,⟨(R u20 Z2665 20),Z5972,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3395,Z6711,Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4642,(R Z7787 u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5461,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u127 Z2850 127),Z6112,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3656,(R Z6852 u110 110),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z6899,(R u65 Z21 65)⟩,⟨(R Z967 u84 84),Z4718,Z7841,(R Z967 u84 84)⟩,⟨Z2083,(R Z5511 u100 100),Z2083,Z2083⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6162,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z247,Z4008,Z7067,Z247⟩,⟨(R u88 (R Z1229 u84 84) 88),Z4856,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u76 Z2278 76),Z5658,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3105,Z6318,Z3105,Z3105⟩⟩,⟨⟨Z459,Z4310,(R Z7278 u82 82),Z459⟩,⟨(R u30 Z1452 30),(R Z5138 u100 100),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2535 113),(R Z5786 u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3254 127),Z6624,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4508,Z7487,(R u15 Z726 15)⟩,⟨Z1788,Z5370,Z1788,Z1788⟩,⟨(R u113 Z2731 113),Z6023,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3514,Z6745,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,Z6929,(R u1 Z38 1)⟩,⟨Z1052,Z4763,Z1052,Z1052⟩,⟨(R u42 Z2140 42),Z5537,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u113 Z2958 113),(R Z6200 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4130,Z7142,(R u102 Z289 102)⟩,⟨Z1262,Z4899,Z1262,Z1262⟩,⟨(R Z2343 u110 110),Z5704,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3128 63),Z6438,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4360,Z7299,(R u79 Z551 79)⟩,⟨(R u30 Z1504 30),Z5168,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2551 49),Z5856,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3272 63),(R Z6674 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4539,Z7631,(R u79 Z748 79)⟩,⟨Z1832,Z5405,Z1832,Z1832⟩,⟨(R u102 Z2782 102),Z6064,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3572,Z6770,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,Z7006,(R u1 Z91 1)⟩,⟨Z1086,Z4798,Z1086,Z1086⟩,⟨(R u42 Z2156 42),Z5573,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3012 u106 106),(R Z6227 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4172,(R Z7173 u82 82),(R u79 Z341 79)⟩,⟨(R u30 Z1305 30),Z5086,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5738,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3177,Z6558,Z3177,Z3177⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4408,Z7371,(R u92 (R u76 Z610 76) 92)⟩,⟨(R u30 Z1520 30),Z5314,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u113 Z2632 113),Z5954,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3320,(R Z6696 u110 110),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z786 79),(R Z4578 u100 100),Z7761,(R u79 Z786 79)⟩,⟨(R u102 Z1906 102),Z5425,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2814 63),Z6092,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3633,(R Z6814 u110 110),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3950,(R Z7040 u82 82),(R u20 Z160 20)⟩,⟨(R u88 Z1159 88),Z4824,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2238,Z5600,Z2238,Z2238⟩,⟨(R u127 Z3057 127),Z6272,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4270,(R Z7222 u82 82),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u92 Z1371 92),Z5110,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R Z2503 u110 110),(R Z5763 u100 100),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u63 Z3232 63),Z6591,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z669,Z4468,Z7422,Z669⟩,⟨Z1659,Z5341,Z1659,Z1659⟩,⟨Z2678,Z5992,Z2678,Z2678⟩,⟨Z3417,Z6716,Z3417,Z3417⟩⟩,⟨⟨(R u20 Z876 20),Z4676,(R Z7791 u110 110),(R u20 Z876 20)⟩,⟨(R Z2002 u40 40),(R Z5471 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2880 u40 40),Z6131,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3665,Z6869,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R Z6904 u82 82),(R u65 Z25 65)⟩,⟨(R u20 Z980 20),Z4726,(R Z7845 u110 110),(R u20 Z980 20)⟩,⟨(R u42 Z2090 42),Z5519,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u49 Z2921 49),Z6168,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z268,Z4020,Z7098,Z268⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4864 u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2300,Z5662,Z2300,Z2300⟩,⟨Z3109,Z6338,Z3109,Z3109⟩⟩,⟨⟨Z491,Z4318,(R (R Z7283 u82 82) u110 110),Z491⟩,⟨Z1490,Z5144,Z1490,Z1490⟩,⟨(R u113 Z2539 113),Z5824,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3259 127),Z6655,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4516 u100 100),Z7596,(R u15 Z730 15)⟩,⟨Z1809,(R Z5376 u100 100),Z1809,Z1809⟩,⟨(R u113 Z2744 113),Z6030,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3522,(R Z6751 u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,Z6941,(R u1 Z42 1)⟩,⟨Z1064,Z4767,Z1064,Z1064⟩,⟨(R u42 Z2144 42),Z5541,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u42 Z2977 42),(R Z6211 u82 82),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u102 Z293 102),Z4138,(R Z7159 u110 110),(R u102 Z293 102)⟩,⟨Z1282,Z4903,Z1282,Z1282⟩,⟨(R u42 Z2349 42),(R Z5711 u100 100),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3139 63),Z6538,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4368,Z7322,(R u92 (R u76 Z594 76) 92)⟩,⟨(R u30 Z1508 30),Z5181,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u113 Z2572 113),Z5860,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3292 127),Z6679,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4545,Z7738,(R u79 Z752 79)⟩,⟨(R Z1839 u40 40),Z5410,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u102 Z2791 102),Z6071,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3589,Z6777,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R Z7027 u110 110),(R u65 Z116 65)⟩,⟨(R u30 Z1096 30),Z4809,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2210,Z5577,Z2210,Z2210⟩,⟨(R Z3016 u106 106),(R Z6232 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z349,Z4180,(R Z7183 u82 82),Z349⟩,⟨(R u92 Z1317 92),(R Z5092 u100 100),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5742,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u30 Z3195 30),Z6563,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u15 Z622 15),Z4420,Z7385,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5327,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),Z5959,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3326,Z6702,Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4586 u100 100),(R Z7765 u110 110),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5430,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2826 63),Z6099,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3641,Z6842,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3978,(R Z7047 u82 82),(R u1 Z201 1)⟩,⟨Z1171,Z4837,Z1171,Z1171⟩,⟨(R u42 Z2243 42),(R Z5614 u100 100),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3068,(R Z6278 u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z415 1),Z4282,(R Z7248 u82 82),(R u1 Z415 1)⟩,⟨(R u92 Z1421 92),Z5114,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u49 Z2518 49),(R Z5774 u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),Z6600,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z689,(R Z4476 u100 100),Z7450,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5352,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2696 u84 84) u100 100),Z5999,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3460,(R Z6727 u110 110),Z3460,Z3460⟩⟩,⟨⟨Z889,Z4688,Z7807,Z889⟩,⟨(R u104 Z2013 104),Z5486,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6139,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3680,(R Z6874 u110 110),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3701,(R Z6880 u110 110),(R u1 Z6 1)⟩,⟨Z934,Z4704,Z7816,Z934⟩,⟨(R u104 Z2064 104),Z5501,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6151,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3994,(R Z7052 u82 82),(R u65 Z227 65)⟩,⟨(R u88 Z1216 88),Z4847,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2250,Z5640,Z2250,Z2250⟩,⟨(R Z3094 u28 28),Z6290,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u65 Z441 65),Z4296,(R Z7255 u82 82),(R u65 Z441 65)⟩,⟨(R u92 (R u76 Z1430 76) 92),Z5127,(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨(R u113 Z2528 113),(R Z5779 u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3247 63),Z6612,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z708,Z4494,Z7478,Z708⟩,⟨Z1712,Z5361,Z1712,Z1712⟩,⟨(R u49 Z2705 49),(R Z6014 u110 110),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3491,Z6735,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R Z6915 u82 82),(R u65 Z30 65)⟩,⟨Z1023,Z4754,(R Z7850 u110 110),Z1023⟩,⟨(R Z2131 u106 106),Z5528,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2943 113),(R Z6175 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z275,Z4040,Z7131,Z275⟩,⟨Z1247,Z4882,Z1247,Z1247⟩,⟨Z2319,(R Z5671 u100 100),Z2319,Z2319⟩,⟨Z3114,Z6410,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z524 15),Z4328,(R (R Z7288 u82 82) u110 110),(R u15 Z524 15)⟩,⟨(R Z1495 u94 94),(R Z5151 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2544 49),Z5831,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),Z6663,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4532,(R Z7619 u110 110),(R u15 Z741 15)⟩,⟨Z1817,(R Z5381 u100 100),Z1817,Z1817⟩,⟨(R Z2774 u38 38),(R Z6036 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3540,(R (R Z6760 u82 82) u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,Z6970,(R u65 Z63 65)⟩,⟨Z1075,(R Z4789 u100 100),Z1075,Z1075⟩,⟨(R u42 Z2149 42),(R Z5548 u100 100),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z2992,(R (R Z6218 u82 82) u110 110),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z308 15),Z4148,Z7166,(R u15 Z308 15)⟩,⟨Z1288,Z5077,Z1288,Z1288⟩,⟨Z2358,(R Z5716 u100 100),Z2358,Z2358⟩,⟨(R u127 Z3154 127),Z6548,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4380,Z7330,(R u92 (R u76 Z603 76) 92)⟩,⟨(R u30 Z1513 30),Z5187,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u49 Z2597 49),Z5867,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3298 127),Z6686,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4551,Z7754,(R u15 Z760 15)⟩,⟨(R Z1892 u38 38),Z5415,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2797,Z6083,Z2797,Z2797⟩,⟨Z3614,Z6785,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R Z7032 u110 110),(R u65 Z128 65)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4815,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2218,Z5583,Z2218,Z2218⟩,⟨(R u63 Z3025 63),Z6255,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4254,(R Z7196 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨Z1341,Z5100,Z1341,Z1341⟩,⟨(R Z2475 u40 40),Z5747,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3214,Z6579,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z647 79),(R Z4432 u100 100),(R Z7393 u110 110),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5334,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2658,Z5967,Z2658,Z2658⟩,⟨Z3380,Z6707,Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4636,(R Z7783 u110 110),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5458,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2846 127),Z6107,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3651,Z6847,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,Z6885,(R u1 Z18 1)⟩,⟨(R Z964 u84 84),Z4713,Z7836,(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5506,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6158,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z238 65),Z4004,Z7062,(R u65 Z238 65)⟩,⟨(R u88 Z1223 88),Z4853,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2259,Z5650,Z2259,Z2259⟩,⟨Z3099,Z6311,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z450 65),Z4304,(R Z7264 u82 82),(R u65 Z450 65)⟩,⟨(R u92 (R u76 Z1439 76) 92),Z5135,(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨(R u113 Z2532 113),(R Z5783 u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3251 127),Z6619,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z4502,(R Z7484 u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z1770,Z5367,Z1770,Z1770⟩,⟨(R u49 Z2717 49),Z6019,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3508,Z6742,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z6922,Z35⟩,⟨Z1046,(R Z4758 u100 100),Z1046,Z1046⟩,⟨(R u42 Z2137 42),(R Z5532 u100 100),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u113 Z2953 113),(R Z6196 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z284,Z4048,Z7136,Z284⟩,⟨Z1257,Z4894,Z1257,Z1257⟩,⟨Z2340,Z5698,Z2340,Z2340⟩,⟨Z3118,Z6431,Z3118,Z3118⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4352,(R Z7292 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u30 Z1501 30),(R Z5155 u100 100),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u49 Z2548 49),Z5853,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3269 63),Z6668,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4536,(R Z7627 u110 110),(R u79 Z745 79)⟩,⟨Z1826,Z5396,Z1826,Z1826⟩,⟨(R Z2778 u38 38),Z6050,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3557,Z6764,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,Z6998,(R u65 Z70 65)⟩,⟨Z1083,Z4795,Z1083,Z1083⟩,⟨(R u42 Z2153 42),Z5563,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3004,(R Z6223 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z331 79),Z4160,Z7170,(R u79 Z331 79)⟩,⟨Z1296,Z5083,Z1296,Z1296⟩,⟨(R u42 Z2367 42),Z5729,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3165 127),(R Z6553 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4400,(R Z7358 u110 110),(R u92 (R u76 Z607 76) 92)⟩,⟨(R u30 Z1517 30),Z5191,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u113 Z2622 113),Z5871,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3317,(R Z6691 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z767 15),(R Z4568 u100 100),Z7758,(R u15 Z767 15)⟩,⟨(R u102 Z1899 102),Z5419,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2806,(R Z6088 u110 110),Z2806,Z2806⟩,⟨Z3619,Z6808,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z7036,Z141⟩,⟨(R Z1154 u24 24),Z4821,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2230,(R Z5588 u100 100),Z2230,Z2230⟩,⟨(R u127 Z3050 127),Z6262,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4266,(R Z7200 u82 82),(R u88 Z391 88)⟩,⟨(R Z1366 u28 28),Z5104,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2479 u40 40),Z5751,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R (R Z3227 u94 94) u110 110),(R Z6587 u110 110),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z658 79),Z4456,Z7413,(R u79 Z658 79)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5338,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u20 Z2666 20),Z5978,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3397,Z6713,Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4644,Z7788,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,Z5462,Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z6118,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3658,Z6853,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,Z6900,(R u65 Z22 65)⟩,⟨Z969,Z4720,Z7842,Z969⟩,⟨(R u42 Z2084 42),Z5515,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6163,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z258,(R Z4010 u100 100),Z7080,Z258⟩,⟨(R u88 (R Z1230 u84 84) 88),Z4857,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u76 Z2287 76),Z5659,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u92 Z3106 92),Z6319,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u42 Z478 42),Z4312,(R (R Z7279 u82 82) u110 110),(R u42 Z478 42)⟩,⟨(R u30 Z1454 30),Z5140,(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R u113 Z2536 113),(R Z5787 u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3255 127),Z6626,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4510,Z7588,(R u15 Z727 15)⟩,⟨Z1789,Z5371,Z1789,Z1789⟩,⟨(R u113 Z2733 113),Z6024,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3515,Z6747,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,Z6930,(R u1 Z39 1)⟩,⟨Z1053,Z4764,Z1053,Z1053⟩,⟨(R u42 Z2141 42),Z5538,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2961,(R Z6202 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z290,Z4132,Z7144,Z290⟩,⟨Z1267,Z4900,Z1267,Z1267⟩,⟨(R Z2344 u110 110),Z5706,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3136 63),Z6446,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4362,(R Z7303 u110 110),(R u79 Z556 79)⟩,⟨(R u30 Z1505 30),Z5170,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u113 Z2568 113),Z5857,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3273 63),(R Z6675 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4540,Z7632,(R u79 Z749 79)⟩,⟨Z1833,Z5406,Z1833,Z1833⟩,⟨(R u102 Z2787 102),Z6067,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3575,Z6774,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,Z7022,(R u1 Z92 1)⟩,⟨(R u30 Z1093 30),Z4799,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2189,Z5574,Z2189,Z2189⟩,⟨Z3013,(R Z6228 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z343 79),Z4174,(R Z7175 u82 82),(R u79 Z343 79)⟩,⟨(R u30 Z1306 30),Z5087,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5739,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3185,Z6559,Z3185,Z3185⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4410,Z7375,(R u92 (R u76 Z611 76) 92)⟩,⟨(R u30 Z1522 30),Z5315,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u113 Z2633 113),Z5955,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3321,(R Z6697 u110 110),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z787 79),(R Z4580 u100 100),Z7762,(R u79 Z787 79)⟩,⟨Z1923,Z5427,Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6094,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3635,Z6815,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3954,(R Z7043 u82 82),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1161 88),Z4825,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2240,Z5604,Z2240,Z2240⟩,⟨(R u127 Z3061 127),Z6274,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4272,(R (R Z7223 u82 82) u110 110),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u92 Z1375 92),Z5111,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u49 Z2509 49),(R Z5764 u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3233 63),Z6592,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,Z4470,Z7444,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5346,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2684,Z5994,Z2684,Z2684⟩,⟨Z3418,Z6721,Z3418,Z3418⟩⟩,⟨⟨(R u20 Z877 20),Z4680,(R Z7793 u110 110),(R u20 Z877 20)⟩,⟨(R u104 Z2004 104),(R Z5472 u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6132,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3666,(R Z6870 u110 110),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3746,(R Z6907 u82 82),(R u65 Z26 65)⟩,⟨(R u20 Z986 20),Z4728,Z7846,(R u20 Z986 20)⟩,⟨Z2109,Z5520,Z2109,Z2109⟩,⟨(R u49 Z2927 49),(R Z6170 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z270 u38 38),Z4026,Z7102,(R Z270 u38 38)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z4865 u100 100),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2303,(R Z5664 u100 100),Z2303,Z2303⟩,⟨(R u92 Z3110 92),Z6342,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u76 Z496 76),Z4320,(R Z7284 u82 82),(R u76 Z496 76)⟩,⟨Z1491,Z5145,Z1491,Z1491⟩,⟨(R u113 Z2540 113),Z5825,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3260 127),Z6656,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4522,Z7600,(R u15 Z731 15)⟩,⟨(R Z1812 u100 100),(R Z5377 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2745 113),Z6031,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3524,(R Z6754 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R Z6942 u110 110),(R u1 Z43 1)⟩,⟨Z1070,Z4785,Z1070,Z1070⟩,⟨(R u42 Z2145 42),(R Z5543 u100 100),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2978,(R Z6212 u82 82),Z2978,Z2978⟩⟩,⟨⟨Z294,Z4140,Z7160,Z294⟩,⟨Z1283,Z5073,Z1283,Z1283⟩,⟨Z2351,(R Z5712 u100 100),Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z6539,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z595 76),Z4370,Z7324,(R u76 Z595 76)⟩,⟨(R u30 Z1509 30),Z5182,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u113 Z2573 113),Z5863,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3293 127),Z6680,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4546,Z7739,(R u79 Z753 79)⟩,⟨(R Z1843 u40 40),Z5411,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u102 Z2793 102),Z6078,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3598,Z6778,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,Z7028,(R u65 Z117 65)⟩,⟨(R u88 Z1105 88),Z4811,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2211,Z5579,Z2211,Z2211⟩,⟨(R Z3017 u106 106),Z6234,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z353,Z4182,(R (R Z7184 u82 82) u110 110),Z353⟩,⟨(R u92 Z1318 92),Z5094,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5743,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u30 Z3196 30),Z6566,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u15 Z631 15),Z4422,Z7387,(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5328,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2645,Z5960,Z2645,Z2645⟩,⟨Z3372,Z6703,Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4588 u100 100),Z7766,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1956 102),(R Z5444 u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2834 127),(R Z6102 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3642,Z6843,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3980,(R Z7048 u82 82),(R u1 Z213 1)⟩,⟨Z1181,Z4838,Z1181,Z1181⟩,⟨(R u42 Z2244 42),(R Z5615 u100 100),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3071,(R Z6279 u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),Z4284,(R Z7251 u82 82),(R u1 Z426 1)⟩,⟨(R u92 (R u76 Z1423 76) 92),Z5115,(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨(R u49 Z2524 49),(R Z5775 u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3238 63),Z6607,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u30 Z690 30),Z4482,Z7451,(R u30 Z690 30)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5353 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6006,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3462,Z6728,Z3462,Z3462⟩⟩,⟨⟨Z917,Z4692,Z7809,Z917⟩,⟨Z2029,Z5487,Z2029,Z2029⟩,⟨Z2886,Z6140,Z2886,Z2886⟩,⟨Z3683,Z6875,Z3683,Z3683⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36559 ok36559)
