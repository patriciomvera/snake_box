import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s20610 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080983767000760336) (lf 57349) (lf 57349)) (node (lf 1369129474381381648) (lf 1004393985764278284) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 12765696389844703002650) (lf 828755796904312874) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3391773)) (node (node (lf 13892722831) (lf 1135023662652096536) (lf 13892722831) (lf 13892722831)) (node (lf 136352328261814) (lf 105014769811498) (lf 136352328261814) (lf 136352328261814)) (node (lf 8121032807) (lf 9002857885863061717048) (lf 8121032807) (lf 8121032807)) (lf 3391835)) (node (node (lf 10537361555) (lf 1080966176425066536) (lf 10537361555) (lf 10537361555)) (node (lf 6778691653) (lf 1099000917779185732) (lf 6778691653) (lf 6778691653)) (node (lf 136905641205973) (lf 14496399464) (lf 136905641205973) (lf 136905641205973)) (lf 113262784528408)) (node (node (lf 10805813393) (lf 1080981570527608886) (lf 10805813393) (lf 10805813393)) (node (lf 16174948497) (lf 828743699055116308) (lf 16174948497) (lf 16174948497)) (lf 17249050813) (lf 1135023662652096547))) (node (node (node (lf 1105927) (lf 1116978477548142616) (lf 1105927) (lf 1105927)) (node (lf 7852236851) (lf 1098983321835044876) (lf 7852236851) (lf 7852236851)) (node (lf 138553096568988) (lf 945857082320945200) (lf 138553096568988) (lf 138553096568988)) (lf 3359023)) (node (node (lf 5570207763) (lf 783712103512260636) (lf 5570207763) (lf 5570207763)) (node (lf 4094124061) (lf 860288695843356722) (lf 4094124061) (lf 4094124061)) (node (lf 200119438647402) (lf 972892980581646392) (lf 200119438647402) (lf 200119438647402)) (lf 3211625)) (node (node (lf 10477894764999764770828) (lf 1135039058768003112) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5436399685) (lf 122609505992784) (lf 5436399685) (lf 5436399685)) (lf 16712130791) (lf 85768349704220)) (node (node (lf 100617059377319) (lf 1135009369001033786) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929206034056162730178) (lf 7748461254658811691028) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 2056431) (lf 837748699420622864))) (node (node (node (lf 2885787659) (lf 1135002771930857496) (lf 2885787659) (lf 2885787659)) (node (lf 101717107957927) (lf 105013293449236) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892581) (lf 108858631045168) (lf 1892581) (lf 1892581)) (lf 3440955)) (node (node (lf 1677893637) (lf 9297996768450533867548) (lf 1677893637) (lf 1677893637)) (node (lf 1135012671898730652) (lf 882810542673657912) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 17181843694) (lf 972891881338437692) (lf 17181843694) (lf 17181843694)) (lf 3449251)) (node (node (lf 270359) (lf 1080969475362652206) (lf 270359) (lf 270359)) (node (lf 8634058124478159274122) (lf 134153237332076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 136905775554777) (lf 927848737836482614)) (node (node (lf 1400875) (lf 1116998268757999680) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 9002893894868871446548) (lf 117112149942421) (lf 117112149942421)) (lf 17249050873) (lf 9297861653864642740240))) (node (node (node (lf 1206980094170578948) (lf 927847081589604376) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 66524279136297) (lf 105014501376038) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315693637) (lf 9002857882564526833714) (lf 7315693637) (lf 7315693637)) (lf 3162439)) (node (node (lf 14429642899) (lf 9298140883638609985564) (lf 14429642899) (lf 14429642899)) (node (lf 106115557171361) (lf 1004413780195098684) (lf 106115557171361) (lf 106115557171361)) (node (lf 16309182643) (lf 1098986069003436100) (lf 16309182643) (lf 16309182643)) (lf 107215269134371)) (node (node (lf 1564823) (lf 1135002771931267118) (lf 1564823) (lf 1564823)) (node (lf 114912858300615) (lf 7674728317161321299980) (lf 114912858300615) (lf 114912858300615)) (lf 8255135803) (lf 963877535526600768)) (node (node (lf 1433647) (lf 1117024663211278420) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 7674674288259443916838) (lf 119311441748167) (lf 119311441748167)) (lf 3350935) (lf 9150422809263519252496)))) (node (node (node (node (lf 90119) (lf 1117024658647875600) (lf 90119) (lf 90119)) (node (lf 133603213631667) (lf 860288693293219852) (lf 133603213631667) (lf 133603213631667)) (node (lf 14698504347) (lf 972891880130478122) (lf 14698504347) (lf 14698504347)) (lf 3359007)) (node (node (lf 13892706439) (lf 1135026961187029016) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550665770) (lf 122607492284464) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8255283307) (lf 972885284000137272) (lf 8255283307) (lf 8255283307)) (lf 3375457)) (node (node (lf 12550627475) (lf 9150449844055423057960) (lf 12550627475) (lf 12550627475)) (node (lf 5839118407) (lf 122610043633734) (lf 5839118407) (lf 5839118407)) (lf 1135043461982863572) (lf 13087014936)) (node (node (lf 319523) (lf 1135007169977778230) (lf 319523) (lf 319523)) (node (lf 50033483997203) (lf 936830091722620948) (lf 50033483997203) (lf 50033483997203)) (lf 1056887) (lf 1135024762163740707))) (node (node (node (lf 1368199) (lf 954855485616750616) (lf 1368199) (lf 1368199)) (node (lf 7852204053) (lf 105013292957716) (lf 7852204053) (lf 7852204053)) (node (lf 778327) (lf 1098979471933243440) (lf 778327) (lf 778327)) (lf 3326257)) (node (node (lf 12013707411) (lf 6863008536317934354460) (lf 12013707411) (lf 12013707411)) (node (lf 8389140541) (lf 1004410480989077554) (lf 8389140541) (lf 8389140541)) (node (lf 7449731119) (lf 1098997068683182136) (lf 7449731119) (lf 7449731119)) (lf 3244397)) (node (node (lf 10478020867438799912972) (lf 7822239238048180518958) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 180325276237892) (lf 122609640243282) (lf 180325276237892) (lf 180325276237892)) (lf 16577880247) (lf 1135014318951071772)) (node (node (lf 1035927981531660455) (lf 927847082797678656) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8929206034056095482002) (lf 9002839851673342902292) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2023647) (lf 981863889643962384))) (node (node (node (lf 13624254603) (lf 100062001020952) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925158) (lf 860280998456541222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925351) (lf 1098992666072973360) (lf 1925351) (lf 1925351)) (lf 3375425)) (node (node (lf 83418980732527781374738436) (lf 1080969474154692636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516143) (lf 1004413779926663224) (lf 516143) (lf 516143)) (node (lf 1990771) (lf 1098981670956924988) (lf 1990771) (lf 1990771)) (lf 3219847)) (node (node (lf 778263) (lf 927837187193028654) (lf 778263) (lf 778263)) (node (lf 13624713357) (lf 972858892767887372) (lf 13624713357) (lf 13624713357)) (lf 141303956283577) (lf 1116999922186387510)) (node (node (lf 11745452171) (lf 9298276011418640646208) (lf 11745452171) (lf 11745452171)) (node (lf 134704738771141) (lf 936830093333495828) (lf 134704738771141) (lf 134704738771141)) (lf 17249018049) (lf 7822203192758487072784))) (node (node (node (lf 10537279629) (lf 131954280759320) (lf 10537279629) (lf 10537279629)) (node (lf 8120705081) (lf 1099000915765919782) (lf 8120705081) (lf 8120705081)) (node (lf 2007269) (lf 9002902918560800620594) (lf 2007269) (lf 2007269)) (lf 3293515)) (node (node (lf 963870385950048390) (lf 1117024659453181980) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1153027620231151776) (lf 122608163815484) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 68727597867093) (lf 118760544206918) (lf 68727597867093) (lf 68727597867093)) (lf 107212048171024)) (node (node (lf 8191210140627507527822) (lf 7822284278442500816950) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8191291231262545068174) (lf 118756651892748) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846315707) (lf 1116999922857476160)) (node (node (lf 91277957943849737030778894) (lf 1135024762163822678) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061571270) (lf 7674728331454972461094) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293453) (lf 864770299735310352)))) (node (node (node (node (lf 1597575) (lf 819740897712504856) (lf 1597575) (lf 1597575)) (node (lf 133053390700723) (lf 1004411577950584844) (lf 133053390700723) (lf 133053390700723)) (node (lf 16980336853) (lf 828760191729549360) (lf 16980336853) (lf 16980336853)) (lf 3522847)) (node (node (lf 44533509398541) (lf 136355548954648) (lf 44533509398541) (lf 44533509398541)) (node (lf 102816351084699) (lf 107764957872176) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181262891) (lf 972886383511781432) (lf 7181262891) (lf 7181262891)) (lf 3490145)) (node (node (lf 14698373275) (lf 9150539916047970631720) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768159698950) (lf 1004417079669555274) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023543) (lf 138546787147800)) (node (node (lf 1867944) (lf 864793389479493690) (lf 1867944) (lf 1867944)) (node (lf 102158438020456222141603906) (lf 1098959680723877908) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 1007711) (lf 136352529055840))) (node (node (node (lf 13356032135) (lf 819750793317302296) (lf 13356032135) (lf 13356032135)) (node (lf 11363716799950966112276) (lf 860290892853379092) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1827023) (lf 936856480001851440) (lf 1827023) (lf 1827023)) (lf 3506485)) (node (node (lf 12013756563) (lf 7896026204447548293148) (lf 12013756563) (lf 12013756563)) (node (lf 139101174472891) (lf 105015306682418) (lf 139101174472891) (lf 139101174472891)) (node (lf 16175194287) (lf 7305793462074738245692) (lf 16175194287) (lf 16175194287)) (lf 3482023)) (node (node (lf 103914654638229) (lf 9297978763947629002798) (lf 103914654638229) (lf 103914654638229)) (node (lf 50033081278475) (lf 14497079404) (lf 50033081278475) (lf 50033081278475)) (lf 2039929) (lf 878307492130979886)) (node (node (lf 31339370061863) (lf 1080980471687053376) (lf 31339370061863) (lf 31339370061863)) (node (lf 64327135158293) (lf 7674692292762348781588) (lf 64327135158293) (lf 64327135158293)) (lf 9445859000902036996286) (lf 1134986279256260624))) (node (node (node (lf 13624500363) (lf 864793387331960856) (lf 13624500363) (lf 13624500363)) (node (lf 1515577) (lf 1004403883113906214) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 134148204068912) (lf 1925315) (lf 1925315)) (lf 3522881)) (node (node (lf 116558702747794) (lf 927827291588378652) (lf 116558702747794) (lf 116558702747794)) (node (lf 1564847) (lf 122607895380024) (lf 1564847) (lf 1564847)) (node (lf 16577896691) (lf 936856481612562500) (lf 16577896691) (lf 16577896691)) (lf 3506557)) (node (node (lf 1319055) (lf 954858784957300782) (lf 1319055) (lf 1319055)) (node (lf 1712269) (lf 6936804511016068513804) (lf 1712269) (lf 1712269)) (lf 1153058410315284664) (lf 954870335869190202)) (node (node (lf 15771984011) (lf 131955220545614) (lf 15771984011) (lf 15771984011)) (node (lf 14295802005) (lf 118757188796436) (lf 14295802005) (lf 14295802005)) (lf 3187075) (lf 7084369458605781860368))) (node (node (node (lf 3154255887) (lf 981897974504865816) (lf 3154255887) (lf 3154255887)) (node (lf 35737953443865) (lf 1004403883382341674) (lf 35737953443865) (lf 35737953443865)) (node (lf 7047274535) (lf 1098976173398753330) (lf 7047274535) (lf 7047274535)) (lf 3457359)) (node (node (lf 1261038683667218452) (lf 1080959579355201576) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 581699) (lf 1004413780731969604) (lf 581699) (lf 581699)) (node (lf 8121131093) (lf 118760812642378) (lf 8121131093) (lf 8121131093)) (lf 107212852920344)) (node (node (lf 4362346525) (lf 9150449851752004452406) (lf 4362346525) (lf 4362346525)) (node (lf 1712209) (lf 6936723450620822208532) (lf 1712209) (lf 1712209)) (lf 70926889558125) (lf 981897981551394894)) (node (node (lf 1071961176664227982) (lf 136355548954720) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 1098997067475222566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490065) (lf 927820694518611984)))) (node (node (node (node (lf 106662426919046) (lf 954848888546885656) (lf 106662426919046) (lf 106662426919046)) (node (lf 4094107699) (lf 122610043158540) (lf 4094107699) (lf 4094107699)) (node (lf 2072789) (lf 846777889042399280) (lf 2072789) (lf 2072789)) (lf 3162411)) (node (node (lf 14026940557) (lf 9150341751067296202780) (lf 14026940557) (lf 14026940557)) (node (lf 9224227824150619963546) (lf 122609640030256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15772246187) (lf 7748569360841078079544) (lf 15772246187) (lf 15772246187)) (lf 3309923)) (node (node (lf 18143888187405) (lf 131952670408744) (lf 18143888187405) (lf 18143888187405)) (node (lf 963883583311200390) (lf 111063493050442) (lf 963883583311200390) (lf 963883583311200390)) (lf 8121147447) (lf 878304192388087836)) (node (node (lf 56628540137479) (lf 927843784262795322) (lf 56628540137479) (lf 56628540137479)) (node (lf 133605092925651) (lf 7231952420594004721684) (lf 133605092925651) (lf 133605092925651)) (lf 2105583) (lf 1135043458626453624))) (node (node (node (lf 11275468934) (lf 954858784151683096) (lf 11275468934) (lf 11275468934)) (node (lf 31339772698647) (lf 1004417076045676564) (lf 31339772698647) (lf 31339772698647)) (node (lf 12987084341976450596896) (lf 107759387836464) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3506487)) (node (node (lf 1220629) (lf 9297978754052024352796) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 1098976173398679602) (lf 12953559197) (lf 12953559197)) (node (lf 16040911023) (lf 9002893916859104002108) (lf 16040911023) (lf 16040911023)) (lf 3309941)) (node (node (lf 12684861589) (lf 9150422825756193669166) (lf 12684861589) (lf 12684861589)) (node (lf 15772278987) (lf 12818677864) (lf 15772278987) (lf 15772278987)) (lf 13872528070710259515448) (lf 1116999921649516590)) (node (node (lf 12416524455) (lf 9150548936441364922432) (lf 12416524455) (lf 12416524455)) (node (lf 134704738771155) (lf 7305793440084505690132) (lf 134704738771155) (lf 134704738771155)) (lf 8658067521) (lf 7600761199080276983824))) (node (node (node (lf 15944059559941) (lf 102261024309272) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737953558569) (lf 1004411579695415334) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315726437) (lf 972878686527619122) (lf 7315726437) (lf 7315726437)) (lf 3227973)) (node (node (lf 5838675991) (lf 1080980469271134236) (lf 5838675991) (lf 5838675991)) (node (lf 70922862534705) (lf 1099000916973879352) (lf 70922862534705) (lf 70922862534705)) (node (lf 16577880275) (lf 118760409989188) (lf 16577880275) (lf 16577880275)) (lf 3408255)) (node (node (lf 1269903) (lf 963865984212058158) (lf 1269903) (lf 1269903)) (node (lf 61028197556295) (lf 972878683977482252) (lf 61028197556295) (lf 61028197556295)) (lf 8389615731) (lf 1116999922454822970)) (node (node (lf 1400973) (lf 1135039061318139982) (lf 1400973) (lf 1400973)) (node (lf 1761367) (lf 91266444820518) (lf 1761367) (lf 1761367)) (lf 3252619) (lf 9297978747454954586128))) (node (node (node (lf 5301985295) (lf 981901273039798296) (lf 5301985295) (lf 5301985295)) (node (lf 136902151184567) (lf 1004413778987139114) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577781959) (lf 7674692312553558081592) (lf 16577781959) (lf 16577781959)) (lf 3359063)) (node (node (lf 1946378259) (lf 819747497601056808) (lf 1946378259) (lf 1946378259)) (node (lf 1630403) (lf 122608700686404) (lf 1630403) (lf 1630403)) (node (lf 136905641320661) (lf 1098992666073170000) (lf 136905641320661) (lf 136905641320661)) (lf 107214866432024)) (node (node (lf 6509830169) (lf 954863183003811894) (lf 6509830169) (lf 6509830169)) (node (lf 6510223377) (lf 6936741465019331723284) (lf 6510223377) (lf 6510223377)) (lf 14020102025498824900668) (lf 116554675683363)) (node (node (lf 35737416572945) (lf 14966128703) (lf 35737416572945) (lf 35737416572945)) (node (lf 16644776150) (lf 6789203553321033809962) (lf 16644776150) (lf 16644776150)) (lf 3424537) (lf 1080980468465827856))))) (node (node (node (node (node (lf 90117) (lf 131951059795984) (lf 90117) (lf 90117)) (node (lf 1466419) (lf 1004396184787566604) (lf 1466419) (lf 1466419)) (node (lf 12765696389844702937114) (lf 9002839863767970807850) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3440925)) (node (node (lf 11745222795) (lf 117654187327512) (lf 11745222795) (lf 11745222795)) (node (lf 136351858475176) (lf 122606955855914) (lf 136351858475176) (lf 136351858475176)) (node (lf 8121032805) (lf 7305793459875714990136) (lf 8121032805) (lf 8121032805)) (lf 3440987)) (node (node (lf 10537361547) (lf 9150422822457658785832) (lf 10537361547) (lf 10537361547)) (node (lf 11953940565910645915652) (lf 1004413780866187334) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104664461525) (lf 134154915053672) (lf 139104664461525) (lf 139104664461525)) (lf 116561319460888)) (node (node (lf 12953329821) (lf 981884780768084022) (lf 12953329821) (lf 12953329821)) (node (lf 131955422773392) (lf 846758097833033748) (lf 131955422773392) (lf 131955422773392)) (lf 16980549821) (lf 117660831187030))) (node (node (node (lf 4765048839) (lf 1134992876326060056) (lf 4765048839) (lf 4765048839)) (node (lf 7852154901) (lf 1099000914021089292) (lf 7852154901) (lf 7852154901)) (node (lf 1826911) (lf 118759604289584) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 5570453523) (lf 1080959578549895196) (lf 5570453523) (lf 5570453523)) (node (lf 8389107771) (lf 1004403883919212594) (lf 8389107771) (lf 8389107771)) (node (lf 1639378441399517284) (lf 9002956965054864048184) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3228009)) (node (node (lf 10478020867438799962132) (lf 9298275998224501112872) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 7047012421) (lf 118761350226002) (lf 7047012421) (lf 7047012421)) (lf 16712130775) (lf 107212853477404)) (node (node (lf 96218610196615) (lf 1117024661466447930) (lf 96218610196615) (lf 96218610196615)) (node (lf 8043744303020015894674) (lf 972878684514353172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056415) (lf 864770297587499024))) (node (node (node (lf 5033271307) (lf 837769590141796376) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669491) (lf 122605479493652) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925349) (lf 1098987168514752560) (lf 1925349) (lf 1925349)) (lf 3506491)) (node (node (lf 5704458261) (lf 7600923335263932383260) (lf 5704458261) (lf 5704458261)) (node (lf 532543) (lf 1004410481391730744) (lf 532543) (lf 532543)) (node (lf 16175186128) (lf 936852083566051388) (lf 16175186128) (lf 16175186128)) (lf 3506553)) (node (node (lf 221207) (lf 9150449847353957941294) (lf 221207) (lf 221207)) (node (lf 14027415749) (lf 134155384815724) (lf 14027415749) (lf 14027415749)) (lf 136905775554745) (lf 963877534855512118)) (node (node (lf 10994736874783047434250) (lf 1135012667535917120) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14564368581) (lf 7674737328758622568468) (lf 14564368581) (lf 14564368581)) (lf 17249050865) (lf 1080956279209656336))) (node (node (node (lf 1206980094371930116) (lf 954868679756480536) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 66524279136281) (lf 122606687420454) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564549) (lf 7674728338052042227762) (lf 7852564549) (lf 7852564549)) (lf 3424585)) (node (node (lf 12282159239) (lf 131951865102364) (lf 12282159239) (lf 12282159239)) (node (lf 869299194305118368) (lf 118760075132988) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9224480056519836713138) (lf 972888583474593862) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107212047581200)) (node (node (lf 1826967) (lf 1117024660661141550) (lf 1826967) (lf 1826967)) (node (lf 131405666967751) (lf 972885281047347212) (lf 131405666967751) (lf 131405666967751)) (lf 16980599027) (lf 981891934036115520)) (node (node (lf 26941189349415) (lf 1135039061720793172) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311441748119) (lf 972878685722312742) (lf 119311441748119) (lf 119311441748119)) (lf 3178765) (lf 9297996761853464100880)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135039057157390352) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133602945163411) (lf 1004403881369075724) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003407855771) (lf 1098997067743658026) (lf 138003407855771) (lf 138003407855771)) (lf 3408159)) (node (node (lf 13892968591) (lf 16106913816) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550665754) (lf 105015708942384) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315742795) (lf 882806689014251576) (lf 7315742795) (lf 7315742795)) (lf 3408225)) (node (node (lf 14698111123) (lf 1080977171541508136) (lf 14698111123) (lf 14698111123)) (node (lf 6912860231) (lf 122608834904134) (lf 6912860231) (lf 6912860231)) (lf 1117027414004498644) (lf 16107724824)) (node (node (lf 352291) (lf 1117024661198012470) (lf 352291) (lf 352291)) (node (lf 63228026216531) (lf 945837291111579668) (lf 63228026216531) (lf 63228026216531)) (lf 1056879) (lf 1117012567442522202))) (node (node (node (lf 1630343) (lf 131952669949976) (lf 1630343) (lf 1630343)) (node (lf 7852236821) (lf 860285395295158292) (lf 7852236821) (lf 7852236821)) (node (lf 778319) (lf 882808885621522480) (lf 778319) (lf 778319)) (lf 3375413)) (node (node (lf 14161191059) (lf 7084369465202851627036) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311901) (lf 1004411580500721714) (lf 68723839311901) (lf 68723839311901)) (node (lf 16175194347) (lf 101162318364728) (lf 16175194347) (lf 16175194347)) (lf 3309933)) (node (node (lf 103914386186389) (lf 819750796135940142) (lf 103914386186389) (lf 103914386186389)) (node (lf 180326886932550) (lf 1099000918718709842) (lf 180326886932550) (lf 180326886932550)) (lf 16577781975) (lf 878301994170105896)) (node (node (lf 1035923583082487942) (lf 1080977173152120896) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1744981) (lf 7231970434992514236436) (lf 1744981) (lf 1744981)) (lf 2023615) (lf 79171279847440))) (node (node (node (lf 11476787339) (lf 131953609588760) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925142) (lf 860285396503117862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990887) (lf 1098993765584617520) (lf 1990887) (lf 1990887)) (lf 3408193)) (node (node (lf 10470203538) (lf 9150449837458353291292) (lf 10470203538) (lf 10470203538)) (node (lf 1581247) (lf 1004418177973239864) (lf 1581247) (lf 1581247)) (node (lf 7852679251) (lf 972886384317087812) (lf 7852679251) (lf 7852679251)) (lf 3375485)) (node (node (lf 86441664369572614215221262) (lf 1080977171944161326) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663117) (lf 882782497342357516) (lf 1663117) (lf 1663117)) (lf 136905641107641) (lf 1135014320695902262)) (node (node (lf 15772016811) (lf 954876377143345230) (lf 15772016811) (lf 15772016811)) (node (lf 119311307415701) (lf 9002947938064399990804) (lf 119311307415701) (lf 119311307415701)) (lf 17248952513) (lf 783705506442493968))) (node (node (node (lf 10537279629) (lf 1116998268757737496) (lf 10537279629) (lf 10537279629)) (node (lf 3825541145) (lf 860285396771553322) (lf 3825541145) (lf 3825541145)) (node (lf 1876165) (lf 936846586007912498) (lf 1876165) (lf 1876165)) (lf 3359055)) (node (node (lf 10330428900450345598996) (lf 1135039057962696732) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1153027620231119008) (lf 1098983325056270396) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8389599349) (lf 118760544239686) (lf 8389599349) (lf 8389599349)) (lf 131954482741264)) (node (node (lf 1318945) (lf 7896071254737473241142) (lf 1318945) (lf 1318945)) (node (lf 8781650092566125297806) (lf 1098955282677825548) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16846250171) (lf 1135014321366990912)) (node (node (lf 855780147877691534) (lf 9298276023513268551766) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191327264458147414166) (lf 972885282792177702) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326221) (lf 1080969473349386256)))) (node (node (node (node (lf 1204363) (lf 837755296490422296) (lf 1204363) (lf 1204363)) (node (lf 133053122240658) (lf 1004413776973873164) (lf 133053122240658) (lf 133053122240658)) (node (lf 14698586269) (lf 936846584397054000) (lf 14698586269) (lf 14698586269)) (lf 3162407)) (node (node (lf 10035389081661512728588) (lf 138554572242968) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 138001260109979) (lf 108864469516336) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040943819) (lf 891813888269008952) (lf 16040943819) (lf 16040943819)) (lf 3514795)) (node (node (lf 8043618171440365453450) (lf 9298113868637915480104) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 1004418179181199434) (lf 127008023109831) (lf 127008023109831)) (lf 8121147507) (lf 138551552344088)) (node (node (lf 1368103) (lf 1080969476167958586) (lf 1368103) (lf 1368103)) (node (lf 102158438002440724053245970) (lf 6789203541226405904404) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 115457138689183988937637950) (lf 138551552344160))) (node (node (node (lf 11342585991) (lf 837765192095219736) (lf 11342585991) (lf 11342585991)) (node (lf 1387172460931514388) (lf 882810540257738772) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 1585337444088922192) (lf 945863679390810160) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3359031)) (node (node (lf 14161240211) (lf 819740900531290140) (lf 14161240211) (lf 14161240211)) (node (lf 12685107357) (lf 122607492726834) (lf 12685107357) (lf 12685107357)) (node (lf 16040943823) (lf 7674728343549600366652) (lf 16040943823) (lf 16040943823)) (lf 3178869)) (node (node (lf 10805813397) (lf 7822257252446690033710) (lf 10805813397) (lf 10805813397)) (node (lf 12175328513094792527882) (lf 14967046252) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 66528306077753) (lf 95663954616366)) (node (node (lf 57727649128487) (lf 9150539929242110165056) (lf 57727649128487) (lf 57727649128487)) (node (lf 64327135043605) (lf 846758100785922068) (lf 64327135043605) (lf 64327135043605)) (lf 2105473) (lf 6715317483540607893520))) (node (node (node (lf 7453250302387237781643) (lf 927843783054671896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362543159) (lf 860290894061338662) (lf 4362543159) (lf 4362543159)) (node (lf 1990851) (lf 134148204101680) (lf 1990851) (lf 1990851)) (lf 3547567)) (node (node (lf 14228357269) (lf 1080977170736201756) (lf 14228357269) (lf 14228357269)) (node (lf 1581121) (lf 105015709368376) (lf 1581121) (lf 1581121)) (node (lf 16846332147) (lf 936856481880997956) (lf 16846332147) (lf 16846332147)) (lf 3539325)) (node (node (lf 1564833) (lf 1080980470479093806) (lf 1564833) (lf 1564833)) (node (lf 1613965) (lf 7231952416195958210572) (lf 1613965) (lf 1613965)) (lf 1121531563521802424) (lf 981891933633462330)) (node (node (lf 102816082649227) (lf 1117005965339394126) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443416725) (lf 1098997066267262996) (lf 16443416725) (lf 16443416725)) (lf 3195139) (lf 819734303461523472))) (node (node (node (lf 5301739535) (lf 113256140750872) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023577) (lf 1004406082405629994) (lf 66524816023577) (lf 66524816023577)) (node (lf 6912794663) (lf 1098976173398786098) (lf 6912794663) (lf 6912794663)) (lf 3490127)) (node (node (lf 1261038684137005078) (lf 9150368779262130241576) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 614467) (lf 1004418178778546244) (lf 614467) (lf 614467)) (node (lf 8389566549) (lf 1098997069891141706) (lf 8389566549) (lf 8389566549)) (lf 107213658325016)) (node (node (lf 6509830173) (lf 9298023804341949300790) (lf 6509830173) (lf 6509830173)) (node (lf 6510223439) (lf 972868788909555732) (lf 6510223439) (lf 6510223439)) (lf 68727329366077) (lf 113262784675918)) (node (node (lf 35737416622121) (lf 138554572243040) (lf 35737416622121) (lf 35737416622121)) (node (lf 136903762043093) (lf 1098969576328986662) (lf 136903762043093) (lf 136903762043093)) (lf 3326229) (lf 1080977169930895376)))) (node (node (node (node (lf 1409392645) (lf 963856087935844376) (lf 1409392645) (lf 1409392645)) (node (lf 3825623061) (lf 105012756545548) (lf 3825623061) (lf 3825623061)) (node (lf 1745053) (lf 882806686598234160) (lf 1745053) (lf 1745053)) (lf 3195179)) (node (node (lf 14027071633) (lf 7084333436405832597532) (lf 14027071633) (lf 14027071633)) (node (lf 9224227823600260169882) (lf 14497079344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126030764498567338) (lf 972891881070002232) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3342691)) (node (node (lf 33537319477261) (lf 1116985074618466344) (lf 33537319477261) (lf 33537319477261)) (node (lf 1035941177349128326) (lf 122609103339594) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7986798679) (lf 878307490923020316)) (node (node (lf 88859811120685952419553314) (lf 963872581281824826) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 118211795902611) (lf 7305739396888977145876) (lf 118211795902611) (lf 118211795902611)) (lf 2105567) (lf 702640708586242064))) (node (node (node (lf 1376390) (lf 95663954444312) (lf 1376390) (lf 1376390)) (node (lf 65424767508519) (lf 118760074805268) (lf 65424767508519) (lf 65424767508519)) (node (lf 12987084341976450596896) (lf 1098986069003108400) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3522871)) (node (node (lf 1677893651) (lf 7084387479601361141788) (lf 1677893651) (lf 1677893651)) (node (lf 16980123837) (lf 1099000916571226162) (lf 16980123837) (lf 16980123837)) (node (lf 16040714415) (lf 7674737350748855124028) (lf 16040714415) (lf 16040714415)) (lf 3252619)) (node (node (lf 12684861581) (lf 9297996778346138517550) (lf 12684861581) (lf 12684861581)) (node (lf 13893197963) (lf 14966161512) (lf 13893197963) (lf 13893197963)) (lf 13872496543863466164280) (lf 1135014320159031342)) (node (node (lf 1384615) (lf 9298122889031309770816) (lf 1384615) (lf 1384615)) (node (lf 119311307530389) (lf 7674728321559367811092) (lf 119311307530389) (lf 119311307530389)) (lf 8658034785) (lf 702640713149677584))) (node (node (node (lf 9887580933094851559428) (lf 131953878056984) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737953558553) (lf 909832139229970470) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852597349) (lf 828760194950823986) (lf 7852597349) (lf 7852597349)) (lf 3260741)) (node (node (lf 3691175955) (lf 963856088607408156) (lf 3691175955) (lf 3691175955)) (node (lf 96718788228421268288241696) (lf 882810542942093372) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577880243) (lf 118760410021956) (lf 16577880243) (lf 16577880243)) (lf 3441023)) (node (node (lf 1564827) (lf 981880382721572910) (lf 1564827) (lf 1564827)) (node (lf 43435743043599) (lf 828739304229896204) (lf 43435743043599) (lf 43435743043599)) (lf 8389615707) (lf 1135014320964337722)) (node (node (lf 12684976269) (lf 9298276019115222040654) (lf 12684976269) (lf 12684976269)) (node (lf 65426781003847) (lf 1098969576328527910) (lf 65426781003847) (lf 65426781003847)) (lf 3293443) (lf 7084387473004291375120))) (node (node (node (lf 9731956875) (lf 116554675683352) (lf 9731956875) (lf 9731956875)) (node (lf 136901614297257) (lf 1004418177033715754) (lf 136901614297257) (lf 136901614297257)) (node (lf 16577781927) (lf 972880885953560632) (lf 16577781927) (lf 16577781927)) (lf 3424599)) (node (node (lf 3959660571) (lf 1080963977401778216) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 107764958199876) (lf 1663171) (lf 1663171)) (node (lf 139104664576213) (lf 118761349513298) (lf 139104664576213) (lf 139104664576213)) (lf 105557411520536)) (node (node (lf 4362346513) (lf 1080980471015964726) (lf 4362346513) (lf 4362346513)) (node (lf 16174948559) (lf 972870987932844052) (lf 16174948559) (lf 16174948559)) (lf 16980599029) (lf 116561319559252)) (node (node (lf 11215908654132681310224) (lf 860268902083624972) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16644776148) (lf 9002812842170206535722) (lf 16644776148) (lf 16644776148)) (lf 3490073) (lf 963849491537641488))))) (node (node (node (node (node (lf 286725) (lf 1116971880478933008) (lf 286725) (lf 286725)) (node (lf 3959873587) (lf 122604942131212) (lf 3959873587) (lf 3959873587)) (node (lf 14698569931) (lf 7674728333653995716650) (lf 14698569931) (lf 14698569931)) (lf 3490077)) (node (node (lf 13892706443) (lf 131955757334552) (lf 13892706443) (lf 13892706443)) (node (lf 136352328261800) (lf 1099000916034355242) (lf 136352328261800) (lf 136352328261800)) (node (lf 8121032745) (lf 7674728341350577111096) (lf 8121032745) (lf 8121032745)) (lf 3539291)) (node (node (lf 12550643867) (lf 7822284270745919422504) (lf 12550643867) (lf 12550643867)) (node (lf 125358554259650) (lf 1004417079401119814) (lf 125358554259650) (lf 125358554259650)) (node (lf 9298276040563618513108) (lf 134154915053676) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 117660831105048)) (node (node (lf 12953329809) (lf 131953609932854) (lf 12953329809) (lf 12953329809)) (node (lf 50033618231379) (lf 882786895388868628) (lf 50033618231379) (lf 50033618231379)) (lf 1153060609606975676) (lf 131955757334563))) (node (node (node (lf 1171591) (lf 819747494782369816) (lf 1171591) (lf 1171591)) (node (lf 4094107669) (lf 860278798225293332) (lf 4094107669) (lf 4094107669)) (node (lf 794719) (lf 101162049536048) (lf 794719) (lf 794719)) (lf 3211569)) (node (node (lf 10134659219) (lf 9150368772665060474908) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860061) (lf 1004406082942500914) (lf 68723570860061) (lf 68723570860061)) (node (lf 200119438647396) (lf 118759604682808) (lf 200119438647396) (lf 200119438647396)) (lf 3342697)) (node (node (lf 10478020867438799962124) (lf 6863008546213539004462) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 7047094343) (lf 122610043732050) (lf 7047094343) (lf 7047094343)) (lf 16712130743) (lf 131954482839580)) (node (node (lf 127005338443943) (lf 1135039059975962682) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929188018558074372242) (lf 828743702276407316) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2056383) (lf 927820693310210064))) (node (node (node (lf 5033517067) (lf 864791188308672536) (lf 5033517067) (lf 5033517067)) (node (lf 100617327796375) (lf 1098983322371915796) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990885) (lf 118761215098928) (lf 1990885) (lf 1990885)) (lf 3522875)) (node (node (lf 1946329093) (lf 7896071240443822080028) (lf 1946329093) (lf 1946329093)) (node (lf 516155) (lf 891817741928415288) (lf 516155) (lf 516155)) (node (lf 140753663541456) (lf 118759873118268) (lf 140753663541456) (lf 140753663541456)) (lf 3539321)) (node (node (lf 778267) (lf 9298023799943902789678) (lf 778267) (lf 778267)) (node (lf 1712331) (lf 666609713886167052) (lf 1712331) (lf 1712331)) (lf 136905775325369) (lf 107214598307894)) (node (node (lf 10994736881380117200906) (lf 1117024661869101120) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16443449557) (lf 891794097059708948) (lf 16443449557) (lf 16443449557)) (lf 17249050817) (lf 9150341744470226436112))) (node (node (node (lf 9731940491) (lf 963875879145439256) (lf 9731940491) (lf 9731940491)) (node (lf 4362543145) (lf 105014501408806) (lf 4362543145) (lf 4362543145)) (node (lf 13134604257418583777348) (lf 9002893911361545863218) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3457353)) (node (node (lf 14429642887) (lf 1116978477548699676) (lf 14429642887) (lf 14429642887)) (node (lf 1153027620231151800) (lf 122610043551804) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2007157) (lf 972891882009526342) (lf 2007157) (lf 2007157)) (lf 878287698908119056)) (node (node (lf 1564815) (lf 1135039059170656302) (lf 1564815) (lf 1564815)) (node (lf 131405532717255) (lf 972886380558991372) (lf 131405532717255) (lf 131405532717255)) (lf 16980599019) (lf 107215269396544)) (node (node (lf 26941189316623) (lf 131955757416534) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441649815) (lf 828753597881057318) (lf 119311441649815) (lf 119311441649815)) (lf 3195149) (lf 7600923328666862616592)))) (node (node (node (node (lf 1138823) (lf 9298275985030361579536) (lf 1138823) (lf 1138823)) (node (lf 133603213598867) (lf 1004406080392364044) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 1098971775352242218) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3440927)) (node (node (lf 1187857) (lf 136347495694360) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550600218) (lf 105015977410608) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315742763) (lf 9002893914660080746552) (lf 7315742763) (lf 7315742763)) (lf 3440993)) (node (node (lf 12550627467) (lf 9150512894450206359592) (lf 12550627467) (lf 12550627467)) (node (lf 5302181895) (lf 122608834936902) (lf 5302181895) (lf 5302181895)) (lf 1135041812513980628) (lf 136352529055768)) (node (node (lf 417827) (lf 1135039059707527222) (lf 417827) (lf 417827)) (node (lf 50033618214931) (lf 118757188304916) (lf 50033618214931) (lf 50033618214931)) (lf 1056863) (lf 1135026961187029027))) (node (node (node (lf 13355835527) (lf 1116985074618007576) (lf 13355835527) (lf 13355835527)) (node (lf 1387141674337452052) (lf 860288693830090772) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1827035) (lf 118759872757808) (lf 1827035) (lf 1827035)) (lf 3391797)) (node (node (lf 12013723795) (lf 7600878299267658596380) (lf 12013723795) (lf 12013723795)) (node (lf 8389107741) (lf 1004413779524010034) (lf 8389107741) (lf 8389107741)) (node (lf 16175194343) (lf 1098979471933636664) (lf 16175194343) (lf 16175194343)) (lf 3342701)) (node (node (lf 10537361557) (lf 1080963977804431406) (lf 10537361557) (lf 10537361557)) (node (lf 1663051) (lf 14497079400) (lf 1663051) (lf 1663051)) (lf 16577781943) (lf 131954482937896)) (node (node (lf 1035927981128999046) (lf 9150512907644345892928) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 64327135158341) (lf 7305757411287486660628) (lf 64327135158341) (lf 64327135158341)) (lf 1958111) (lf 131951059206160))) (node (node (node (lf 11476885643) (lf 1116992771199516696) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651826838) (lf 1004400584578973734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892547) (lf 14496366640) (lf 1892547) (lf 1892547)) (lf 3440961)) (node (node (lf 116558702747794) (lf 9298023790048298139676) (lf 116558702747794) (lf 116558702747794)) (node (lf 1564859) (lf 118760075100216) (lf 1564859) (lf 1564859)) (node (lf 7852679219) (lf 9002902928456405270596) (lf 7852679219) (lf 7852679219)) (lf 3391869)) (node (node (lf 1319067) (lf 9150512897748741242926) (lf 1319067) (lf 1319067)) (node (lf 1712325) (lf 118756651433996) (lf 1712325) (lf 1712325)) (lf 141303956054201) (lf 878307492936286266)) (node (node (lf 12550758539) (lf 963883576398102606) (lf 12550758539) (lf 12550758539)) (node (lf 134704738771093) (lf 972892978165727252) (lf 134704738771093) (lf 134704738771093)) (lf 1157563659344281792) (lf 1080959577744588816))) (node (node (node (lf 1187981) (lf 1135012667535654936) (lf 1187981) (lf 1187981)) (node (lf 8120639529) (lf 1004400584847409194) (lf 8120639529) (lf 8120639529)) (node (lf 1892455) (lf 9002947954557074407474) (lf 1892455) (lf 1892455)) (lf 3408207)) (node (node (lf 1261025489527685140) (lf 9298275991627431346204) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1597507) (lf 1099000917242314812) (lf 1597507) (lf 1597507)) (node (lf 66528306045013) (lf 1098987168515031110) (lf 66528306045013) (lf 66528306045013)) (lf 1116999919636250640)) (node (node (lf 2214830105) (lf 864791190456238134) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092566125265038) (lf 1098955282677858316) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846119099) (lf 954876383787122766)) (node (node (lf 1071961176664260774) (lf 131956025851994) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571222) (lf 972891879862042662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3440913) (lf 9150449830861283524624)))) (node (node (node (node (lf 1597579) (lf 864776894657298456) (lf 1597579) (lf 1597579)) (node (lf 133053390676114) (lf 1004418175020449804) (lf 133053390676114) (lf 133053390676114)) (node (lf 2072795) (lf 97863514603568) (lf 2072795) (lf 2072795)) (lf 3211559)) (node (node (lf 10035389090458612408334) (lf 1135043453861691416) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 9224227824150620029098) (lf 122608834625584) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040943787) (lf 9002902921859335503928) (lf 16040943787) (lf 16040943787)) (lf 3539297)) (node (node (lf 1286173) (lf 1080981569588084776) (lf 1286173) (lf 1286173)) (node (lf 118211393151111) (lf 118760813355082) (lf 118211393151111) (lf 118211393151111)) (lf 8121147495) (lf 878297595318222876)) (node (node (lf 30239724216359) (lf 9150449853951027707962) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438020455122562727954) (lf 6936777493816350752788) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2105595) (lf 136355549569144))) (node (node (node (lf 11275468934) (lf 864786790262095896) (lf 11275468934) (lf 11275468934)) (node (lf 1499191) (lf 1004410478975811604) (lf 1499191) (lf 1499191)) (node (lf 1585320401457250336) (lf 118760409694256) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408183)) (node (node (lf 14161436819) (lf 1080963976596471836) (lf 14161436819) (lf 14161436819)) (node (lf 16980091067) (lf 122607492759602) (lf 16980091067) (lf 16980091067)) (node (lf 16040943791) (lf 972885284268572732) (lf 16040943791) (lf 16040943791)) (lf 3228021)) (node (node (lf 12684894365) (lf 837765194645454894) (lf 12684894365) (lf 12684894365)) (node (lf 12175328519691862294538) (lf 134154915668084) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 70926621024313) (lf 107214061436974)) (node (node (lf 57728185999399) (lf 963875879816708160) (lf 57728185999399) (lf 57728185999399)) (node (lf 14564368595) (lf 846758101054357524) (lf 14564368595) (lf 14564368595)) (lf 8658067577) (lf 6862891436130552741904))) (node (node (node (lf 1155085) (lf 954865381221548056) (lf 1155085) (lf 1155085)) (node (lf 3825655833) (lf 882810541465698342) (lf 3825655833) (lf 3825655833)) (node (lf 1089999768121016514) (lf 6936804531906789441586) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3178821)) (node (node (lf 1237015) (lf 9150512887853136592924) (lf 1237015) (lf 1237015)) (node (lf 35738222010417) (lf 122607895412792) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443662547) (lf 9002947964452679057476) (lf 16443662547) (lf 16443662547)) (lf 3359103)) (node (node (lf 1826977) (lf 9150539919346505515054) (lf 1826977) (lf 1826977)) (node (lf 114362766885004) (lf 7305739392490930634764) (lf 114362766885004) (lf 114362766885004)) (lf 1153058410315055288) (lf 107214866743354)) (node (node (lf 1053944579064422538) (lf 1135020364117311566) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134704470204565) (lf 1098959680724336660) (lf 134704470204565) (lf 134704470204565)) (lf 3219847) (lf 1080963975791165456))) (node (node (node (lf 5301723147) (lf 131955220398104) (lf 5301723147) (lf 5301723147)) (node (lf 66524279021593) (lf 882810541734133802) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040911047) (lf 7231970454783723536440) (lf 16040911047) (lf 16040911047)) (lf 3539279)) (node (node (lf 1261038684137005076) (lf 7084369471799921393704) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 680003) (lf 122610043617348) (lf 680003) (lf 680003)) (node (lf 112434676557187077582389332) (lf 118761215295568) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 107214061027352)) (node (node (lf 2214797329) (lf 927841585239539766) (lf 2214797329) (lf 2214797329)) (node (lf 5436465169) (lf 747678908983590932) (lf 5436465169) (lf 5436465169)) (lf 114852675792889672658419772) (lf 131955221356622)) (node (node (lf 26941189333009) (lf 1135043453861691488) (lf 26941189333009) (lf 26941189333009)) (node (lf 14564376788) (lf 1098969576329019430) (lf 14564376788) (lf 14564376788)) (lf 3375385) (lf 9150512881256066826256)))) (node (node (node (node (lf 4630618117) (lf 85768349646872) (lf 4630618117) (lf 4630618117)) (node (lf 7852204083) (lf 122604942589964) (lf 7852204083) (lf 7852204083)) (node (lf 16980287645) (lf 891813885987192880) (lf 16980287645) (lf 16980287645)) (lf 3309867)) (node (node (lf 936836693155233932) (lf 7600842270470639566876) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1548349) (lf 12818645040) (lf 1548349) (lf 1548349)) (node (lf 1639378441399517284) (lf 936849884542795832) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3424613)) (node (node (lf 33537050976269) (lf 1134999473396383784) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575395639430) (lf 1099000918181838922) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7986667575) (lf 927848736091652124)) (node (node (lf 88859811084653856798556166) (lf 131953878368314) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605361377491) (lf 7453313349478921994260) (lf 133605361377491) (lf 133605361377491)) (lf 2105535) (lf 783705503086870544))) (node (node (node (lf 1376400) (lf 131953072652312) (lf 1376400) (lf 1376400)) (node (lf 93694038668630720082395158) (lf 105013293416468) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 876645) (lf 936857579513495600) (lf 876645) (lf 876645)) (lf 3359035)) (node (node (lf 1946361877) (lf 1080966175619760156) (lf 1946361877) (lf 1946361877)) (node (lf 139101174472861) (lf 860290895269298232) (lf 139101174472861) (lf 139101174472861)) (node (lf 8855513644349823500462) (lf 972886383780216892) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375481)) (node (node (lf 6936696433977169445004) (lf 7822284274044454305838) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14698504331) (lf 134153237332072) (lf 14698504331) (lf 14698504331)) (lf 13872528070710259417144) (lf 878304194132918326)) (node (node (lf 12416524455) (lf 1080983770221985856) (lf 12416524455) (lf 12416524455)) (node (lf 16443416787) (lf 972885281584218132) (lf 16443416787) (lf 16443416787)) (lf 8658034753) (lf 1080949682139791376))) (node (node (node (lf 1206973497100812292) (lf 1116994970222805016) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 66524816023607) (lf 1004413778718703654) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047258181) (lf 828760195219259442) (lf 7047258181) (lf 7047258181)) (lf 3293509)) (node (node (lf 5838921751) (lf 9150548916650155622428) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288176160) (lf 1004410481660166204) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16846315731) (lf 1098997069488488516) (lf 16846315731) (lf 16846315731)) (lf 3506559)) (node (node (lf 1826971) (lf 131953073061934) (lf 1826971) (lf 1826971)) (node (lf 100949364644900102929465358) (lf 9002839847275296391180) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389615675) (lf 927848738507571264)) (node (node (lf 1548429) (lf 1080981572540874836) (lf 1548429) (lf 1548429)) (node (lf 47834326425623) (lf 6789203551122010554406) (lf 47834326425623) (lf 47834326425623)) (lf 3318163) (lf 837748701971038224))) (node (node (node (lf 9731956871) (lf 131955623100440) (lf 9731956871) (lf 9731956871)) (node (lf 136902151184553) (lf 118760074985514) (lf 136902151184553) (lf 136902151184553)) (node (lf 15503777959) (lf 846777891995222072) (lf 15503777959) (lf 15503777959)) (lf 3473751)) (node (node (lf 6107144219) (lf 9150404808059149271080) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 122608700719172) (lf 1728707) (lf 1728707)) (node (lf 139104933028069) (lf 118761349546066) (lf 139104933028069) (lf 139104933028069)) (lf 105557613084696)) (node (node (lf 6509830161) (lf 9150539923744552026166) (lf 6509830161) (lf 6509830161)) (node (lf 14027448465) (lf 9002776801278559600660) (lf 14027448465) (lf 14027448465)) (lf 139105067245757) (lf 131955623100451)) (node (node (lf 1369129474381430824) (lf 1004384090159480844) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1794139) (lf 7674674290458467172394) (lf 1794139) (lf 1794139)) (lf 3522841) (lf 1080981567977472016))))) (node (node (node (node (node (lf 548869) (lf 1134986279256850448) (lf 548869) (lf 548869)) (node (lf 102816619585683) (lf 1004400582834143244) (lf 102816619585683) (lf 102816619585683)) (node (lf 14698569883) (lf 972885283060613162) (lf 14698569883) (lf 14698569883)) (lf 3522845)) (node (node (lf 11745222791) (lf 119853210615832) (lf 11745222791) (lf 11745222791)) (node (lf 33539064487979) (lf 105015306240048) (lf 33539064487979) (lf 33539064487979)) (node (lf 13282196222757368004648) (lf 7748515317645549535288) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3318163)) (node (node (lf 14698127515) (lf 1080969474959999016) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 1004418178912763974) (lf 1630279) (lf 1630279)) (node (lf 1135043461982863588) (lf 134148204101736) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 119859854393368)) (node (node (lf 105563922071696) (lf 1116992771199860790) (lf 105563922071696) (lf 105563922071696)) (node (lf 63228026200147) (lf 891794094777827348) (lf 63228026200147) (lf 63228026200147)) (lf 1056891) (lf 131955758227542))) (node (node (node (lf 1237127) (lf 864783491727163416) (lf 1237127) (lf 1237127)) (node (lf 7852236857) (lf 860280997248581652) (lf 7852236857) (lf 7852236857)) (node (lf 778331) (lf 101162317971504) (lf 778331) (lf 778331)) (lf 3309873)) (node (node (lf 10403094675) (lf 9297942725255005323292) (lf 10403094675) (lf 10403094675)) (node (lf 4362575901) (lf 882810542271004722) (lf 4362575901) (lf 4362575901)) (node (lf 1957999) (lf 118759604715576) (lf 1957999) (lf 1957999)) (lf 3178861)) (node (node (lf 10478020865789331144716) (lf 7084369475098456277038) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7047094341) (lf 122609640210514) (lf 7047094341) (lf 7047094341)) (lf 16577880279) (lf 1116999920441557020)) (node (node (lf 100616656707719) (lf 7822347334334842257472) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929206032956583854226) (lf 828743702544842772) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2023663) (lf 954842291477086224))) (node (node (node (lf 9597722763) (lf 954863182198259736) (lf 9597722763) (lf 9597722763)) (node (lf 7010591510958326464662) (lf 1099000914557960212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876163) (lf 114356189265968) (lf 1876163) (lf 1876163)) (lf 3350935)) (node (node (lf 5704491029) (lf 864776896805077020) (lf 5704491029) (lf 5704491029)) (node (lf 516151) (lf 1004411580903374904) (lf 516151) (lf 516151)) (node (lf 17181843664) (lf 1098997068951617596) (lf 17181843664) (lf 17181843664)) (lf 3187075)) (node (node (lf 188431) (lf 7822347324439237607470) (lf 188431) (lf 188431)) (node (lf 1663173) (lf 6789068428839538032652) (lf 1663173) (lf 1663173)) (lf 141303956283609) (lf 131954483052598)) (node (node (lf 12550791339) (lf 1135039060378615872) (lf 12550791339) (lf 12550791339)) (node (lf 14564368533) (lf 9002902902068126203924) (lf 14564368533) (lf 14564368533)) (lf 17249018097) (lf 7084333429808762830864))) (node (node (node (lf 10537246859) (lf 105559559241752) (lf 10537246859) (lf 10537246859)) (node (lf 4362543129) (lf 1098983323579875366) (lf 4362543129) (lf 4362543129)) (node (lf 16443547845) (lf 7674737345251296985138) (lf 16443547845) (lf 16443547845)) (lf 3162443)) (node (node (lf 14429905047) (lf 1134992876326617116) (lf 14429905047) (lf 14429905047)) (node (lf 9445602264933595545760) (lf 105015977771068) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121131123) (lf 9002947965552190685254) (lf 8121131123) (lf 8121131123)) (lf 878307490117713936)) (node (node (lf 1826959) (lf 9298276001523035996206) (lf 1826959) (lf 1826959)) (node (lf 8781650092566125297862) (lf 972891878117212172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16980598971) (lf 131954483134528)) (node (node (lf 61026184060967) (lf 1117010363385905238) (lf 61026184060967) (lf 61026184060967)) (node (lf 118211661586583) (lf 9002839861568947552294) (lf 118211661586583) (lf 118211661586583)) (lf 3244301) (lf 7896071233846752313360)))) (node (node (node (node (lf 1204359) (lf 783712100156669976) (lf 1204359) (lf 1204359)) (node (lf 102266796662930) (lf 1004410478438940684) (lf 102266796662930) (lf 102266796662930)) (node (lf 1794261) (lf 1098971775352274986) (lf 1794261) (lf 1794261)) (lf 3490079)) (node (node (lf 26939175854093) (lf 138546787385368) (lf 26939175854093) (lf 26939175854093)) (node (lf 103916399648923) (lf 122608163455024) (lf 103916399648923) (lf 103916399648923)) (node (lf 8255266891) (lf 7674737348549831868472) (lf 8255266891) (lf 8255266891)) (lf 3473761)) (node (node (lf 14698111115) (lf 1080980470076440616) (lf 14698111115) (lf 14698111115)) (node (lf 47834057990151) (lf 1099000917913403462) (lf 47834057990151) (lf 47834057990151)) (lf 1135043461982748884) (lf 138546786885656)) (node (node (lf 1876137) (lf 9298276005921082507318) (lf 1876137) (lf 1876137)) (node (lf 63228026183699) (lf 81370840170516) (lf 63228026183699) (lf 63228026183699)) (lf 1007735) (lf 16107724896))) (node (node (node (lf 13355901063) (lf 1134999473395925016) (lf 13355901063) (lf 13355901063)) (node (lf 1387172460931514418) (lf 1004403881905946644) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1827031) (lf 891820483057057840) (lf 1827031) (lf 1827031)) (lf 3424565)) (node (node (lf 14161207443) (lf 7822239228152575868956) (lf 14161207443) (lf 14161207443)) (node (lf 12953559227) (lf 118760075051058) (lf 12953559227) (lf 12953559227)) (node (lf 16175194319) (lf 1098979471933669432) (lf 16175194319) (lf 16175194319)) (lf 3285391)) (node (node (lf 12684861595) (lf 9150404811357684154414) (lf 12684861595) (lf 12684861595)) (node (lf 58829979639883) (lf 14967046248) (lf 58829979639883) (lf 58829979639883)) (lf 16577650871) (lf 864786790262095907)) (node (node (lf 1384489) (lf 9298086860234290741312) (lf 1384489) (lf 1384489)) (node (lf 46734814781461) (lf 7453331363877431509012) (lf 46734814781461) (lf 46734814781461)) (lf 1958079) (lf 1116971880478343184))) (node (node (node (lf 13624369291) (lf 1135007169977434136) (lf 13624369291) (lf 13624369291)) (node (lf 9076653868811560468630) (lf 860288695038050342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 134154915053616) (lf 1990891) (lf 1990891)) (lf 3506497)) (node (node (lf 14228299922) (lf 7896134290838605381660) (lf 14228299922) (lf 14228299922)) (node (lf 1564855) (lf 122610043519032) (lf 1564855) (lf 1564855)) (node (lf 7718199347) (lf 972891881875308612) (lf 7718199347) (lf 7718199347)) (lf 3416479)) (node (node (lf 1319063) (lf 7896161322331974303790) (lf 1319063) (lf 1319063)) (node (lf 14027366541) (lf 9002812825677532119052) (lf 14027366541) (lf 14027366541)) (lf 1153058410315284696) (lf 927848738104918074)) (node (node (lf 15772115115) (lf 1080981572138221646) (lf 15772115115) (lf 15772115115)) (node (lf 16443416773) (lf 118757188763668) (lf 16443416773) (lf 16443416773)) (lf 3162371) (lf 9297942718657935556624))) (node (node (node (lf 1286285) (lf 954876376337989656) (lf 1286285) (lf 1286285)) (node (lf 8120639513) (lf 860288695306485802) (lf 8120639513) (lf 8120639513)) (node (lf 7047274567) (lf 118759202029618) (lf 7047274567) (lf 7047274567)) (lf 3440975)) (node (node (lf 10330428900450345598996) (lf 7822203205952626606120) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 565315) (lf 1004411581708681284) (lf 565315) (lf 565315)) (node (lf 8121131109) (lf 1098987168515063878) (lf 8121131109) (lf 8121131109)) (lf 1135014318145765392)) (node (node (lf 2214830097) (lf 1080969475899523126) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092016033906830) (lf 747678905225494548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2072701) (lf 963883583041880142)) (node (node (lf 1071961176664260750) (lf 1117012562409160794) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061472918) (lf 118758396723238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3457297) (lf 9298023783451228373008)))) (node (node (node (node (lf 1597587) (lf 927827290380009496) (lf 1597587) (lf 1597587)) (node (lf 1089973376620322962) (lf 118760074739724) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1794205) (lf 1098976173398310960) (lf 1794205) (lf 1794205)) (lf 3326247)) (node (node (lf 14026940559) (lf 1080956280014962716) (lf 14026940559) (lf 14026940559)) (node (lf 9224227824150620029082) (lf 122609103093808) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16846250187) (lf 972888582535069752) (lf 16846250187) (lf 16846250187)) (lf 3162467)) (node (node (lf 33537051025421) (lf 1080983768611373096) (lf 33537051025421) (lf 33537051025421)) (node (lf 1035945575865442498) (lf 122610043666506) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8121147479) (lf 878301993364799516)) (node (node (lf 56628003266567) (lf 9298023806540972556346) (lf 56628003266567) (lf 56628003266567)) (node (lf 120410953392339) (lf 6936804515414115024916) (lf 120410953392339) (lf 120410953392339)) (lf 2105591) (lf 138554572824700))) (node (node (node (lf 1179782) (lf 927837185984806936) (lf 1179782) (lf 1179782)) (node (lf 31339772796967) (lf 1004411578487455764) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585337444088922144) (lf 107759119401008) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3424567)) (node (node (lf 7748434236364146507923) (lf 9150404801462079504412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100906021021) (lf 1098976173398417458) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911055) (lf 882808888037507132) (lf 16040911055) (lf 16040911055)) (lf 3277173)) (node (node (lf 10537312397) (lf 1080966176827719726) (lf 10537312397) (lf 10537312397)) (node (lf 14698537163) (lf 134155385634932) (lf 14698537163) (lf 14698537163)) (lf 13872528070710259515496) (lf 131954482987054)) (node (node (lf 57728186064937) (lf 1080981571198697536) (lf 57728186064937) (lf 57728186064937)) (node (lf 119311307530437) (lf 9002857866071852417044) (lf 119311307530437) (lf 119311307530437)) (lf 8658067553) (lf 7084252365015470014480))) (node (node (node (lf 15944059559947) (lf 981886979388424216) (lf 15944059559947) (lf 15944059559947)) (node (lf 8120639543) (lf 1004410480183771174) (lf 8120639543) (lf 8120639543)) (node (lf 1876069) (lf 7231952437086679138354) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 3691192343) (lf 9298086840443081441308) (lf 3691192343) (lf 3691192343)) (node (lf 35737953509409) (lf 1098983324787834936) (lf 35737953509409) (lf 35737953509409)) (node (lf 16443662515) (lf 972892981386952772) (lf 16443662515) (lf 16443662515)) (lf 3383707)) (node (node (lf 1269911) (lf 9298113871936450363438) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 7674674273965792755724) (lf 1695823) (lf 1695823)) (lf 1153058410180837560) (lf 131954483085370)) (node (node (lf 1548459) (lf 1117024662808625230) (lf 1548459) (lf 1548459)) (node (lf 9002984002601856041108) (lf 846767993437683750) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227907) (lf 9150404794865009737744))) (node (node (node (lf 5301723143) (lf 1135020364117164056) (lf 5301723143) (lf 5301723143)) (node (lf 106115288719529) (lf 1004410480452206634) (lf 106115288719529) (lf 106115288719529)) (node (lf 16040911015) (lf 7305757431078695960632) (lf 16040911015) (lf 16040911015)) (lf 3162451)) (node (node (lf 1269787) (lf 7822239234749645635624) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 107764958167108) (lf 1614019) (lf 1614019)) (node (lf 139104933028083) (lf 118761215328336) (lf 139104933028083) (lf 139104933028083)) (lf 107214597963800)) (node (node (lf 4362346521) (lf 1080977172481032246) (lf 4362346521) (lf 4362346521)) (node (lf 53331750412305) (lf 9002758786880050085908) (lf 53331750412305) (lf 53331750412305)) (lf 14020102025499227619388) (lf 1135020368882270286)) (node (node (lf 35737416622097) (lf 1135043461646352504) (lf 35737416622097) (lf 35737416622097)) (node (lf 136354006221012) (lf 118758664699946) (lf 136354006221012) (lf 136354006221012)) (lf 3408153) (lf 9298086833846011674640)))) (node (node (node (node (lf 4630683653) (lf 131951864545304) (lf 4630683653) (lf 4630683653)) (node (lf 4094058517) (lf 122604942622732) (lf 4094058517) (lf 4094058517)) (node (lf 2072733) (lf 936849882931986480) (lf 2072733) (lf 2072733)) (lf 3326251)) (node (node (lf 3422724115) (lf 7822203199355556839452) (lf 3422724115) (lf 3422724115)) (node (lf 4362575931) (lf 134155384815664) (lf 4362575931) (lf 4362575931)) (node (lf 200118431989860) (lf 9002947957855609290808) (lf 200118431989860) (lf 200118431989860)) (lf 3178857)) (node (node (lf 85835946946058649289785356) (lf 1117024660258488360) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8486466157489704943750) (lf 1004418179583852624) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712130803) (lf 963877533110681628)) (node (node (lf 88859811120682653817520134) (lf 1116994970223116346) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605092909203) (lf 7674674278363839266836) (lf 133605092909203) (lf 133605092909203)) (lf 2056439) (lf 819734300642705424))) (node (node (node (lf 1138699) (lf 1116988373152940056) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855638) (lf 122605479460884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106994141370981130044981282) (lf 118760543928368) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391803)) (node (node (lf 46731190542357) (lf 9150422815860589019164) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091037) (lf 1004406083345154104) (lf 16980091037) (lf 16980091037)) (node (lf 140753663541456) (lf 891816087292264508) (lf 140753663541456) (lf 140753663541456)) (lf 3424633)) (node (node (lf 270363) (lf 864786792409727022) (lf 270363) (lf 270363)) (node (lf 15772246155) (lf 134155384815720) (lf 15772246155) (lf 15772246155)) (lf 13872528070710125199416) (lf 878307492667850806)) (node (node (lf 1515689) (lf 131954281021504) (lf 1515689) (lf 1515689)) (node (lf 14295916693) (lf 882786897804951572) (lf 14295916693) (lf 14295916693)) (lf 8657838145) (lf 9150287701274697891856))) (node (node (node (lf 1206980094371930122) (lf 1135009369000722456) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 31339772715033) (lf 122610043371558) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852630117) (lf 9002839868166017318962) (lf 7852630117) (lf 7852630117)) (lf 3342661)) (node (node (lf 12282159251) (lf 9150566931048665137180) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268019740704) (lf 1004411581171810364) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846315699) (lf 1098986069003403332) (lf 16846315699) (lf 16846315699)) (lf 3539327)) (node (node (lf 1237135) (lf 1116988373153349678) (lf 1237135) (lf 1237135)) (node (lf 100949364644900102929432590) (lf 9002857861673805905932) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8255332443) (lf 954870336271843392)) (node (node (lf 12617859212) (lf 981901273442500692) (lf 12617859212) (lf 12617859212)) (node (lf 12618104422856248573974) (lf 9002812839971183280166) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3326211) (lf 1080966174814453776))) (node (node (node (lf 11745239183) (lf 1117009263874179096) (lf 11745239183) (lf 11745239183)) (node (lf 105565532897448) (lf 122610043404330) (lf 105565532897448) (lf 105565532897448)) (node (lf 1108016365720617126) (lf 846777892263657528) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359067)) (node (node (lf 6107389979) (lf 837761896110571560) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 1098986074036666436) (lf 1613893) (lf 1613893)) (node (lf 139104933028053) (lf 1098997070428012626) (lf 139104933028053) (lf 139104933028053)) (lf 107215269134360)) (node (node (lf 6510092321) (lf 963870382258569270) (lf 6510092321) (lf 6510092321)) (node (lf 132505178595473) (lf 801722100888240148) (lf 132505178595473) (lf 132505178595473)) (lf 16980598973) (lf 131955624009812)) (node (node (lf 1369121227842846736) (lf 860278797688422412) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 50033349713947) (lf 972878685990748202) (lf 50033349713947) (lf 50033349713947)) (lf 3375389) (lf 9298122862643030704144))))))
set_option maxRecDepth 524288 in
private def p20610 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x176e34385da8bd31a1c2f446718d6219c2332c6b10cc9119636084648c5f1b04317467b8d8219ea331c6c10cc51abe36786cc8d031b3c340463f8d9e18fa316c6cf0c59184636b86108bbf1b5c2ef467f8dae19fa33cc6d70cf119ae36b866a8c7b1b5c31e46338dae18ca34ec6af0d6d179e35d85e68c4b1b24312443f8d8e10fa2e7c6c70b9d19de36386768b271b7c2c9469b8db2164a34cc6dd0b251a5e36d85928c231b542c944658d3a119221fc697087d183e34d843e8c1b1a6421f414b8c1e052a304c61102951806306814a8bbf18240a5400b8bbe002a2edc5db0015175e2eb800a8ba7174c00545cf8b9e002a21cc173084a10e434586cf0c0203ec09186cd0aba15dc34486d70c7a088c145c2c505150a36162828c8803109c20043df88520f7a1afc42b06bd0cd61798334872b0bd41ca4da7884a10da219c425086510d62128434979b05fc5e64295859a0a526c1c2cd1b05011624880449ac306146b04d5589c23552697c2ef1a5d351e1628d4683db0b440f6436f88620dba1a0c2fb06810da6218836886cf10c41b3436d88620db2124c2cf04910936167824c849f0b3c127429b859a0a6a1d4c2fd07510e8e17e83a2863b0be418e43f1885e0fc21f7c42f07dd0fb621783ec848f0b3c123424b859e092a18dc2f906350c5e17c831686330be418c43a785fa0e9a1f4c42f07d10fae21783ea85cb0b2c17242e785960b9a171c2cb05c51036216840c863f0be418f43a185fa0e826d2c46903210af60c182bc9a5b10bc69645d1859e17426d1c0ef1b431a342fcc6c10bf1367e05580d09b3b07ac043807f0069182e305814a8c6f1b0431b4d9b896213026ccc1050279365e0d4844103211ae632e86b8863f00c423e831e99af021c0418018979b10942df8436977b2f341d883ad17792f365e683b319ad0e9617e83a49b2b03ec0914d938b7626f46c8c1730d2a048c303c6530c0d158607f8561070a100214ac567052910ee212843a9b1f12b425584549b1b1a3435fc6c10d7d26f62128173086d26de4d889b7070a26f21d2c4e10749019e081806702792cae2e18584948f291c59583af1601312e61d8b91075e312a1d2c0b50749362e17d849908a90a5e16682969b131234020843f03861a6c30fc6470c3d11ee23d8d849b0f003c01a43f7885e0fda6c2c02903590e86216842f074111ee23d84770b61360e2b382969b0312340c586a89a8b170c6a24d7f85fa0e926bec24d01c600ea14cc2cd053135ee1668567053135e62da84eb0aed35de0c08069013907c616881f09aeb0b2c0c182e29ae707b46b8c4b9096a11526b7c18b008207126b6c59f0b2a15526b5c01d1ad101160c58045038935a623083028c33118424682ef0316010400e81c50c320c0a32ec6870cb9359e23581909acb11a428345f38cbe191c2f94d63818e048a6b0c07f01390af615e8d5f8b8a0ba26aec5b905b5356e0c282e88d43117c3504d5985f210c4217831e9aaf01140e14d55816a0ea211fc2c7047d082e00c8d110416092a310c6d70c41354e3458d518d9e18026a7c49309790bae16585c904f20baa6a6c2cb05d5100e07e840285bf10940bf82df0872352e32786918d261a422b1c5c90ac613dc6a4c2bb0b090b7e0bf82de9a8f158407f828a9a8b12ac2d84d4389c202d410946a9887e1aa42514ca1809a113422481d502120062099c1331949155e2b385b08aa7155c2cb8552893b19e436b85f482671274235813297ff10fc354c6a70d8e1a5a333c08d006d1766245849e893b199c2348ca9088e00642358c89194e115c6508b5903ba076463d8bff0ae6123424e86a90bb219641778d2f174608840548c589943007465086590bb21aa421e849f0ae6123463d81d717fd32861778d2f06062e8c1d680ab19413506246849e9a7f0c8c6444d3d8c261a9a69bc6591a671aec354466780563244191846b1911186669b8618826704cc64445d18a5e039c1254133826634f464b4133994a34cc09986550ba2199c1778441007e0054006832319220c6c1ab83330916329a699c01d16b234cc69d4133826611a4654413385de115c18183ab1a5e0eb45d18ca11a7e00542228013074e043c1d28441001a2b34567831b07ce02140b4813301a134f669e8d3f99220c8c6524d3d88820054006831b06c234ee64d8d39864e329269bc6c70ca934d600680369a670034698c099006d34be231801f07660c0a696c52f01ce0fb2695c173029610dc30486d70d1134a633386c70bc5349e06c851701e614f4692c5fb0d261b0a691c3cd01a534861bd84a5895e1312250c151029e07c42d3824c887b129421e84a0898f029406544c38986166426346178916128a053c455097a134c2d840a5814e02940b441ef85a207ba1b5c43106d517862f086168cd319a430c4d1f8d8e199a330c5d10cc1347636386189a370014001848d03851a862b984a28bab17543504d198cce19a636386a68c2b1b2430a41eb85a207aa2eec5dd0cd1345e30a86c90c35184e3638612860b0bdc1824d158d1e17be35885ee9a27038407280189a23038c06f801885d30b2c17442dd85860b72287c0330031142628784450a1121364268d1104de095c4224d11909a25c412a886a909b09a412982671099343e05484d7042534363b3873703ee1baa685c26704d21c32684c17f05b5) (ReplayFast.packedGroup 6 0x121a702c0d91cb2349669280ee94cf113c2834a65801e033a530c04100b9295616682d114a7126402881d4949f123421f4a4b80560c72524c2cd059e02d42708216944b34cc25149ff88d60c121eac3810139071616682cf1cee0f540c781c513fe007400d8a55144a06fc7178a4f149608747028a66838b0f5400182cd059e07640ee8a651492294c2468e7f144a38bc5258287038a34745308a5b8d4e3a0a1eac3d5144a39dc52d81bf149d3a0e22c849e94b70b34167821b0452296a73fc2cd059e08ac10f8a5b94ce292c233c4d704210f561ea8a67059e0b347178a4b1cee06fc10e8a4e87ab0b341688a5b07aa034c08a8e7f149207644ff8061007e010c2334e7f822a35bc03789fe9adf010403043d594ca296c1d583d514aa118434986550cb234746998d6f03ba075c4ff8a490082123473f4a5b94ca296c2f18d1d1adf35bc4ff83d3026e034a6b7ca53059e0b347178a4b1ade29241e980d3083e11a416682d10a1a113c0ea8e818026033a6b7c287091a35ba52dc46903ae2924532848d0bd61ab424f84611c0a2952233ca5b093207521e4c46707920c1273fc2cd0596128c0308e7d8ade04541604e7b859e0b2c13f4e798b3a0b3c2d582cb04fe154273bc2cf059639d45258da514ce087413f8a4e9ceb0b3416782111ce711140c846d9859e0b446cb437f86fe1b62738c2a90d6139be162855d0c2139b6225831b073f0e7c1f844df8b8e130226dc4df09b538de13484eb193d386600c8cd71c3106960f781f10396069422a467d8b2e169c260463b8ab616dc0b98dd9055a18ea338c17d00e638dc21d458b80e619f433c86710d120d7c2c58e609c5716dc7154e6b82f20de46f84e6980f601f400c4e6781f615741454d7b856a35ea732c5bf1cc1398e15c82e89cc305f41bc843a9cbf06146aec27d1cbd15e66ae85789cbf17246a648d386e6234a72ec2630165396e07383f09cb3145c29c40b381ae3952057c0b3015e05a272bc00d007539562dd8dc782f2371a729c177055216e413382da9ca30b3408281689c9f041414c4e4d8fda0ddc4d64e4b901a0ddc4ed49d786e6275a724c9f110120ddc4eb4e478976022c1b646b98d7213d2712c0dd1c490b760bf82dc9c8b0de41b987f49c8704146c14e4189ae142a6e1c0dd0a3a052c31c823e8c0705f46e18094811f03ec162816f0c06047c0478db59b6a1802713c4bb1c4d38fe09180eb828603aa71ec0bd02da048a71dc5fb0c7138e630181289c3b38740914e3786ba38d6338868e9c6708146a34e3182f238aa2c9c0dd0b2538be054820e9c5b039c1f74e2b9b4e18ee6ae85768b2710a4162851d040a08fc31d85929c5301cc038894c9c4f022c0f84e258a3a08fa711c0371c43003c06546759b9619ba2fec5fd0ce9387e10584549c2b09dc6a685970b32385270ec6050c8517b62f680929c3718bc1194e19839207ba70bc2c50c7a177c14580d51c27080c12541ed834207b40f585a71c2537961af835d08de379419a4e15834207c4709c15f0499384623e8031063937561578dd49ad3022c6b44e0f80ba38362f5865e9c1702046bb4e09839e0a62703c6df003137be1b884c2937b05cc05f8def137938161ea83049c0705fc6d44e018152033a6ffc443089e142a103c1cd040d37f605f81208d031a043454dfb8c0a193a339c4af0ce537566ea81c705d205340a88dd09bf31a2421d4207840e00626fbc5cb1ab5040608081030a1d373e07d8dce9beb040408180189b9f0a946e74df381ae03ca6afc1851abd37c621d8def9b4203d26f6c5eb0d5937ae2e184c09bd3149c2d844db89b616c26f3c5cb05d137962ee860c9bc700740304de1805600da6efc4d10a1536de0e38db702b235ea6eecd430819376e2f7868f086937662db843a9baf172c6cd4dd5838e16542cc829902b236da6e9c5f90d1a10d26e8cdb70b420a626e7c55d05193736357864a8ccb19943474dcb8cf60f7a6e4c17d1b8f10ec6e2cda101e517b62fc85ec9b87345421d4dc185b635f40794dbf9a2209326dec07906bd15b62b6840c9b770e042614db980ca00626dbc1c703dd180e3018db58bf203ba305cd510c151b4e1a083548c0f181c3694db380fe35da6d8c029035536be06c80f29b5b01b404e4dab80fe07ba16ec5bf05b936a62df82dd1b13352c21d4d7d8bf6193a6b9c309065535a625d81ee9abb1abc3454d578cba183230fc61f0c1d35161e380d29a57177c3444d098306353236fc025004e05a236ec5db0c191b6e0a586988db312bc1b646d7801a00d236ac55b08051b3e2db8da68d9b0eb45c246458c8a1a52364c0b509c20852363c18b1b11082e167820a8d83109469546bb859e35f235bc2d11ae510de5de8cdc85bf16ec21b42c385860b7a2b0c4270ac115962b28d448d630b0c6ae469385de35a2343c4911aad19ce2e584c48807109c20144a182a612820e2c18b0389070e0c581c2833f06240cf419b8312066a0cec18903390cce1798332847b0b1c11e4289858a0a220f4c2c903d1194e1618d0885b70b0c16d430385de0c0a1c9c2f507250c46178831087230bd41c8435d88560d72304c6530c11194632986508c8b194c322463b8ca618ea2fec6530bf9052e349814a8c0b1a4c30246478d2619ca2f8c6930be117ee34985fa8017191c00546298c8e18a22f5c6470bd5)) (q (ReplayFast.packedGroup 6 0x26dc16a81bf1591117e2d6859b0982016c22c84bf07461a1428d8b1308be0bd42658571069a2bc41d683030efa195432c843f1a66123421e8a790ae6075c5704571952e01540b3842f02aa10b4588809d012215c228dc05b08b20e8c25189ff0916010c17984e50b5a166c260805b08b210bc28d8af307fe132c24f86a71a3e10fc19a877d070a1e12251c48b008610b432f86590bd6128a342c4bf078e1a142458b168d0b12fc1e883ab00b611641d1868516262bc417a8d371ad51a1625f83c707a20eac7448af4894734cc03084a30be704542b784208ae31fe440083850ff9046609c842d07a604621d1c3bf0745146e2cd842f0b52146c1fa854e8a370c0c1d583f715ea2cdc7438b24897f12fc28d8a350646016a28dc34d00b60c9451c438f8b9e0e3c21f446388c612fe1ed8a3688c70c8c51a445f885e10c4238846f14ba0c7c581430f871a0c3c2e7442386ee01cc30143ff885e10c4238846f14ae0c7c57743dd885e10c452f831f16110e56217843114d20c7c5874391885e0fe207fc48b1d050326054821480b717cc22f805a80ef06fc0c840759ade3834349405b80b62be459786b907862cba02dcb3f00b60eac1ee405b967e118c02d801d003e287451f8b2f072a2c9c265807715a201d40ee853116762ba40ec8573150613d42468a250d6901de597859b085e16a41288e9e80eb007450e859b02aa06fc0ee82e90509016e59f846300ee0c0c32d869d0722032426586850142277c27a8229017a08ac02d85711675016e574856f00ee0c0c32a86770726036432f85eb05de27e4211842d08620ffc21080ff13de04ec58d8a1d1642010c4e5877900b60cbc03a85cf087e05d4300830f0a36372a1ffcae90bd60bbc20d89ef16363ab403b80d908622c84021872111a2173c18784bf161503fe1ff80ff16360d6c1a58a831676186450e4b2182f237146d34ab39b1a14f24f7c35b06962a0c6b78a1c8d0b1a144efc531085e3a8a342ca3f167e032426584630606196c34e84f5167615cc57481391a8a2cba1c8c39101930324593439587760e8a064cb3f01920ed459740c9885e10b417e8d5515660e8c0644391967e118c181865b0d3a195433b84cb07220e540508a3f13de1a1427a853113bd27be2cd85a904a215444efcb2f110b0f1c1fb4685947e2cfc03b859b0b5210b434289df078e13ac2a789ee8d0b03640bc85b70d07368c6d344bf885e10c418f831914c600840c4800a880700ac6ac43dd87660eb425f8a3e87b710bc2188e9086b710b4218835980a212641a041198b061082062c4d7042901de44280770ade2cbc2f983ab078e0f0c1da83c5018a28fc57c8b27167e02842658d2f0caa19dc1ca855b0452088c56883591636100c1a586830d0a19fc59d8a1d0c6e19443448571023238947388da71092219c13c8ea486b32cbc2f980c5076a2c9c1e28b3f09960f1c51f80a107560f0c57c8d2f0caa19dc1ca80fd00ee156c68f801f05de22144fc842f084610c47558b2106a2287459d8119008615c4199835916160c7c5318319031200842e7435987ba0f6c1ad83590db53aae59785f3078601dc06282ad15d20dc47558ead83ba2872755c32d00aa0d5235cc42f07e912fe1d18b268193088c51f40c587560f1c1e183b5078a28fc57c8b27167e007c69780a1019101de2d6859b08623aac51f80c500ee107c35c8371097e21f474e80c7102d3a761b9888a8d7303147558a3f16762c841a28351069a2c6c50e8af90036118474e83030cb234cc30b4077818a3aac51f888100ee3a74590834d15f10316062845f878a2cba03bc5ad0b360dc425f889280eb01d403b85ce818b1064447841b104605cc216888907563aac51f8b3b110a166c2d48b3f08be3ab4298854f07860ed457c8b27018a1a4c1c586b89d5b223c44288950a2e16ec6d3868d04521afc29e4eab9d560f1c5974eab910a10b41d18b271d5622241c288809d57107c0694ea9885e10b474a4ea7885e10b421883170632112400683409d4b223c275888c9d470fe45974ea19a9a213274fc55107f117ce21783f5165d03262f980c89d3b0ecc1d78b3f07422c9a2f3c5e70bad3a6e0a0843a939f0dcc4e74885885e16b42cd84c111093a66014803a899310bc21684c90996285405583a8874710bc21683a29d2f02a406543a189aa0e821d1c0ab07453a5617e8d549d2710bc218832314223a4601583189d13122c2308e889d1f36346d34e8d8b8e15522abc5c30aad3a2e34d8e758c7e0a2a72dc04300b92ffe1fd852307e90cce021848b06652d0612081ac95d7159c2c245d38c2a174a56bc52f1cb528c616682cb027228c2522c1e31535290636285389463160c1604a29891a128a362c6510d8928865ff849e93f738bc7428e7513f6291451081dd15d608940df8ad693f738bc514822913f607741138a3094530b34167820f0422113c168801303aa29047428e2f038a16942d7859d168227ec51381dd0b0a28c451484c10ae6078c4b24b419cea3a2c0ee8b409d1706fc5044b41845606fc55e4a419d0a2d047178a411d1608a45694e8b837e39d2744c3031a6f34dc24f4e87875a0c0a742c2cd059e119a717c2cd059e38ba73fc1e303f92a4e1d783028c3f0c8c54941c59cfe0712248c4d51afd0116248861f008939fe0dd86d8819b04e40664e778baa) (q (ReplayFast.packedGroup 6 0x49c09f812881e303d40a080f0963f031c6c94b1b82de27bc58bc68d0d1617e46a88e3e962327bc6a98128961b13ac05e8bb6961716dc21c40878636021c0f54b09881a1082583c3fb07f20ed41f84b058212143a581c5bd15d12be657c826f04ae1e7a57cc7d704aa1eba57ac26f123d2bbe577826f04ae212a577c98b04aa2242574c1771b812b8601383f095a326ac1b989be959321a4521888a958f13c40618bd28a3713ac28d4ab389d616d40ba85fb8a721b0c2fd80f295570a3c10a4a9982f210d434685f901de02f447480b311692a5e05987d4952717e431b86bf1525164e2ae8592952725f407782230a712a3e2da84eb0a712a0e101822e94ff05dc1b98a3e94f700a4013824e94f3191c3614a739a2e0672332c6650875298e0bb8a3e94bf340c5e7822318dd29766d1843a94a30c241ef4a4f8286047a526c17f147d290e5e68d4b0ca528fe2df8d890ca528e60c28d4c8a7b05b471c4063956610ea02fc5190a79000e031800300bd28de6c6843a946b0a5c056850e944b01fc0f54a21944209a41338890944327141378868943f0c9c63c4a1d938e13ac4e24a1989d609a46404a15830204f2509c02b06350d8e1b187849423111422082411682003c10b404585e601120d2cd71034910a62148dc2941b05e46f8420b88a6082a502c01f1525162e1ba858a8ce30ddc3384a038b6e38c2500c1751be51b661bc8dc888730a8c21c447b8db211ea35ac0b10d69155e166855693fb0074181461788c2185a16fc42505bd1df6071877c873f149c1cf49f9854a399a4f7c1731bb1278e1778d6a8d0f062c34346538b7e194a002c0b900090dfe040837e835b06b45314159829a056404e49df808212340e149dd867602141b449cb8a5e38b24dbc1831cc525f628c823e910b10ec71a835e900300bc18c47fd801e0384736478d8f1a1ff41ba89d08ffb1e3440147f389260d023c6c37906e61fca3c4c41b082e0e9a3c2c47506351e0601681688efb069c126477986ea26a203ec18100fa05a2390c1bf00791c163828323064233e2382cced064e339a35cc47103391ad60ae815b0d67136c10a46a98e0a115234ec17102f605dc3cd4685840a08c2340c2bb1abd196e2598454858716fc16145d7830a36b22b0c18305cd152e2b08681086913260b98122824b05cc09244bf8b763962236c4d70a0d0e562b881ac8723396433c86bc835b06b41c88a5f07861ae452f43918646295a1c2c1bf00750c7e0e38d7a837b152c1c841ad87b629640d68441037606420d6c40314b206b418f81bd070a03442b88229072906b62018a590052058c2d48203097e092c0dd81ac863f10bc218831e87bb11bc23883dd08da12fe2178431062e2964231c1bf1d3106f61ed8a59037a00a45a0431f95560c7c52643dd87ba166c21785a91d3e10bc1e283f4870b10bc2188ac7063e294208cc1bd1b09034625f8005800a04dc069800506a20f4402d80d107b62c141938aee81a30f1c1e8805b06462bd2002c00500b627f42eb80d100b60464508846f143e11641c283a38272034a1c2ca1f1446118c26483a3142a0bd42d1859b085e10b42c28d8114060d6c509848b0d521e343c483850f01034627a80d08233034450f805b0232288c27ac1bf1b490466218842f063e28042eb84590746285417a84c90cb60464359846309ea14c44428a1888c710b42b78573084204e4506411988e2062422c868481a3016c0b1859b0b52282c231824d140204642a88a230a66175c0684685887e117c2458a0306b6284a068c11914460e8c50a865b12fa08dc50380a901a204e41138a0c8cb70eb44ff8a0e823304646878a0d0432281a2ebc3d11d26283a231ca0b00b616b42cd85a9140a06dc26081bb1b4a15445118533123d117e0c58459149d0ffe14381e3126d0fde07783a19afa0b6a187c9c712ca07dc4054005800a016c187834708c50e2e1de83a0861f016c187800509460e8c1fb838b08be2c921c5c35b09960e2c22f8b3687ef0e8c22c835b07ee29dc1ff8af30316123417a8a2087ef0d6c32d8a7f0bae0f1c29883f68cb70bbc1d1845906b6062c246845f164a0e2c59b83ad1ad619541ee843e871701541c545d788b2015453f83c70bae0e2c54245d7874629ec177842d075a35ac32d869d09ea15bc2b98421027229ca1eec47108de0f7228dc4f113c50e2e08c81de861f016c0028a431d4e2c34191851a800f197c2f58a60800b12fc187805b0b5a166c260801d0746146c0028af307b60d345838325163d00162518459003a001c0018005085e2bc41ff848b093e1a9c68f843f066a132c1c5838716020f4c4ee451b95fa128e1e889fe861f12fc1878b3308bf0f1c35c438d86063834030430f897e016c2d6859b0982117c18783ab07a20f4c58e8e8916010c3e1d1851b061e122c22c84311532127c35585e91cb602340488383163d0c3e245804308b2166c2178155085a0c3c54f811905d22a3c4db849f0d5617a41538060861f122c02182f308b210bc216849f09461a9c3558d331a3e17a419983351cb601840488115084215bc34283030efa27741c5838d061e1aa42eb846d07fe00846ac834d16091a1622c842f070a0e241c387850bae1aa4010846d08e211bc6ac839514b215c60dd8da48a370e8c2cd842f02aa10b45898a97163a04646d282e915c2) (ReplayFast.packedGroup 6 0x26ae5648a21030216bc2d685a7146a3a7c7638ea7097a06fc793810102d2025c6b58e371aca371c50e89bf13560dcc64f4dc79e36371a71bc5a10b320afc2c2841d0a15371e6b28e371b8e261475f89f29b8f0dcc6e34e3792ee3afc4ec4dc79c6e39744c64d6b93e227144eb8d6b131528d60368a210b4203540ab815f1d720dc47858e550f1e26fc6e3829d053e077c51a899c9e1727c459f89c49bf707340294b05821a2c1251ac1cd14692b267948a211bf62b2478d8f0b137e3aec4644f0b9e36290c79149818b4216642d389810b0937ee2d38f291bf628842d08599053a16144c08869054e207a4c0cf1b130226fc78888c91b4e02f4590868c93033c6c7858f2309ca2f3434685f90d7e03c407984bf1b1a035406b83bd078a3c9c1f689809bf728847898dfb1e3e3c844454f1f9bf62c0c06a80d71e3e3c9e0df8f268a6f3c544368f0d09d614dc2c78e2a9e5327c444888e9144227142df83a09e4f06ec1264dc786e2371c4458a4d10d1371e78d85af0b5a0dc404d816901aa371c58189be8ccb19941954f258b7a0b6a791c3a111c53c0e1288f029e43207c6aacd5511253c7e4b7898d116a35544c24f139dde3c4a78ec08106d13bc677889930542232278dc5bb0b7a26fa78cc39b07d93c5e1378eaa9e2b05fc0b9817910293c4e4e382ad1191125624a81d49e2326fc0bc88689e1f11d418b44bd888212f2640c21f18bd31566408b9704463152786c815055a21b2785c17102ee207a784c5bd07413c1e2d0859909f6161271cc5a707e238e417e865a9e0b0fe42d38d13160d082e3be820a9e0721347808e1f8efa387a29fce630a7d3c06685876904de1bfa77fc29f054e0aa44604efd8b4e0fc471c82fd1b1d3bee05e8e1c9dcb3b944354ef990ce05b44634e3f9c7e0a0277bc89b1b7a230a77ac3f90b4e3ba671c818f1b1d37ee77489be82530a9c69b8dfb02513bce0ef829703a912f622184bc94330aa450c411f82e20a9c69b8dfb023d3bc6153829f11793a9e2268ea68a3b26e44d6851d12e1229e15382a9114d3bbe15382a911d53bb614d82c09d37145c74d4eeb89ae359274dc30906be19bc335867b0d123a6c528402d805a0c6a774c9c71d562322773c3730eb93b964368eab10293b8e46a88ed116e239406b837319993b864618373118d3b7e05e8ac69dbb02fc76dc5b7162d3b6638a8d8e9d73053c75c4ed796822272358c2730d611a1634285f49dab02f40b685b509d63b02762c30707e12b1e2ad80fd1d8925e656389789da718ac1174e0d89d616ec70646c181fa1b022fdc0d70a3205e427585fa82431a2c0a18d51024122be05e80c3115d3b4615e86f09c7338e41f840e589aa13ec1fd80e49d9f16842cc85849527035c28c8a929d9b05e42db8e348d0716dc3414e3586e60c2421d8e351b793b2e03c83730a3934de0b882a705b51c163828d369d9305f41bb843a965f09a4597468581fa177a11ec0d70d0a081411e862a9d8f112c22784bc9c7f06e412746b1817e05dc15586b10c9a193c2fc86051c7d3b1609186078c0e35e2761c78507e13b0606b85191a493afe28c8a4081c7092c12480e303553af62db8ebb817a2c5a75cc15f013938e671c83ee948309cc72984eb14813ade2dd8eae9d6b0a840474eb387320fb2758c14d05d13abe05e8e6a9d5b034c1fd8ba29d5716d40b98e869d4f114425e4ea386362b5a6b1c0fb0542358a341c17901861a0a6d0cda11b4d3a7e0c0808100d60df404e4e93817a081471dc0ef1c7625f2743c2ad1d0d2c5e0b68b171b4d3a1e2758e0d9c1a369a70ec9f9054a03ec70e4e6d8f0a2b5a563c3fb158d196e25b865a9bf305d46ac458b81b201cc184858b06be0f7c33585891bf10fde0bb83f689e3030c2788d2498df094c6374e6787e6399a1fbc0bd054e0fda733c39901cb0fb41f480e50635398e17e82f907d1385617e84e108a9128613b8e150342128271cc39907f514fe68983ee8a7714fc2c4853a9c63160c2844e2d89d616ec716491389e213ac4894e2d88663836346868b0d7e1abc29c858f1af1339667a8ccf0646339245cc8ed016622e26f8c40d02ae0fc26ecc96112ce02cc4984dcb82f2035c6d1451d81ba14726e4c5770c0e048a531c27314c519d6196840c8aeb13ac2ba451d8612147433a4dc58552290a6e1c0d71999337e06c8ccd8b6e371a647cc9d191e0c8c64243b7876e0fc2382c70519be0c9466645e78bce0182692cd250a7137062ae8e168f3f094413b85390a321e7a588c0bd162136b62dd843a847b18cc11e4289960e272a11ec63d047a078c1444da39b4610d26c9c5bb13793646073824e81db02f415689ef0d1a1a2c2fc8d5101da050c2644b11855a2c422bcc5bb09d627bc15685789b1b02f406188d89b0b02f45064d819b2210ea2bac5750b1e14e26bec02b06d135ee2cc85a704fa154233ac67506bd35ae06b8b3e9abf080c6c14d5981b233e424ec49d01e535561558a429a6f1c1466a4d1781ae371a67cc0d919f1345606b897c99f30c24673c51707bd31be1538a4c96830dcc5264b3f8b7e371a1d0c177017a0a9c1d080f0967702c40b44b378b7e2ba2599c3fb072e0fe2597c2a714852c9e0888109074d17ee2dd85fa964b039c1264b218bf203c2555cd1d13bd0e8e1e383a2827f05f421d8d150125049e0588aaa81eb)))) (q (q (ReplayFast.packedGroup 6 0x7dc4518f2d0b7a09bc6c280911b4505264d587bd13563cac3f58b2f1e5905164d584a704660a7427282af057608f4278814510960b1c28c8257103e216c44982050aba16d40a44145828a22d44c6898504c709bc75e4145894e0b1c13185190a7a23ac45e85b5040a157468a86350c6e18fc34b8145051514f6131853d134a17ec4ce453d817a035c131820501f63ad468a85911cea18d2278c891131605d447489a3143a27da11ec23d0f5905264fc86410c7e18dc34d814912f908f63ea84f115f21ef43e687df047a202a278c8910fae1efc3f08dc110191396119829d13563cac7918a4f0a7a13c415a817501ae098c27288c9017a03bc2fa86331a2a08144c944f193563c8c7958a4f04660a7427884e5138d14f64d58f23149e3cac119829d0a7a0ad44f680d704c613943db8e930fb514f65278f3b101614641318a411daa1eda278c5b50a32098c5208ed51191139606b8263160508ce2cc823304a20b9442642338bda13c44d5879f1e5a222c471895d130a0b24038851901ae02f42cc82e9029a05d451a853d01de35242fb85f909ca18b469282330b1a045c300479f8bda13c44d5879f06f23c8c0be8ecc8f3f16643cf8981837e0b923cfc5ed09e226ac52785fb130225922f6c4f113561664795889113e20b9412885ed012227c44c580d7153113c64d5859915f23d1c2788f2d11161eec174816d029a3622278cf4713561e7c789859915f238dc174816b0b763c2c3ea84190a32035c27887f88f3f26ac57c8f471c6e2a5c3cd859905d205ac17289ab0f3d38de2dd8f231e2a293c549864d1e5136263e980d70f7602f479a80ef0bea18cc68a8203040a360c3ee4a4f949e1f526afcb11138639bc1518ed292b30a8415188cc8f6b0a9c14f87b490db21040fb886c82f707dc4b0817b12b11ba6374873503ee1d92588c5bd1c6d25b6039807112911b164b681f71255146e4af880487ef2c441fb4129817a04a20bdc4eb0b6a05ec1348e710d8a39621fbc06f07ee01544d5859913e2146c6c482bb05ca0ba41288277111605ac0a688030a7b238c4c280bd01ae14f4077858d0bea3ad4319899d1abe345229ec0d7017a3b0407785f50c663454110853c9b4709bc2de8da29cab3a6c4d849ed82ee05b43db451b87ee222c6c48e5507ee27c4137817511c627cc05e82ad1daa2b1c4c289ed04ee103c28d4965938e07dc4b24e9b83ee254a72ac9ab07ee200a6e0c16d143b02f450e4d8993560fdc7964a3f84de21b2453c26902fa07dc4538a3e927705f40fb8a3f1ce20a7c49d4a0d82fe10ea46cc17f1b1205fc46c43f796220fda46cca3f1ce20a7c3f143f78b320fdc46c8e9a937b09bc2dd8eba92c716ec2128dad141a395434480bd028e050c3da8dc10f8123664de837907ee26f4128827711b2258c2cc817d136e3b362dd843b0d1a1afc40f884b1d0e14644498ecd0a7123660be8599136e258c2dd8eb7116a146406b85fb09e223ac20c88d8937b0fdc4b189ab137a3c4c1fb89ab12c626f42cc89b70f3605cc128879f8b763a1c21d87b10d1a1afc3cf8ecd89ca35224dec27704a216644db85bb02f23b343de87d505763b3c05e84e51d810fde4b189ab1e460fdc03789bc93930a8c4c949bd84de05e42dd80551b4623244de89c887ef01bc4d58f2302f2258c2dd80551e6e0fda4dec9bd083226c26d1c1f71e62228a527cf3912dd0fde3f58f290f7a193c05e83f7054e181452749c98b76232474389c6927307dc526829f12711bb679f86ec92c7258c588889092c701bc5888f49139201542cc85ed04a23a6a2f6c5991b460aec172827702f20de44b185ed1315368e4fb88e90b6e3aba090c179086a04846d14f4993563cac588c3510985232e46581f711492726037817900aa26ac2cc87bf13923d1c7a482e50576130c406837116213d26257825104ee1f5c06b87bf017a05e47228da29e8f26ac40449c993563cac79b87ed095e0a9c53f87f492cf259c0fb89c89b8727246e189709d3707741724607903e216c44980fb0aba181c092451b81a6363428d8509175102d605a83a68fcf1fb43e387e50fd21f9c03c83730b763a6a79bcf370fda09bc3d14f3784ce09a43d74a0184de3cda2f6ca0100e217b2031c17d0b760de40314f4583ee257c72288a518de24ba7a1c2a9054e1f027a0c1f702f63c9440782ab10813cfe3b481f70e713cf637f81f70de93cee2de87ea9e7307dc4964f378b760de436c8147027d3cd640387ab0fa63b543dd4d498b4216646a4423d89d608f2799cc0b03c62fc2798c0bd07ee050c08f4f2d9e5a200a4e0c86703ee20ea4afc95f03ee2702797c86b03ee20fa796c9bf03ee2572795c809138a07dc4b14f298fd634dc3de4f2390d21eb40fb883c9e43103c1d483d69e3f3c7c0fb88a69e3f0a9c3dd4f1386f21eb2104c2810b4e125468882091c7d3c466a6814f04993c2e76688089dbf063c7204ecd8f7a202c76a87d49d7f09bc13389ad1382250c4dc8ecd13913a9e1e3813c9be316842d38df0943b081470e49839166262450e89829c6f16d44e14d3f992234fc65249ab9b7626aa6e3c2fb05ee0e041aa4d6b86462e62564c2511472213211ec0bd0aba08f24d5c599135606fc51c4a3591c627cc76a8984943b05b476f49ab959226ac4348a2111163a7c76384bd10ea38dc5a082a91125) (ReplayFast.packedGroup 6 0x92c1018e1c82d712bc4e9842b017a16842cc898701ae3ad44cf82af05d205340a782970406350c0b5862b045905ae25385a70c6619ac712835f1d8a279a09fc4af13ea239c4ea826f085604fc05e826f02ea16842cc898901ae3ad44d082af05d2053414b82031c7504fe4ea842b11ce166405e85a704ee1df41728d4d055e053c4d0824b1d6a1b2406c8e6d13d103ae02f80451356201440387bb0b6a09bc05e84eb02da38143fd8f3502da0ab405e859904ee0b942e882af0406387411e405f808a0514075816b00be04fc1bc85b70b3212bc117881709d63b240bd868b04a21abc172829d055e204c2ae857682f7166427580730b6e129c764868d0d121afc33584bf151e0d7c40d8519060e204413b8ad705ca05ec2e8422f8b6e16642d084a70b4e27bc34686890c5e19ac27582ad087218ec117807306ba0cb4755825104ae0b946a682af029a053c42b884304961b24206422f8b4216644298871055e0444172829704a22a0a09fc5b70b32051425789ab1c8a208421c885d055e260202fc16b0b32051425785a1094e169c4118895108221dc1bc85bb059201c4764867100be1a24196825104ae18f41728d4d027e213a02fc5bb0e1e1c442cc85a1094e169c76486710d120cb431e805f109e09dc1728d4d027f0a74157814d029e217c12582030d92351c206888880bf16ec76486890cd60d7c34686bf0ce2109428c805f0c2214e4237848f09ce13bc306830d027e016402b85db1bca036c360416b828a12bc4d5879b0f3a1ebc3d887a509d616ec03c83730b32168425389ef087218ec34487a10f5219ac157811106ba0b9414b832d04ee3772075c04501d605ac11983790b7605e42cc8145095e36b4346862f0d7e3c5c13785fb045e01cc27882770a6e0b92278c4a702f236b4344866b06be0c1c2dd868d0d7e09bc2758e59116213c429bc29d1c1913c62d085990b4e0ba40a6814f07e2350c14b88a905463832117c4eb1cb2166445688cf04ee17441728203053a08ba16dc0d51dd108ce0b585bb01d605e42cc8045028a12bc2d084a70b4e0de46d682330d12235c31e867104de0cb445c827705ca353414e82af029a053c460824b04061b246a3840d11c108ce0b585bb04de36120bdc2af0d9105ae07581790b3201140a284af1356168425385a702d616dc72280ed114a235421d867102f61a24196825104aa18f41728d4d116e0a74157814d029e22fc12582030d92351c20688de82f712bc07688d50b6e05e4253843b0d1219ac6de83070e4e12bc46a8179094e1b6471a8ee301aa17b446e40ed82f203b20b5c4af0b3226ac2d38e4b02d6094412a82e51a9a263c157814f0efa092c36484af13b605e4253878515ae162c4f5416b91da02f40bc811f9ba603c2075c045028a12bc4d580eb023e3c5c3dc83730b3209bc0bc85a701661ecc13b82e5053a0abc4b1411f895e1f3c3e087f7017a01e41b9859904de16ec0bc84a70b4e36b40598a5d0d121f6406a80d90cd609dc12587ff06be0b9418382af0d922b5a075c1790b3201144d585a70f7e203415680bd1db6094457c82e51a9a0abc0a78e13046501160a284af135605ac02289c113560514257816b008a05244af8b1101d61de44d58145095e05ac022895f1622052407584eb02ea09bc46380bd1c0a26d44d4893f0dd23b54362826f094e14f418380f10bfa36f2075c26f02ea25b40fb8f1f02f6394c45089490c9a193c35880bd0bf2191c4a88ac712b60e5c094809101d6047a094c4a706be0d74183832d1be101164d58145095e05ac0d784a71e2a04a42dd82db10da13c44308815106a1bf437d8f0d00e60ddc2758579087227bc442868d0d121a2c35f86210cd61abc1ae85770ab23b9412b8537091611bc22c860f008a17840f4858d8046067a278c26903ee3d0440788370c9e0ddc34889ee85b7129c4d58145095e05ac09485bb05b613c42c6871b1136230c03883771d9209bc27585fb0d1a1a2445586bf0cd639641af88c5060e14f22f6cef5139516360a284af135605ac094826f0b1916464268f01095e129c29e8ebe8b1b26ac0a284af02d604a478a82db09e216ec743453d9396039c77a44f18b7628fc75788cc85b70de445341299e2a3cbc46589670252393407641298b6e0ab405e82670252024458d416b9e6e05ac3f488050f56201c3dd869d1e863c9427580bd1c3619320b5cf371e2a05ac3d1879b0f5e1ec42df8e8682d705ac3db87ef1d561fb20b5cf430b7e0b6c327869102d637bc531416b8f7e203472289ee8293270c0fb8960828b051420f89ab0b3205144db8f2302d605d47958f2d12ca28840a48e0d09cb0aa44e44149935616640a289b71e4605ac7968f2b12ca28842fd8a4f056605220b5c145083e26ac2cc8145136e3cdc7968599136e202c6e287ea829334342d08e4f039a169c6888f26828b26ac2cc85a7028a052413b82e51a9a0a7415782bb02d6053c125820309ca13c4448888b0b76181c048881f10b610e444944f18a7a23a447588bd09e2238a29ec53d017a26f44ce8e1d13e514f605e89a31c3a27da272c4e511221e843d8888b09e313ac2ae8e2a89cb1394119880b04c6200a272c7bf0f821eec1378e0c847b1f8c13187dc84671f8477d880c829305244d58f2304663cac46480bd04de3cb478d8e6a846726ac7918f2b0292)) (q (ReplayFast.packedGroup 6 0x12bc4d48df9136a26ac374853d028a12bc2cc8045136e26a4215814909d6129c3628519040a357a05dc08f028a166402289b700c2017c0a484eb04de26ac37484af095a168408282b31c9e073414b8129031e11b46548a131e090186047837900be03940478175028a166402289b7022a12bc0d784a71b5a1a3434485f90d7e1884335826f016603ac5478515027e01cc1af85bb0ce20bcc039826f140203c41868043018202ec03085e30c26173c0cf818b03d21cba09fc26f01e2030c20d89a681d705d46d686890cd616ec25784a70b4e26bc3b5807306be37e436c830705b626ea072c05f011e05d40a280450b3226dc257827303ee16f4075896d02921ccc4a48e7109d60aa41ba864d0c9e19243258b031482039435f85f10c7a1abc0a1858f0a26145449a853b012615d414684590d8d03ae047837900be023c072816a80bf023c0ba8145008a16644db84af1356129c376851b1c8a017c0758e290b6e10ec34486950cd619441af8e53060e250c2c88e350db226e46e180d50bd9023e0a280450b3226dc25789ab1e6e023c3d887a30f561e941548b40811f26ac2cc8045136e3cdc0a284af094e082404787ef0fd21f1c3f285b502f201e41b987e701661f4444280e7060e063c77e408f935605142578599008a26dc79b8209094e05dc2de808f100e1ba43e587f11ca601e4326864f14822a4c32385170fa61fec07384c306e20d7c18385ec811f05146f781771356166402289b71e6e16846d6813f14c61a3408282b3052e18dc1018d15011d082628d805f01d61fb41548a7e82d705d46d686950ca209cc49d413f8b7a2362072c26f008a0acc0c781050b420a5c2368599136e26ac0fb80e514320aa40948a630dd1039602282b30b3226dc6ec873b027d023e15486ef027e1f62022c599008a023c15d8980811f08b40228145095e023c797817b041203940b580fb054208c4134822e8463219c58f841910c508be0fb8b4110750396116808f1e7a01140a284af095a12ac2d085a7056a04a409f818f1656213422a80e509ae0fe462c8231043e31ea047c22f04de08cc0a2818f047a0a74117822d02ea12bc253808f072e3b8446388c31b5a16ec6fc86890db2231433580d5065a3bda1cbc1f71dae2282047c145045a08bc119818f047a0a7425784a7017a3c2475b899112da26a43bc842b1bf203c404789b50bea0354335835f065b0c1c77e423d87ee26ac0ef8d35092908ce1fb8045028a12b425585a7056a063c0ef81cd1e0608bc0a28045056a08b42578233047a07dc77088c70e3602cc09f88aa847b08cc022822d045e051415a818f095e228438a889d1db204fc11883771e0e39744574233845e051425780bd1e1208c43b28ee70b763612118c145008a0ad40c784ad095604a422a8f071d5908be1168145095e26ac2d3851b11963914714822f04620944426877d006d08c605e842502ea24e44ca8e6b0542023c07d80f10b0e035406b85f512e218f470b828b040638fa117c22d028a12bc71489ab0a3639143768045095a12ac2d084a70b4e0ad409f818f16563d14117851c845b26ac0a28f37095e08b43d5879b0f4a1e8c1538b40845b08cc4d581451e6e12bc11687bb0f6e1ee43da8a7e845b26ac0a284af008a3cdc11680bd04620a7478487e90b762c5a118c9ab028a3cdc25784ad095616840c78b2b1e1208c2119c9ab04661eac3cd87af165e1e8a119c145008a168415a8b2b031e26ac79b84af095a12ac11682310b7a0e843dd86e50f7204fc1b98e5d0f6508c625385a70fce1b9c117c0e508a908b628d87bf01d61fb41538a7e841320540fb880e82f720dc0fb886082d721440fb8832827f051425684ab07ee169c0ef8129031e073470f4129828a12b425583f703be063c0e6820908a903ae3fa894d03ee26b202fc967101901160a284af13561664022805f01d622343d5881d10e6223c752883b12da05bc21582c9027e0abc1728def04a204a209fc88f103a0ab425385a710b203ec2ae813f109209dc70b86cb1af104fe2ae85b50a32081434d863f13f104a6164842b055a16d42d08599094e0b941748277029a053c42485190252220c09f8d43052e216407d855d040a3a2a09fc4a70b4e0fc4183853914f236f2094c8490b42129c09482970b262162094c8490b42129c1018d431c4a10a431c80fd0c8e221c33a835c81d7017c0228145095e03ac4b6813f02d604a4137817b06ea23420bdc145025203ac022805f027e12bc4b6816b06ea05ea094c145008a017c07584af12da04fc0b585990b4e04a411688b304ee1df41728d4d055e053c12586c9045e3b0c46d422f84de145c06c8ab2845b09bc28c80d7156504a60a2804500be03ac257896d027e05ac1378145008a017c075813f095e25b40b585b502ea166425385a702f602f427582ad1c0a04a413b82e51a9a0abc0a7824b04061b2411886310c56191c31e835f13f20c1c56b899a82530514022805f01d604fc257896d02d616d40ba817b017a13ac70282ad1daa260c4bf822d02522c84337422d872e034c284897882f716d40ba8599017a13ac70289cd1daa25d413b82e50ba20abc1018e1d133105ae0ba84af11ca274c0bd837502d505ee05e85990b4e094412a82e51a9a05ec4c3416b8b320ab405e81750b4e05ac13b82e51a9a05ee157814f133e) (q (ReplayFast.packedGroup 6 0xa740518b35038a160c0668115077e06640cb8286877f0b441668a53162a010c00e82ef038a06242f34287859a0b3c16882cb124a24c4493855d125605fc71540cd859a0b2c16040ab814628c459a40a381460ecc51d83ad164602ac1d58a49155e088406640a388c20bbc16682d1014629f45298b150916076450b89e30caa0a1c51d822b03ae2b8a143c1c5031238bc55784cd087e11c459640a3877e0a1c0518b22877f28ec1118563155d0a1e1438591142d0a1e0558a49155e186414383bf019b0334571459188c207142c886a70d562a6c68e865d03c6346c18140a38ac62abc2668461038a028c304830313c6285c54d81e31a36347435385908c13123423082ef038a062432a86591a3a10fc6998591142e01044ef8197003a173a2c8c48d0d4207745714563891a118417781c5031238bc52489fb14762c8c00e804113c6028426586550b9e347421f819713bd0f562178de8824b01fc0c0806b07a903066e780fb0182190c1b88605013a015409244cf830618fa147c2ef140a133c6ab41a9851e085a0cac2c701ae18220a0c14110fe21f443d869d0f4e1724690886f06ee1afc3588279108e1b14414869710321c0c2b18d9b0982220441c81a9055a07d40ca45638b9216442b18b2b09fa19c2362c87b10fa050443f85c904fa0b946f786bf8d2e206415d82af11022c2c42a414182821a7401e46b18b960b920a0c6bf04ee211c0a0829d05760abc440806110a9050629886971032050442a86b1055a22042e2856705d205346c18edf0b091ac643e814110aa375429885cb07f630b402284c082831afc13b884704a21a743d3869710320a843588881040a21ec20a887906f2050471946bf8d6a22043588855055e0b942e5887c8d6b0aec31546b18d2e2064150887b09d6157432246af8bfa272a34ecdbb10f91a6e220844b0a191a5e0c182b91bce21f22b0c2a300c108f62e48560846708cc11e4685996e32cc1928cb081bf0b3c06f8b3b0a4a092a33acdf5027919c66c784c08ba7174c0ce466d8cea27ec5538a910ce219b416685af0b3a0b3c16884c1126e081449646758ce229d457d8a910cda277c68e86a7091a3a0c57b467183ae2b6c33a8671154d19d67428e2f15fe08ac519467183ae2b6c338822115fd19c66d281bf04322b02337c013019519b60e281e314e9192e05280ce85270a4c35a464984aa293a145c1890515042e08580b68c8f29cc0e1463d905602f444b406184ae08142ae84eb00c23b4a319c5cb09810186319863d00c119160b98e2a8c83053c6a640ef8d0a03ba31ac50109f21152087c10f0c6918fe15c8de68c77061417145778aee3734792456184f2158231cc4b706260db231bc3ab07f515b617d856c8c6b042c00c456d86721152088c1110ad918c6040836c898b170c262462f8056199a316c3c306090126291854e808f011c024836a8c571714172433589160cd2310c191088236c230fc4f709fa196a306c2cf0a4a16c22fec0310bf9181e29185508c032d8c5b2832316d117f623e831a89bb136c10844d989ba13642d844d189a613442d8423f88d214320a0c6430d22190431b8435086605042c4823e8bf72b3c56681688be3148428f84548bdb12c426f45e18a460fcc2a745db9cb634a419945bd81b2339a2c9c5c9147116462d085c50981162e29183ee8b0f099c1d0457991e21f0c0fb89068aeb39543fc4559862e3c3c29ec4790b6114e648985388a7706fc6b340298032335c01481f08a73244427989228a27144c5e44231846230d229bc44b00591476548861f1539146e15c8d5a8a2b01540ef4195832a2f5a1cac39500b5144e5dd8323178513c62db89c6851b0a3448c418b991e062c6458321192508be09b822e89df149c75944e78a4e1ff2264c52f16490e7e070839e856f0adc721438f85ea0e3a25fcb5b16aa0c8c5a944ad984a306c1918c1c892b00ac570448f803e3a2223bc02b004e11be1f883f8887306c40db8bee8853003c01d43f7805600ea1dbc40702250e5e015878486cb12144f0432d86420c9c65f422d88ea0d9450941ab805206aa0a4c22d0292312a179c1f312a50b7665281b317c506a623b81a885b703644b5428d937e07cc4ae428b80461b7211ecb9917520eb45d041ab88ee06aa119c23307660ebc6514233991a0ec46434231989e0ecc5c6422f877e367a116cc4b07620ecc61942098e5a1d9c0f9873684070d946a7417b99b634141d68cfc816b138405a414582f6051461b8321188105ee6188c3d0646311a082c10502f507a61fd83b707f1062e6478327064a320a0bdcf151df105c661f8c4d064630d20b5c0fd099105263668b8a828b0c941938c2e8287261412d888a827f308c6268533189d04a66a582dc820b3c540bb8171103903ae036835481cb0fec1cd83f8818327bc3228dce8177275c4f8408f89d616ec51b84be80c325f40a1828a80bf13a47154045808a107c0228599136e051425784a7011e017c4368f2f02f63cf42da84eb00c220d4433817d06ee398471a868d0d12219435f866b1b7a0c1c05d853d109902ee29c85190a7a2112030c269055208ba02fc08f028a01142cc89b7095e129c02f80e500c225b40a48b1113521de427580bb13220a8c2ae80c1060e0d7c33686af0aed03060728599008a26dc03080bb1322017c047826f028a) (ReplayFast.packedGroup 6 0x111c2e485071bee375407980c10f261e44586870881e70ab4150875a81833754060875b0eb2098c37c40c1830a01fc060879681bb061400880dd1aba00ea06ecdd501e61c9c3cc87590e1a05b406e8a1d0e9103ce14e8dd501e61bc438986f90aba13ac322870881e70a746ea801104de00ec25080f3017a0cac07880fb0bee354471e40f38e321ca42b0871680e700e43408072811f0fd45ff83f080e7018438d876502e600e417b82fb00e61d340758371086a1064345875f1aa2358a039c07f08a6005c22381c7056a07ac14a81910342084a030c03900c21d9c092803880c3111c1c7844d00fe146c3508599023207c201cc03900c201cc04780f31baa0af44db85c90f2e1e542b0875681e71c94047c401011612c4267871d0e460ddc3788e5d09be1c9a039c0610072100403980f30de21a8415c818301160ba42e484cf0e1205f4194874704a2114c2238451089a0be417e8ad70d521c4c047870c81e73b44039c07302460652039c073080205d417c82fd02962b5c15e871f04de036407985f90d1a0b7c391414b857a1c5a091c4a10e2e1d24090c1831ab901ce2238dd5011610041c787170e961cf40c189b70572133c15182e30e8a172419482511c5a1d22030c0390802022c17c82fd02de04846ea8061029605ec06e87410e7a10ac03982a3017a0b1407d855d024617fc30285df0da2035406c8d790e861d2429183f082f7111c1c7874a829701846ea84010116005c2298235042e04540a5877702f61d6a0a5c16f02961d3c2158073055a095410280fd0ea6103c3aa8edd0ea1081606b82c70c1638f20a5c16f14390186200808b00c201cc38040618802018437b80dd89420652030c08b01ba375403080fb0df10376215870080c33754163816f0e261be415280610296190c10289f880c3114c2238451089a0be417e80d501ba1aa41f8852300c21c32240c70702221be2090c0390b8a366c01c86b504a23754200808b0902015420c84e906521c2c3bf80bf024113a60b787730eaa1c243bd842b00e60b1407d854b0c1637f2240c0390d6a09446ea840102de022c17b82fb082a10641aa8371090210ac03984e90eaa1c243bd82c501f602fc6da854b85f20bf406b80d90e8a2b5c3c144e98efe1c2c128816f017e047a240c2f905fa1d3c3b987710e021db42a580bf0ede372c56b87408803375c37543fd82f238321c7c4a1032102561f9809486571cf437c87591daa1d6a194c3770ee907f638b8ad70e3d0656223819082f710ac1028729002e1c4c06580d7017a095475a8b7e81f317141588eb11b0500e601c84b10ecd02562918e6280bf0be417e85190a2e1cfc56b876080af1834291873f0ec203746958434807300e43b384df083e1dac3b286e702fa105c3b1855b08361d7c3b4805f053a1e841a881df038e0a8c3a640398ece1d94373817d01161d741bb871b086a1a3c2f787a500b2015c03981e1012a00e40d784df03fa188c313865d1b36347c3b487650e3610d4344867f0d1a198c34a8453088e0bdc17d82fd0b861dac07c8481090606543af84210a0a0fec27483fd02f60cd467941958dc20eac20783030ec60ca407e855b0daa0cbc200830d071d03e621586e105da0be417e832b1ae60c343b085cf15ae03e439f81950dfd00e600880388f4b022c3ae86e70eca0ddc0be80730f47376c04940c7818e13cc6e447a180de0bdc17d8354811712ec045479f8e9a156c088876281170be417d808b06dd1e7600880368f3712bc1b3478586f60d9a3bec27905c90bae13c85250496053c17546718882112c3384779830a0baa39dc4d9074d1cce1348a4c85670acc6cc472f849a1cb623c852f14951c460868dfa8e1f121433247038b8215442aa84ff07e91bf61be8e908df711e42918a4a8ddf095447a46ed9b1a031c40f46e98b2a138a372c5c10aa91b7620284208d9b110c533469d92160ddc48c46878f7a07dc45146699a8219a434346158c2a095434e46cb89aa0e9a362c5231e311afe2d385990aa91ae627b84fd08a91a8615c8d748d3b094c434469784aa24ba32cc91f101207e44e24649855a265a31fc2c103bd18662e28aea8c2b212c133896e8c1306fc2a941c383c6123435c80090385179e4f1801d1c1d17563248f2285e70bcc4d845bd8b7a07d40f987ea8b7b1f340fc89408b2312c402245638282218a251c6c90ba1127606c849d0b79119e03f81f0887f14bc6c840b5880a02d21b0c36110010efe30d862503fd09760d9847108b206640f1861b0c2a1754312819b090e097473f428f83c2277a143c1a103e1076e221844f0a1902ae12d8df28147028c57181dd142e2cc40eb8a7d038a2a6c0f189df1a3a1a9c0558e83165906660f189de81570b34168848d091629f45298b148147028c33680ab032f0f3c4ff40cd9dfe256445d40ab966a02ac1158a3a8157028c251866c81472cc416682cf01462cd40558467155d02ae0518b3502c205940a9815b015611a40ee8ae3043206440df85fa8157285c00e80ab14fa1184066811503be071416682cb058215bc5148a9b0d4e078c55540cd838a35bc2f18d1d148a277a055c0ab15c6028c59a816102ca054c0ad8da5037e08642fd40ab81462cd416882cd14a62c540e28189015628ec2458461019a0a3c59184d5077a160c11f40cd815628ec04f81db142e))))) (q (q (q (ReplayFast.packedGroup 6 0x151c2d840938b4e16642a7408b8a4211fa02bcbbd00ae10da02cc473051500e62de85788023039c2978288801700440058036802b09f435a400b80b200540ca80931cbe002c01c874701ae022a00bc1811d4d00560ca8093002200540058e5f006d005638482f90f3a1c2c1bf870100721bdc2298017042600541b98b4118de0aa414f86f10e260adc37c406189523b2a01cc093007209ec0ca403980720be417e8ad700b21c2c030878701b2022e3c7801505f20bec0918b3e80c3016437580590e160be417e8ad70f0e036401c80150f1e16fc36c4059802236ec01b40398016024c2e482e5055e07b200ac19501c6022c01c8011002a114401b814b06e20264384817f1b520a740ef8061054e0aa40ea86f100b21c4a0a5c08b05ee0be40a2412386e23c7409140e38016094404985c914721e72045c25101260044045800b0b9228e401b408b80721c2c04585ed0125022e01c86f5011600e40fb86e281170b4c0a5808b05b20b5c01c8453088e114422682f905fa1bcc3808709036e09641b986650dee0c24071414b85b20b5c01c8453088e114422682f905fa018412986f50dee2b5c38586a906fe1c040a5870881c72b5c3544061807209440498453002e094c37b81a100c2036a01cc79d02d609440498453002e113410a81830a4a099c01c800b1cbe038a0c1c79d012607f472f818283fb09ac12a872a83db024c2298017042a0baa094c1291cc9060e133800a81f703ec1508e3c82d7099c1288093001617240b582e482f71494126416b855e002a077c427017e03ba04ac5a707e1024e04a83fb0125049605e816a80c71214130806282470dcc3ba40f38b8a28e204ac419012902ce1918b84812b03cc3cc80930e260fe413782f905fa2b5c3a58793012a02ca08ccd6b1735025604a879682230aa4134865281e707b407981190e1a1c240bd8a8f0d861a4435e85b505920be417d84251d561bc420987070ab6184421984a709520dc4088411981e6048c0fe812502f2106c2da81191d1e2a3a092c1230e46049400581830572379c3c741fd88361c9a092c0f305520814104412381e6048c00585b90741048e22984470a0e005c08a80cb01e606541568ebd017a048c13b87911daa1d12091cba909d61e42079c2fb05fa094478081250e1a1a843c887270b6e05e415680bd1b4e1a2c6a8816b024603ca092c25109d609bc38486a10de20ab4322855d0ab604920f6c1ed1a1600e437a826f0e7107b60fe870d0e7207b401c420994861e420fec1fd040a37143844205855213ac2da8a4102ee163c2bb41fd80721cd401c86f500163c5c38a81830572379c39b41ed9ca6193c3488bcd0f2105ee229844708a2113417c82fd0a2e14643548ad70ded05be03f8286812b0dc41b980950eed052e2548e3481170be4045837f0411049617d82fd0901048e1528d9482330be417e85170a3207f2088c3670e0103f62e084ff15d503ce3ac81110f1503ae0ae85b081b71494124409385ee036c0758195037e06ec61a8cd919122fac0498cdd044e03cc65a409381d60bdc0ca81bb17d606fc6448cd9186a036c04980f399b6075c12e8c0681270bdc0758195037e322461a8453196a024c16a80f281d70be417d80eb19c60c8c67840f3801618ac6b240eb81d6118422e8d0081d7004407581950376199c24580db0086007417682f905fa01742ed85e30bd6347c32f86ad066a27f47418cfb19d22fbc1c3838906160a2a075c2f919d60c8c680409385ee024a06dc0db05ee2d8c66c879d05ee0be46658099064a333a06dc0db0f39037665e83231989036e17b82f90c02026406acce506420c9c6744093996a024c61a40c78b92356a049c29d05aa002c03cc5c905c901ce23085d880c308540e381ec80bf11cc2c6405797a60ebc67f400b8016015c1c0876680b3060400b841d00d2033c15940578eca0be400582fb1e3a1d741b980390e6201e4254842500be1dac16482fd00ae107c38d8173086a1a2433585df06be0c24030876080af017c3b584150ec603f420f871a80171d9c01c87310dce01c402f876b05921b8417682f705f20bec17e85c300e603743af841f082a1c6c3b1876502de03f421380c701d60d541bd875d086a1a34344868f0d2219ac2ef85ef06be0d7406a830b061a0c24198832f0ec210bc56b83f10e7e14442cf85a700ae036c3b485bb0d32157c049805900161ab4307843d090613b4180846481d71b9c02a805f0ed61d94063841f0e3605bc01c873100e21e8a06ec05f08321daa063c37106ee1d9c04a875c80bf017c3ce40c183aa077a02fc7671b8e017c035871a812b0be417d879a80bf017c3b2406195ae1cfc06b86fe80bf01cc03087690b6a017c01c873105920bec17e842502e6369c34486910d3239bc3cf407380721cc417c82fb094e12a43b387850eb9018606087650b6e01840398763012a1d8401c873105921b0406c86fe818300e439882f905f601c403c86e70eba0df478e4073881e01863b281730b6e0bec17e875f0be604443a680fb054a1574063403980e600e403080c101161d743b283730072018403980c10e360bf417d80dd02221d8c07e876b0eca16dc15681731b0202f437f40dd8072018403980c10e9a1dac38d82f705f61d94585837101d5030600b80cb01ba37dc392818505d216646d581c108a6) (ReplayFast.packedGroup 6 0x2cc5c344b588ba116461c424b888e092a12bc25704de1a5a12bc257107d12a62dd85b513e505061eb8057028103d66a980f4837306b40dc83d68937167c24d44a7908a219441a806110c1095e12b88308937126c22344a3911602f447144a1815a059a247c0330709120e0848059015a0a6a240c33b06d511ee6c686ed10f911be2518d2c88cb09f420e44538afe114a205c00d08150f561ea852b050d003e007803688bf0fec30383f488b736ac2cc8a3886b310541ac4455815e35fa229c58100e9114636e8354889b26c443e825b12f50c2e185831a888f14b42948286887b12e425a8301012510de2a1854900e910ce6c686ed028110c62a2854d00e910be26483f887cb0c6450983e519420162216c28905b2014a215cc7b198a14cc6634427864e31d2212c59d0b5e1302196c685065a330c1918cba81cb0394237441d85f6154220bc32909bd104e2e085848817003c01444038b3e16542a840e981d20162106c20d050d10061f2831887bb061404e43db804a35f21dfc3f9099221321d9c28b07e10ec6027805882cb054c0b2809c875f073c24d4381804e0e0401b43a1822601621cac2f910990dce1b9897686bb0d74568828d03e60dcc4a5438b871627620b3c16704250e2e1b989f28713125c1a040eb881603aa19ec10f067a014a1c0c06d1d710dfe1cb814485870de4161435f8b7605f4387435d92321f0c1b9863112150d6e06182670b7e0a9c58b43359b160d520e9c1d3021a3742197c4cb065d0c361f680e1019d00be0268058800b0014017430b800a0c2a071c00501c50bd600284dc85df001439d42c7800a192a06fc00501bd06f600286b28373001426c41ad800a13420c9c0050ab10636002860c80fb001403e4169800a155a0b3c00509b5058e0028e50815f0014057415d800a0b1a0aac0050dbd04ee002856481a3001423d40a7800a029a052c005098d028600280a480eb00142d8405982d200160ae8059027601d400285ad02ce058c0aa85a9014211140df81d705720acc0f7827f0412093c2148214814301dc03a405b878627fa02cc059075627fc0028193031a10bc216805b15763a54523405b81a206341d883b30669016602c807502ba03442d681670b36075c0f781bf07b6082402d84c1152a29640d9863c80b3016c02c816702aa05740ee809d02ba077403a842d086206fc0c88d67006a110c00686d280b3028422d8058814301d40ae80d1032616b40b3859b153e13040eb81ef037e082431e81b30359016602c818d06fe03441a68345066a123c1c040598646132c06880a107ba0bc403a815d01a206341a68351068a2aa45078afd15e2006c021848b00b2295c0dc82411b2e078436381d714ed064e27a807482bb06340c9815d07163aa455d415d832601d40c6815d09ea2aea0aec1bd0a2a168c0ae81bd0532064c03a81bf09ea0644511830d08ae2d0c0d6834b06bd06f60c9807501a213d41ad8075000a06fc6b38a4706b9064e03a80d10456016c0df8d6703222b74220832308062b7a03ac38900ea2b640c98abf045603420c9c38900b6075c5388ad5071201d456c83dd085a10bc0c68aa31d2a2b2c26582f508be123452d40758712063455184d70b52058c1ca8193049a343c51782110b3611a40de858300ea155477541bd8b5a10bc2d48431037a0a1c748847e837b168c0ae8e08831b063410f80d0831b0e240688223031a2afc57681bd15c90636068818d0712088c56c816702c605540ae85fb00eb0e240ee8a0b00360e2c5658583085a0f14210811507922b0c0eb8ad5075e01d4538418d81a2016c1ee8223013e06342d68167037e13d40eb8d67032207740f78a85160211045118a9f04120104177801f080629a458781e30366008c2e9432b83c60caa1c7c3d31c010e262d6816701a208a41128389072a06b457681d703de08221c4c3890b5209442cd855102c6064c126838e871309442d4816303260934068821b044a166c0aa83890aaa3a821c4c46900b6064c12883c507420efc552838903ae29b4544825d15690efe1e285a902c609342d685a302ba135c11f82110b060a640e7800b07b6022a1d0ce310a16135c5524393878e033a1c7c1551d410e2655281dd140d0e1e036803c870310bc2168aad1d2a2c4a1bfc42f085a2ad474a8b2886bf2a7c58e8a8503c619a21aecb011686123c58e433595e63aa455443318b6e1b62197c0a1075e0e4a017c02f0f010226044801880d701ac50a432b877e277a194c5a70b321542186c1b914220642185c4750a79002e00586b88613002c3384301801618d2087c00b021d0bf600586748053002c01442fb801617c217cc00b1b7d0bde005861e840f002c10342ed80162c12080c00b02010bae005865a85bf002c70c42d9801639a20d2c00b03490b5e0058d70858f002c70342c5801636e215bc00b1b1d0a7e00586b6814f002c053429580163442145c00b1a250a26005850e8033002c00c4287801611520bfc17f06a903ae0ad80ea80c714640314263856a36da0d0c51f034106561cc819484c30fcc36242178b7e2832105c5c90ef906a605881a8841306ec31042058b7e13c20fec00b19ad07b6294820a8343112c733419588963a8a0c1c29f12b105fe20b834082d702041b5415184fa01e20a5c59902a23532091c249048e165c32040e38a82)) (q (ReplayFast.packedGroup 6 0x8c6078803d006a001c1be804907ea2ffc0da809b0a9a09fc16582e901d700d404d80970a9606441c281d71d3212540aa8d9d097a03aa024c1b5046201242c98259184501260da827f0b92012412741b5806a0b3c0da83f501ce144412984c90ba217f42708ad684a70b3c01a81b507ea039c28885250a9a094c148ca7b0709094e16784e1092a2b5c1b18293061506d601a81b5049f3a440b840eb81d60b6a0dac2cf01ce34b421f84e10a2103c66d2803501e210a400383f3007a0df4748819100763a642228027024e084c01c8593065200a425685d3036a061e12986ef094d00e601a803b004e10a404d80970a9a09fc17482b9081e00e2093c09b012e0b3c29284f10a22042e09382150522077a078cda50852001c01a803d01360f5c2a98e7b03220e14222802b004e05542c5810a800f359c07883fb1b4a007c01e808d046212846268b4d186a075c25a8303000e2fda078cda501e102c605880ad09ba0842078cd67006a00f404d8187050603c409f826d0b6904fe165863b14721a8415785970a3103c614183d7027e350c03e80f11d32173c4164187830e00ec0158010830f0b3c01a803d0136025c1eb80af032200ec222802b02aa272c085c407075103c6135825511f901f65c08c290446304201cc2cb05c20abc1d040359ace00f42f785e30a960d741fb8191088611a401a825104da035419485810c62131c72b8186806b064423484450886152c1ae83f70216178c01a816502b23ae42ef80391cae10a4268803b00fa061c7238631051a07cc2d383290e0a144c13f8a7b042a08ac07882b50659061e1a08549082a2ffc22840398bbe0a142e340358322110c1ae854b0dae00e4127803505a205fc204818686bb10c401d418d8b4e16641e4410b9ace0d741c4818d06ba177c2f1803d1d7235842c9863b01e60f7403d83a30322082416c86a1055e110c222842f068213b4108810a86bb063401e83f706ba18c40c88469065209b40c5435d880a0fdc01e808d031a152c0c88469092609b41948e57085200a41ae44c79aee01ec0bf449387ee06340c54405807a063420281910b6211a4136832907ee18c2202c1910882131a1c4c1ab0079002e180800b08410d9e0c884690aa5093e1fb8e47007106362f8818c835702041ee418d8712359c13f82850a4a00f42a58e571d7210a42f182cf07ee09442ef854d06ce06343188e471d3e168425b828d03e606ac0c8824f088a085407882b509b503c610280f10b5906362a68525031a124c1fa840507e1124e2a6840f0319061e0c381548713359c249418d87121fcc0c644979d3a21d2249c385086300ac0a243678926125c218401f8ac2007c00e8b4482970da40a583668be300f42f7c42905b103c605e80f08bdb0c0419444d18852134401e432186422f12078c0f102f236822f1cd6706a9134601d807d019509b613684d104ce09bc48445df87ee035225cc4b918890d7e2e4852506bd176e132826b0ac5176624289c4883b170420e45d398a22e3c1118c148b9f06d46288229171d114675c8450836306c40db8bf304522dd2228c54908a10cd622484430669171e1fb818b0b7b0f0c1fd45b587ee12b22d8cc1b183e0c9c61241b5836a2dbc1148bda8b4716bc1a284210b4637c2228c3f508a20fc22d6c81f1aaa21a2179c2f3121d16a61d5814907ea10842d1c3e3080e14422cdc02b06c5163e2cf85950a9d07ce0f988c885b30b641ee44ed8a92114212fca4d00c10966276825912d2097c2b1458d91a6238a2c0c6d71b0e00a401c457f82a604f221cc8e9090a225a16ec43905b915e668181b317e115de34e87c28acb2454490891919be20aa16bc2d703e115865a5801b1709157e63b8c7d064631d20f9c89703e6228a2adce990d7515661be816a8aaf111c17c454b9b7600f21d2c3ab074912866168c4f04562e321afc2791e2105860b084a084c30de41af41d382e61b3a041c08303a50386070826081df05b407741898312174a07ec2b501f913361358af4841b0424106444f83c60bc423984cd0d8d0cd62278334881310241aa454986aa103c1a0450789ae141a278ca7b09e1032673980c889c3138459386c8832b0fe40ca83fa8a8b111c126454384de26ca29ec26904ce21fa296c1d71dd90a6e0e6829a884f109c63e420d841a0a62295c0b100b113b627688288a530074138ce5b1bda176212cc27104b2211a28cce57085200ec1fc8155092a2ccc08942dd85ba308a1ccc3990929094e12982671049140e47c891d1236158447f42b7841e139c10842978a060ada106c1cf041a0a5a0c1c1830c91145614583ec86130a2414580af07e10bbe02681d485b702bc177406180c2129c2db8ccd1a2e0b6a09dc5c3084a19f418484170276002a288c09b012e01621eac3d500e9143e2e383088a0f135405b433f867e0a1a282c15700a60a521d2c3a500ad13c6167829500320164058824e80c326bc4b989bb00c22512253c4a710cd13b6482825b11ed03a60aa80e881ab339406a8ccb064a3362136c26b04ca09b443544e98a5611fa26ec2cd00b1136e0058584879315441e48554802300441fc44d98882112c282440988120d021e8c3d106091006002840100b1064e2018607032510fe357843e89a3209c134882c899720bc1378922898f284c0a244b9989a0c9c61a40b3971e) (q (ReplayFast.packedGroup 6 0x132414a8e5f07e6113214acdbb15dd01d603a80e31bbd0a4e02186171bda378a093c12719022ea2033ce8100cd04ce099853d0a850a460ad857e828f16dc19881470c050a3613e813a850b36ec56884970176163478d858684b736ec30a41439b76125c568825b06e636ec0a1427f8a460eca0fbc4ef03ed008e2398022842f130c1b882170d2a194472942699c4e0e0a132c3e109d1097e2cb86e881d736ec075420388ea080a011c1e30046191a0c4c2f103c6008c0c442599486128a129c5530dca1432018c0310031090e09c83f082d3090c0b4419180260e6c28a41678322059a0fac1f512850836009820d03a9093e63e8a1f18e9090613783fc838706cc0e14149896e0522118c2b10c3108ae01583e4832708c40c9415f8b9211920a0c15702be0502081ce8102063a9a09ac135193d04e62cb813880bf017c62a42219e5609bc79141fd803e083a029c10300a507de1b58369096e0c720f9c51701b20e441ef41bd8a4e0c3206ec0dd19690556098812b02a906c61938320835302141b64191859a083a0c3c1c902c5058600c8085090104f6163813c810f35a4043408981120fea043c1610bfa11040434183853e0e7c0b1c1fd03d505866b485fd053e14dc0f540cd819a3bfc0c1415d86f21f0a044c3f907760c541f84085810a02220a4c31309d10506029828a827f165c2cf85a707a904e62cf85a70b560f52058c0b1042504d664283ad1931017e02f8229043a2e5202fcbb704363182025cd3d00bd00be025802e826721fc1348562825f088c62b412d82be1412093c22104562e4a08cc90903ee23ca089c5fd09920c5c40084790499042e1e88354820f111c1244105803e085207ec613033503de6338c63064631aa079cbb301e30c945d640eb892e02f42c640d195a20a9c2c640cf82fe13b2064c711003103061ac8354815b04d40978058800f0e1c0034093821e1032030c5a70935012617c859705c900ee10a8ec7037900d61e2850a8053006400fc0ad0a55001e00382cb003e00d401e8e570852026c0ae812d0195001e6b3801f0052001c01a803d0136025c00f8e57085200ec065802702c601241b383cd1cf20ca4288840b025606440ef844303a901260938006807310f42334007803e001c014c429019d001e1368285006a00f404d8097003e001c1fb83710a9610a474c803b0196009c0b181911b4a032422b844300720eec1fc84950b4e16ac2338511051a0bbc0a4401f9ace369400f8049006a0fec5ff83f5007a026c01482cb0b261724174837d01d500a600f8049006a0fec2148e5717fe0fd401e83f70052064408c828b0886111413f83f10aa208c41d385c10a22041c59382c1018100a600f804907f610a472b803d023200a413f8328809336940308049003e00d401e809b012e001c2a585530b1e024c13f82cb0b92153c17480d10a3e148c22a805701e2297c28d890f036610cc5b940f182c206a428840618a9600f40248779003e001c1fb89cb0a4a154c049829104820e9423382f28093007c01e8049050603c4030850881e3012414180350a96007c01e800707ee0dc401c80f3147218ec2cb8e5708521a84157820f03223a6429f844502660b746bf84cb0a060504076843914bd01266d2804880c303cc0784049807a00e40248a390b2e156a024c039007a1a042a5803506e2007c00383f71396094421482cf007a026c0c883851d32012422281550a7235fc085805706ca297a024c5790ac900e614280f0803f369401a8049003e10a472b80390a96001c01e85930136025c1fb855308060ca41f9813f1b2e0644221823101d201842e080fd0822161415f811280c30a341b8820501ee077c0ea837d056604140f9843b0d2a194403081b1030d018669b806081ef0a3410280f706e20a7409c82b3020a07cc21d868b068a35441b78e3d04be20ac13284a6846316ac2ce8550827f012400f84290652395c0144139825e0b0201cc03d0232012200fc049007a007c72b81390ef200e209cc049024f00f413f81198852395c01a81911d32049a00fc0490232172421482cb02723694049801e827317246d285e08233012401e803504fe395c214811903220824093c295088a049a08cc43d08160b7a024c139009200d401e809b027e04e401a83f90852395c024854b007a026c00383f706e209b40c88da51d32115c22184450992084c118828d023205240eb81d50abe0acc0f9811d097d05260ef829d149a05245ad8c9317ca300462d8cad089e32aa118ce5707f20a2c21483f7005206d62d38b0682931764483411982322e9209cc4291cae012401a803d0136028c09c826d0c76369401d86a1055e0f5c1db815482730fdc69f40f187ee09b469f404987ee0a0c008828505960a0c01a803d0136025c1fb89cb032213d422283d7015e103c1d4401f83723c82003ce57000e10a401e801f01e20e4c02440f1819604e431d4049803e0d9c00f826d1845007e0038429019600d401e8097013600ec013816300920b2c0aa812b05d2165c2e4801f050501260038429019600d401e8097013600ec0138163050a09fc292801f819229ea003cd671b4a03c4003803d006a10a41be81b500922ffc1fa82310b26007c0a481910aa211142ce85c10f1216a200fc3d9003e09646138b811852306c34986550cee0cbc61083e10959) (ReplayFast.packedGroup 6 0xc946f08bac818f347430981c2818b2ecc1918bad005600a401b404b850e07542b4820c80532ecc5da8b83005200240258bab08c236ec00381af031e06fc0dd8b970c762dc4299861508e208d4243869f0d4634743098d330386066c0398b7903c22ebc0518a52805300a46dd84f5172e18ec51040299b76031c6d284f50ae200cc5cb86150a4a0be406d817b0026019403d80c5029e077c014871080972ecc036804b176236ec07881bb037e3ae45cb863b0c2a1cbc07940f180962ec41fb80f0809704245d68bb508b236ec0038343037e06bc0dd8baf172e18ec5b8848b0c2a127c11a804a821336ec1be8007037e2e5c31d81130c29020e0e381ef0b42020a051c1cf039a155a041c1c701060a64084801900df068c0b14067983e31241148b8880ab0d0c1b7404380aa010c1e180a280ab27fc021c0430a3a00ac14a8a8b059e0b2c12d803680870a5408d804300aa06744fd81d91b760774033815280870a5402185af0b3a130409f81d702a60b2c05182cd00de3bc20a9c2cf0596185455e406f859a16740a9815b05a201bc00b841f0206117c0ed81d4827f0b4416680430b5e167426082950596075c09f8ef109ca107c1874043832636ec16782cb0c2a064c0468295008607140d98a6f14120cac5694193852a046e021866d084a0c8c16782d1059600dc2ea802b1589019e0f48a27043e29aa021c1c10cda064c0d08a8103b2286c16882cd14a62c642d2859d1672010c2b7858505260f4c08a80d28087064c1668ae705960334336819303422a0459c846105a20b345298b1903b2286c0218ae702a60454149811b033e0eac0ed806703a907060c981a105a20b345408a531632076450d8ae70cda0b2c0378a3d023a2ce4149856f019901be0378290834307040c981a1033a077a0d0c1c103262b9c51e81a100aa27ec10f8ab083d307140f181e9145a087c55041e9838a0b3c16882cb05aa08944938237145506860ef81938cda064c00e8a9d038a0b3416581d716722a0423081990c3a34742f486a71ade39f4514419383ba286a0c8c5910c6504e609c851482f336ec415416d812610820b2c2cd09050436086829a81fb166c2d1400d801a0cf2075c3370ab103660bc86ce81a304e417d83f8817701fc16b40b785d605aa023c04701b20a544ff841b016e165c2918a39050902de0038371052a03644ff841b017600cc0368eb902b2011c06880fd0636112c14282d90c760abc1cd819104220f2c05b40d19b760dc4003829501b227fc20d80eb03da02ec0368159008e397c1e480e1034203442ca85c10196084c2968b96828701fc0d240fd83d20fba06cc007037e011c03683711d72001c01980d901fa050c1f8831b089205942eb859300f615241fd4165800e0364023806d06e23ae401980fd02860fc40f6831b089205942638dbb15a2125c1b8858d050a03442c385b30b7216fc1858193049e15f44f941438b2e148c5ff8a3908360a1207ec3ed07d611e418d40d98176001c02381bf01b2397c291814301fa154c23484d5077a094a07ec37107c2062a06cc007037e011c036837101b2106c1cd82d9050903661fd81ed1a72322205dc00700da0dc475c80470a5e3c9a023c04703da001a023cdbb092e03f405d8ad101b2011c0b640d982ee36bc2fa867901b22cdc574858914a227420b6cdbb01a202ee0238dbb092e16340b68dbb092e001c72f80fd017612746ac83251a4e16ec4e841ed9b76125c133826f15a2397c05d40479b76001c07e81ed1cbe011a0f6cdbb092e2b440bb8daf0bf21934738841f0715011e6dd8497017609bc1fc82bd071613ac02380fd939e2792023cdbb095207cc1928d0308361422004c0091b7607b46f08bc680132f5400381bf03762ea40f68bc7005600dc0048bcb064e011c5e08bd3063a27fc1d5829e8013001c0dd81bf172207b45e3802b006e025c2cd81f1011a2f545bb8471175206bc0048b7d03c607fc41e825501fa188a004c007037e06ec0f68bc7005600dc04d80991752075c5db863b05fa18547788207001107b65ea832506462f2c1a68bc083cf06bc00341e58376001a09bc1371c4506de0f6821480eb165c2cf85a700e906760ee819d078e028a0cec22f026e06742d2859d02b60d2c2c28b08833f2cf42b98b38833b16bc2ce84c103b2077427a819d00d2348c051419d859e343c0e282cd05a204fc0ce8aa114de0ffc545419d859e0b4416585d504322a1a09fc2cf05a20b2c55e85d51519046e00e838c805329540288028822f0f1428640c9803e045c0648104822f007c12283b10031018609f83e880bb04b4030824c80131cb41244001800231cc0eb8bfb091a07745a78c17052a317c638825d1d062f7c35382091a3a0a3a000cc7100022d3c0048c65064e0c8c6368c69005634c2004c00106a62d3a000c001011a305c0488c6d18e20d3463283231bc231a2000cc71052a317c00081b7182d00066388c61052a317c55c8ab70002001c0dd82a7182e2f7c31186270c5211c430985e90d4a1ab40ce819f03ca079c11c823b18e611647418003090e122408b811a80033184004800100ba179431282a7852a317c60b82d50401046e08d85350db50a560df8006808f00cc2208449008e0a542ab854500260b1475c40478892110472f83290116096c0bd85570226011c75c429f9b76)))) (q (q (ReplayFast.packedGroup 6 0x16602c8e2080bf03d402f412785f6155208fc48d1d06031c353411182fa064a081c56b075d01fe1b8807e81eb04ac09340c982ee03d2058c0c9016103ee239818881f3040c33740919236247c07d81e91132024448180f91246172c0f68b0a81f703e44918091120607a444c82a5121207ac48f409183d203e44918899012203ec484891f1b761f14088812881f70abc0f480f9012a1f1448f86b104a220b449185b701f5024607c892303d222646ea81c71212247c1558dbb0f8a35a448683771c06024441640f9923e03e448485bf105a36ec3e281e904da03ee0ea8e6a81f3170c0f681e905761ac4128889902e610d408f868b1aa207bc416828301f603e448141ef9d9e13ec14b41ed9b761f141b88377094a243208fc82d03d2226448880bf02e6047a0f4c1e9123d07ae48d82d31b761f141bc826d149904a66dd87c5055604a20f4c91b1b761f142678909083e248c2dc8e610d2a1944729882c8123023432c84b104c6247c6dd87c512462264048891a83ab20b405e889883a704c451c41c587061e3401a41c38882112c29082528087010c1c141c18a4a0be20dcc3f901fd04be0978c8c836702a421341a58262164a08dc11b047d0286050828882b7106c1824095826218ea042c28b0032021418a809506dd04c6247800681730dc4036807e815327fc1e1834d198202a426180a681530d3405440b7909a03fa054c0a906920f6c0368036815327fc1e7846b0c5a130c29d842b0aa611ac4ff8cc1068e0f6c4f883791012020405b8eb903ed029e023878c80cf1afc04540558056056a021c08500a900d66228295183e010c5c48067008600d45c440438172010c62480a90796029a054c0b9008631244ff80a7800e06fc60f80a9043a304a021cdbb079a11a40698043083e36cc70583fb03b61a6c2a380a6817300dc532802b07960512054c035171202a41c984b8806b00d400340678436304a01ac1bf183e311405c81bf0262019c23484d7006904c602d813108d2135c08b857b01c60bdc1bf41318452312203ac101012e026400b80748257089c112800880f301e457740ff825634ec644835301fd04ae095835116b104ae6528ca708b204ac046834d068a32242948c96825700dc015834d1a7d03fe5ac812b194e326c0238ca5034a1aac07f8130834b0d5c2ee833302630d1c64b412b993632941928de119210166095813100b105a66c680d30051018e0d28b4702d22e7c0318006834b06945cc8169173e2e9404c83231bc22e6a0d2c169069e2e7a0b4c1a502d22e620d3ce15049506961938ba480c70d141a68b99174a2e9c00e81bb06462e6c2cd802b174611645ce80631d1209c41ab83ab011a0e0c50983191bd6137c13284d9046505a64ff83c3174503e60b480f8834728e41c141a184a206ec1ca418189760e5a0bec3e307e905d613f84d5047d056e012836e82ab36ec6f04147819a31ea09ec58308d9046601b81550195044608c81f903e903b60c9809701360bb4082409d99ea326c5f68c0919ee2d9c12e8c4481070bdc0ad407f813a02040234073823615ec11f4063866634640394005800a0c6200ac007002a018c034807f127a15d4041813b04f6254420f84c31252227c1b88c6e810725444ab801500d201fc2ba893d042e20e203fc01500d21f2441c80630b9226dc13e889f0d6a25440488956802b20e403f801504ce24f200ac08300fe20e4031826b002a23ba041c0630b9201fc1288d09010603b42ed88ee81db227c4ab89511072018c4f7868b02a2354415780fb1265020e03487c906f2254203fc0690f9225441bc895100fe24f403487c91072018c0a3895712a60a3401e407f80d21f24161895080c7255441c80690f9205d403f894706ea25444a983fb00c616ec21d84231cba23bc34686950b2224a433d865119f2253c4e581131bd609dc4ab8111127901fe4a9837b00fd018e4aa895100d21f24130830700c624a4242817d0b7620e41fd82751a4e272c4a7407f92a219cc03487c912aa0de449e8733127a12bc26281a280d301a400340758302040404c813c80d3068403a82d301da0a74034829d010636ec778406980fe06040348101027903b60dd81a70342119c0d98e2701da0a2403f83f509ce063c0d241b38b32169c0df8554835b075c09e41a7837606fc0d0807f03d601d41698133035e02344ff81d703b2306463f8c7516a2278c32f862903fd068e154895680eb01d40d0cdbb12a5067e1fd851480eb01d414a845b03ae18ea03acdbb1361010e02180748193010c064415580860552017c043005d01860218060833b010c0fe413d808604f2082c0430209007e021801e815b010c056403b808600ea0cdc0430611064e021851081d3010c0744187808610020b1c04308a5057602181b882b7010c21b4153808608aa002c0430009038e02180e2827f010c17a411b808606b2057c043015d029e02180a6814b010c05240a18086028202cc04300b104260ae8918815705dc05540f584e63c92041c07f010503b60098186812302f415680ed03a6024407a40f3868a0dba078c1cd0031031661884f501e2075c0628cb281e3321460280c5196607745b08cd30ae2334412e8be8818b13d41c780c48147081c0d380a2818b318c10c8c8480633844070803080532ecc0148bb1018a0d345d540298052) (ReplayFast.packedGroup 6 0x6400f80a1001606fc0eb805e8073001c005818f06fa00cc04b809b03c2072c0e481430032028400f80af09ce097c01c84e30b4e03440ae805c8073074c0058007012e167c2d081f102de118c2a8800d909a06e2005c0910016142436680071b760f140f281bf08d23bac083806480170244003800d0a8e00e41fa800b00ea03f408d400b801a00e41fa809103b6001c04b809b0d36150404c807f0336075c0054039878a00360038097013600e4048804f00660264006827b01be35b41448051009a00bc0738491012606b4210400d812200e434d837d1426001c72f81bf001900e6003804f00720c0420d837d1426397c048834d039e0b0406680dc80730a5435f803906fa3a4404f40399b7600e40038e5f009e026c0708289005e039c30a4039852a013c0038e5f012200cc0f281d70072014c65080670dfa038407883d300d6051a029c04f052a001c1a680330602074400c80e1063a34fa027c007037e0244027869b06fa284c0ed8007012e026c72f8099001a037c0058288801b0d3412d8d3e80170d1400680530015013e0038e5f1b76028c0708523051202c4027819301ce06fc30a80fe816302640a083bd07d9028e20d84f90a02001c72f80910066026404b809b014609ec06f85250d7e35b414480b505820bb40868711032602c41b0847f067d02d604c81de8147001c0df80071cbe024404c8097013635b4051863e813f079404540918b06026404b809b000e02440f284fd09ee02ec2bd803303be027c07881cd05da073c00f8ef2813f024404b809b1b76107c05284ff0d02027c7788028813f36ec23d409188321a041fd80071bfe063c72081bf031e0794034c06901fd020e6dd888a80ff0df40038033012e026c18d818708f20df47488157000e0404015810f08420ef41e283ec80af015c1d280e708de069c05a810280e32d5c08e8c7880d3041c426405d80ae01a200dc1e7003501262e48126808301140d4401b809220ac00d890f008223ec06b82550d062462020c0490036243c41580c300821f0c48c80d90b6e1a543288e53120e017448082af00e20ab444b823d099a39aa038c82b0092006c48780d90d2a1944729890700ba2404157824102d208f4048405d89e615741518a028093248400d841f1056243c44b8049120e0d6c48c404992420aec02e814d083e225c00d890f105601043e181690542240418f88f1059201c4024820b11f6035c12a80ef082a245a024c01b1242107c069882b121e225c05f8091099a0124031405d9242107c44b801b121e24642e2882b017e010417382510092024413c816911f60a846e589010aee159c041823080930944490841f112e006c48789191b2620aa00dc01b0832248448c804913de1a2c6a8805d10560494207891680bb1064156892080930424020c041120e246402e8897009224840bc81d30b923c5c048405d8082241c15c8041012a241a024c0410d02241a020c0490082243a024c91902f2099c0bc835b1b8a225c20f8920808305e448c85bf0b0e006e20d8896802b130c00d8e470029006e261801a80471a1c46440158022005200dc011003600560a28721002a004469a818b0442175429281e505f1006e00d80150092004419a80c11a6a05fc0e380cd03ae0cb200dc0070022003c0378036802b004401e801b052a062c00a81210081006e14a86a10022388c00d829503160054114802304361c1419680f708d204f200ac4c304a200440f2878d13ba079c0a586a11c46042419c801b031e155c00a8255017a22d2024c04900360774011832c8093004409b401b8a2606c400d4041802200f406a8e230a26008c1968295031e062c114821b0e0a03dc2c184d7022d008e11282950315006e2898bb9064a2efa008c06d026200442c98eb903ca05ec12d818a8023035475c818b00222c1c2cb8ac8802b1eb41bc888a8013003c08c400183ca001c0df8001012a0b8c0a882e5006e34d40a785970056012458380648003001c0df86a103ca079c0ee81d7002a0ca42c985c906be154401b800f02ce1bec71080010012027c10d8be718522d746018c950082006c07d4015802e0b4c0f28007037e07740eb80db055e1a840c781e7002a008c6018aef09920fe46054015837e07946148129030a289403f8035012e029400480e90246132402e86c907f20d0c00a40e9833a03a2094cc29006e34d40078e210252002410780e984360002011c48d01d200dc69a800f005604a45778be716ba32540208022825306dc09140e985a602341008623018e2fc45f383f909922bba06dc1e718a22fcc5b58c0d03c60664020848d0c36008c3128ced0c5e07ea03cc11f1815019657780fe802b0e941eb80151e66313a02ac03700aa0e0a00bc007037e07940f38c5317ea01e419480170b26054435085c906be00dc00781dd03ae0abc065813f00562db46078009000233bc020801b013e03ea00bc079000e06fc0f28d07002e036c0e084c902f634d4032812d1d720d0c1b08ce1064633ba06dc007037e01e420b8615195d028e176816501d1005e00381bf00f2100c20b8caf1a0a075c66484130c2a07640eb818f037e07940e084c901b6028c69a804d019a005c1fa4079800e06fc65781e51a0a0efc0c78caf18a62fd40c883f9099201e40eb8c0f03c6095c043818281eb36ec43480bd1191)) (q (ReplayFast.packedGroup 6 0x6d40008721064600240018005006e00940158027001e010c0094019800200f46bd8014801b0004390800d002f0ca400ac00900021c840028037004a00ac0798382801b0c8c00180010e4200dc012802b004e0034009cc1b187608a411380b300b230aa008c0090006000401b802b069a05c2006c00900021c8401e846b0006001401b802b004e003c69a81c50086169c71c8016801712cc25b85ec8013000401b802b0015000e00080370056002c0008721000a079413480010e42001401e8d3503ca00240c7800303821afc006804907060ce402a400d8baa03fa001c001007a01140f28037001e1c840028009031e00ac1c1804300aa34fc19c800315dd0026000803d031e00043908005070600dc0158027007a0794004800d00aa0ce4068847f050e134c26a80e308ed0036175804509aa13e404740098012000401e800d1af60112006c0010e4200141c18037005600f40f28055067203440af847f07f20fec1cc8286801300043908005006e009c00781e51e46002420f80cb004602f403185d502f60882004c37100021c840028037004e07947968205001213240bd83f88013000479185d51a2e293a003c34d001100166dd803d001e130c33e80051d1a0dec26f84170a1e04ec50984ab06020fd40038d5d029e023c365839d047d00166dd803d0cfa055401b84c3000a06441a68027160e05c2003cdbb0cfa130c69a80051d1a137c09d84170b360f140ba83f4800b055433e8dbb1a6a00f40d08037004e2c1c07f40039a6a155a000c001000607947138046800300046dd806d000e000c0068005031e04c4004801103be0d5419a80510512012c23c801301fe06cc0238e0b010218e46a2801b0e06018c77780f4802700040368eb90262079400480110e5e003412d40058262000c6dd8005014d002e0048014800b004c000806d1c16020400c801d02d603ac19d800100da004c00e86fb053a003475c8dbb000a00c4397825b001603fa00ec6fb0b3208b41e4835480330004318818d0029004e000800d0262004c00180471c160a746dd80191442002e6a2800a803711f423c8149002f06840dc401380020022006c1850172000a002c163015a1082001c00100060024006400383ce0bfc000800700da0e040ac81bf03ca000c1ee81ab030a02540e981a50d020b6403d81d70b2e004c01680050892033c2a4819e8027039404e40039b76001c0df800107020794001817b00da005c298861500022d5c5f08c9d003a11c422e83031cee195a001c001002e001c0f281bf070201b417f808d0032006c397884d16ae327400e845d0606197c2f58a6100062ff408a81d71a8a004a00dc0010029006600083810031005e000838105fe005c31b8019802a079400381bf0e5e02da00bc00105fe0054000806d05fe36ec00b818104060d5200bc001000e00cc1c0806d02b206fc0c783ab002e07940bd801907ea0f8417f80011b76001c0df8615026900662a3807301c5005e37d855303861afc1298a131496058428384d50379004e0388062801b130c00b81bf001a005404381d70026321200bc3f70029004e0098cb2801b006c00b8cb3037e003464240178036004c0df8c848027089c1128cd5018a2eea006c035041207740eb8be919a633445b0825d1809002e031825901e9002602d846b00ee03fc0cb8553001a130c004806d008e06ac5104009800e130c006846b00ee03fc0cb85530016378401b800f00de003c00381e50012004c6278bf11a0601e400b4009826e00240ef4013802608a45e740138a6608a47248041171900360f2800b19ea30245f68035023e33da005c46b060a11ac0ad838108d601dc0cb805b0aa607940eb81d90016042c1e08e971c4619bc24c82470c7604e4006400b83ae065c235807700b602a409580fe8003001c0df80010016154c00985c10832117a009c0070002397c00c80130132007c0c981010c7d007e00080190026001c72f80990c7e00040058553002602641a2841b02820fd200cc00b08060d1400c400181360a5401482e3055e0df401781b9003e0adc04b809b0d4202941a680630026002c6dd812f00fa07940008d2f0446195462d8c5d17f2031c5ee402f852a0df46dd802f07f2007c577402f812e026c0038029052a1a840528013001606bc04c8dbb011a07940008229171a2f445b98b7b06562d22014cdbb144200a401c808300520a541be8dbb04ce06e400f803b130a02ac2fc864d005e03244f8402f80260264017403b8052099c01cc01301320dc4526802f853a077a014c29506fa0dc46dd89c510d226fc5108e5d037225bc00fc113000e00cc4e585d101ce065407640198026001c04c809701360bb40b2842c80270d340eb802f0136025c04c80070066002c1a280190e2201340e8803f031e02540df801301f201d400f80390756106406680290abe08a40058099011a005c5af85e7197100e61fd841d080605b200fc3b50221004e0038099037e06ec04a809700160d1400c871103a2063c2a980130d9201a2009c019000e002c04c81bf0aa606ec04a802f0136025c1a2871103a2004c01c818f06fa36ec030801f0372041c082803b08963b1c2e6841f0832029402b8132805f026c00c802f00720df40058007012e054c74883e71a5a075c04a8609003f213414080fe8033026c00380970066) (q (ReplayFast.packedGroup 3 0xc0008721000a00dc0158027001e34d40f2817100220ee40e2801307f2002c27c808b0ada0152009c0850672090a008c001000600dc0158171004e023c000800d001e1354365800d08d2002400180010e4200140e282eb066e0152006c013000200dc0158003001a31040f28bd908e631440088721000a00840e283f907f60d5c1ec83110cc2195400a8c371a5e0f1c5c74015802616f4008401380021c8400b400d80021c8400b8015000200dc01587210006003460e8c430022009c0f285a7049a21342cc85a7000200dc0158721000630740048005004e068c0448229170d00360088001006e00ac013800d0032) (ReplayFast.packedGroup 0 0x1c00684690012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20610 : (runProg 6 (evenMask 217) (s20610,get4 s20610 0) p20610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h56 h68 h76 h82 h86 h88 h90 h100 h102 h110 h112 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u68 (R u65 Z64 65) 68) 82)
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s20610 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4895 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1208 u22 22) u56 56),Z6040,(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨(R Z2318 u46 46),(R Z7431 u116 116),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3452⟩,⟨⟨(R u79 Z335 79),(R Z5041 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6338 u116 116),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u36 Z2655 36),Z7642,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3735⟩,⟨⟨(R u79 Z645 79),(R Z5255 u56 56),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1726 36),Z6568,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z3005,(R (R (R Z7846 u44 44) u116 116) u118 118),Z3005,Z3005⟩,(R Z4092 u76 76)⟩,⟨⟨(R u79 Z786 79),(R Z5640 u56 56),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z2072 102),(R Z7083 u88 88),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u110 Z3219 110),Z4669⟩⟩,⟨⟨⟨Z88,(R Z4919 u76 76),Z88,Z88⟩,⟨(R u26 Z1295 26),Z6098,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R u110 Z2397 110) u112 112),(R Z7506 u88 88),(R (R u110 Z2397 110) u112 112),(R (R u110 Z2397 110) u112 112)⟩,Z3536⟩,⟨⟨(R u1 Z415 1),(R Z5098 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1506 26),Z6402,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z7673 u44 44),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3794⟩,⟨⟨(R Z693 u46 46),(R Z5311 u56 56),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u36 Z1819 36),(R Z6644 u116 116),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u127 Z3049 127),(R Z4173 u112 112)⟩,⟨⟨Z948,(R Z5704 u112 112),Z948,Z948⟩,⟨Z2130,Z7112,Z2130,Z2130⟩,(R u127 Z3254 127),(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4965 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1369,(R Z6162 u118 118),Z1369,Z1369⟩,⟨(R u113 Z2525 113),(R (R Z7536 u88 88) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3593⟩,⟨⟨(R u26 Z473 26),Z5137,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R Z1549 u90 90),Z6454,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7713 u44 44),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z3861⟩,⟨⟨(R u15 Z727 15),(R Z5461 u56 56),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1923,(R Z6710 u118 118),Z1923,Z1923⟩,Z3100,Z4440⟩,⟨⟨Z1023,(R Z5748 u112 112),Z1023,Z1023⟩,⟨Z2171,Z7136,Z2171,Z2171⟩,(R u127 Z3291 127),Z4767⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z5004 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1403,(R Z6282 u116 116),Z1403,Z1403⟩,⟨(R u49 Z2547 49),Z7587,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3642⟩,⟨⟨(R u79 Z551 79),Z5186,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1644,Z6504,Z1644,Z1644⟩,⟨(R u113 Z2958 113),(R Z7768 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3930⟩,⟨⟨(R u79 Z752 79),(R Z5505 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2004,Z6994,Z2004,Z2004⟩,(R u63 Z3140 63),Z4532⟩,⟨⟨Z1129,(R Z5850 u56 56),Z1129,Z1129⟩,⟨Z2217,Z7336,Z2217,Z2217⟩,Z3328,Z4847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4901 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1274,Z6054,Z1274,Z1274⟩,⟨(R u110 Z2330 110),(R Z7469 u44 44),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3460⟩,⟨⟨(R u79 Z344 79),(R Z5050 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1469,(R Z6352 u88 88),Z1469,Z1469⟩,⟨(R u49 Z2705 49),(R Z7647 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3758⟩,⟨⟨(R u79 Z656 79),Z5266,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1770 36),(R Z6584 u44 44),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R Z3014 u90 90),(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5649 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2090,(R Z7088 u88 88),Z2090,Z2090⟩,(R u63 Z3233 63),Z4689⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4930 u76 76),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u26 Z1304 26),(R Z6114 u88 88),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7511 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3551⟩,⟨⟨(R u65 Z440 65),Z5115,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1513 26),Z6412,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u63 Z2826 63),(R Z7681 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3813⟩,⟨⟨(R Z697 u46 46),Z5436,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R (R u36 (R Z1840 u4 4) 36) u44 44),(R Z6668 u118 118),(R (R u36 (R Z1840 u4 4) 36) u44 44),(R (R u36 (R Z1840 u4 4) 36) u44 44)⟩,(R u127 Z3057 127),Z4188⟩,⟨⟨(R Z965 u81 81),(R Z5728 u112 112),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2135,Z7117,Z2135,Z2135⟩,(R u127 Z3258 127),(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4987 u76 76) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1389,Z6234,Z1389,Z1389⟩,⟨(R u113 Z2530 113),(R Z7551 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3614⟩,⟨⟨Z481,(R Z5145 u56 56),Z481,Z481⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6464,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2912,(R Z7732 u118 118),Z2912,Z2912⟩,Z3868⟩,⟨⟨(R u15 Z737 15),(R Z5484 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1957 102),(R Z6896 u44 44),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3110,Z4464⟩,⟨⟨(R u86 Z1052 86),Z5752,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2176,(R Z7155 u116 116),Z2176,Z2176⟩,(R u127 Z3297 127),Z4806⟩⟩,⟨⟨⟨(R u86 Z287 86),(R (R Z5009 u56 56) u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u26 Z1407 26),Z6292,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7604,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3668⟩,⟨⟨(R Z562 u76 76),(R Z5190 u56 56),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1656 u88 88),(R Z6524 u116 116),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2977,(R (R Z7788 u44 44) u116 116),Z2977,Z2977⟩,(R Z4036 u112 112)⟩,⟨⟨(R u79 Z757 79),Z5601,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2025,(R (R Z7028 u44 44) u116 116),Z2025,Z2025⟩,(R u127 Z3163 127),Z4548⟩,⟨⟨Z1155,(R Z5859 u112 112),Z1155,Z1155⟩,⟨Z2236,Z7355,Z2236,Z2236⟩,Z3378,(R Z4855 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4908 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6068,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u110 Z2380 110),(R Z7489 u88 88),(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3467⟩,⟨⟨Z369,(R (R Z5054 u56 56) u76 76),Z369,Z369⟩,⟨Z1490,(R Z6362 u88 88),Z1490,Z1490⟩,⟨(R u49 Z2719 49),(R Z7655 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3762⟩,⟨⟨(R u79 Z660 79),Z5296,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1791,Z6604,Z1791,Z1791⟩,Z3018,(R Z4119 u76 76)⟩,⟨⟨(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R Z5659 u112 112),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90)⟩,⟨Z2104,(R Z7094 u88 88),Z2104,Z2104⟩,(R u63 Z3239 63),(R Z4716 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4953 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1311 26),Z6126,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7524 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3569⟩,⟨⟨(R u65 Z449 65),Z5121,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1530,(R Z6438 u116 116),Z1530,Z1530⟩,⟨(R u127 Z2841 127),Z7688,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3830⟩,⟨⟨Z709,Z5442,Z709,Z709⟩,⟨Z1886,(R (R Z6682 u44 44) u118 118),Z1886,Z1886⟩,Z3071,Z4328⟩,⟨⟨Z975,(R Z5735 u56 56),Z975,Z975⟩,⟨Z2146,Z7121,Z2146,Z2146⟩,(R u127 Z3263 127),(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4991 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1394,Z6248,Z1394,Z1394⟩,⟨(R u113 Z2535 113),(R (R Z7565 u88 88) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3619⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z5168 u112 112),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6484 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2940 113),(R Z7751 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3878⟩,⟨⟨(R u79 Z744 79),(R Z5490 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z6971,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,(R Z3119 u116 116),Z4488⟩,⟨⟨(R u86 Z1059 86),(R (R Z5832 u56 56) u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u110 Z2180 110),(R (R Z7165 u44 44) u118 118),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3318,Z4827⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5031 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1411,Z6304,Z1411,Z1411⟩,⟨(R u49 Z2598 49),(R Z7631 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3684⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z5219 u56 56),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6540,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u26 Z2981 26),(R (R Z7809 u44 44) u116 116),(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R Z4052 u76 76)⟩,⟨⟨(R u15 Z761 15),Z5606,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2030,Z7057,Z2030,Z2030⟩,Z3188,Z4632⟩,⟨⟨(R Z1180 u88 88),(R (R Z5869 u56 56) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,(R Z7391 u44 44),Z2241,Z2241⟩,Z3397,(R Z4879 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4914 u76 76),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u26 Z1289 26),(R Z6084 u44 44),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u110 (R u102 Z2391 102) 110),(R Z7501 u88 88),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,Z3517⟩,⟨⟨(R u68 Z392 68),Z5071,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1497,(R Z6380 u88 88),Z1497,Z1497⟩,⟨(R u113 Z2745 113),Z7667,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3773⟩,⟨⟨Z682,(R (R Z5307 u56 56) u112 112),Z682,Z682⟩,⟨(R Z1813 u100 100),(R Z6618 u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u63 Z3025 63),Z4144⟩,⟨⟨Z937,(R Z5683 u112 112),Z937,Z937⟩,⟨Z2112,Z7108,Z2112,Z2112⟩,(R u127 Z3250 127),Z4732⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u100 100),(R Z4959 u76 76),(R (R u68 (R Z190 u66 66) 68) u100 100),(R (R u68 (R Z190 u66 66) 68) u100 100)⟩,⟨Z1349,Z6144,Z1349,Z1349⟩,⟨(R Z2478 u46 46),(R (R Z7529 u88 88) u118 118),(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3578⟩,⟨⟨Z459,Z5126,Z459,Z459⟩,⟨(R u86 Z1540 86),Z6447,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u127 Z2850 127),Z7696,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3848⟩,⟨⟨(R u110 Z716 110),Z5452,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u102 Z1900 102),(R (R Z6702 u116 116) u118 118),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z3094 u44 44),Z4364⟩,⟨⟨(R u82 Z998 82),Z5741,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2165,Z7128,Z2165,Z2165⟩,(R u63 Z3268 63),Z4760⟩⟩,⟨⟨⟨Z258,(R (R Z4998 u76 76) u112 112),Z258,Z258⟩,⟨Z1399,Z6260,Z1399,Z1399⟩,⟨(R u49 Z2542 49),(R Z7573 u44 44),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3635⟩,⟨⟨(R u15 Z519 15),(R Z5175 u56 56),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1624,Z6492,Z1624,Z1624⟩,⟨(R u113 Z2952 113),(R (R Z7760 u44 44) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3882⟩,⟨⟨(R u79 Z748 79),(R Z5495 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1989,(R Z6977 u44 44),Z1989,Z1989⟩,(R u63 Z3125 63),Z4508⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),(R Z5836 u56 56),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2189,(R (R Z7317 u88 88) u116 116),Z2189,Z2189⟩,Z3322,Z4837⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5037 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1427,Z6320,Z1427,Z1427⟩,⟨(R u113 Z2634 113),Z7636,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3716⟩,⟨⟨(R u15 Z619 15),(R Z5243 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6560 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2994,(R Z7831 u116 116),Z2994,Z2994⟩,(R Z4076 u76 76)⟩,⟨⟨(R u15 Z765 15),(R Z5634 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z2048 36),Z7071,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R Z3203 u46 46),(R Z4657 u112 112)⟩,⟨⟨Z1199,(R Z5942 u116 116),Z1199,Z1199⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z7411,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3434,(R Z4886 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4898 u56 56) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1235,Z6044,Z1235,Z1235⟩,⟨(R Z2319 u46 46),Z7433,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3454⟩,⟨⟨(R u79 Z340 79),(R (R Z5043 u76 76) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6340 u116 116),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u36 Z2661 36),Z7643,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3737⟩,⟨⟨(R u79 Z646 79),Z5256,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1737 u38 38),Z6572,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z3008,(R (R Z7847 u44 44) u116 116),Z3008,Z3008⟩,(R Z4096 u76 76)⟩,⟨⟨(R u79 Z787 79),(R Z5643 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z7084 u88 88),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R u110 Z3222 110),(R Z4680 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4920 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1298 26),Z6100,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2401,(R (R Z7507 u44 44) u88 88),Z2401,Z2401⟩,Z3545⟩,⟨⟨(R u1 Z426 1),(R Z5099 u56 56),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1507 26),Z6404,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7677,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3795⟩,⟨⟨(R Z694 u46 46),Z5312,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u36 Z1821 36),(R Z6654 u44 44),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u127 Z3050 127),(R Z4176 u112 112)⟩,⟨⟨Z949,(R Z5705 u56 56),Z949,Z949⟩,⟨Z2131,(R Z7113 u44 44),Z2131,Z2131⟩,(R u127 Z3255 127),(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4979 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1371,(R Z6164 u118 118),Z1371,Z1371⟩,⟨(R u113 Z2526 113),(R Z7538 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3595⟩,⟨⟨(R u26 Z475 26),Z5140,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6456,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7715 u116 116),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,Z3863⟩,⟨⟨(R u15 Z731 15),Z5462,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1951 102),(R Z6712 u118 118),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3101,Z4448⟩,⟨⟨(R Z1046 u22 22),(R Z5749 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u110 Z2173 110),Z7138,(R u110 Z2173 110),(R u110 Z2173 110)⟩,(R u127 Z3292 127),(R Z4781 u56 56)⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),(R Z5005 u76 76),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1404,(R Z6284 u116 116),Z1404,Z1404⟩,⟨(R u49 Z2549 49),Z7590,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3654⟩,⟨⟨(R u79 Z555 79),(R (R Z5187 u56 56) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1653 u88 88),(R Z6514 u44 44),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2961,(R Z7771 u44 44),Z2961,Z2961⟩,(R Z3976 u76 76)⟩,⟨⟨(R u79 Z753 79),(R Z5506 u56 56),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2009,(R Z6996 u44 44),Z2009,Z2009⟩,(R u127 Z3151 127),Z4536⟩,⟨⟨Z1130,(R Z5851 u56 56),Z1130,Z1130⟩,⟨Z2219,(R Z7338 u44 44),Z2219,Z2219⟩,Z3372,Z4848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4902 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1277,Z6056,Z1277,Z1277⟩,⟨Z2340,(R Z7482 u44 44),Z2340,Z2340⟩,Z3462⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5051 u56 56) u76 76) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1470,(R Z6354 u88 88),Z1470,Z1470⟩,⟨(R u49 Z2706 49),(R Z7649 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3759⟩,⟨⟨(R u79 Z657 79),(R Z5289 u56 56),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1771 36),(R Z6592 u116 116),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R Z3015 u90 90),(R (R Z4112 u56 56) u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5650 u56 56),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2095,(R Z7089 u88 88),Z2095,Z2095⟩,(R u63 Z3234 63),Z4704⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4934 u56 56) u76 76),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u26 Z1307 26),Z6118,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7512 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3563⟩,⟨⟨(R u65 Z441 65),Z5116,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1516,Z6416,Z1516,Z1516⟩,⟨(R u127 Z2834 127),(R (R Z7685 u116 116) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3816⟩,⟨⟨Z703,(R Z5439 u112 112),Z703,Z703⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),Z6672,(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,(R u127 Z3061 127),Z4204⟩,⟨⟨(R Z966 u81 81),(R Z5729 u56 56),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2136,Z7118,Z2136,Z2136⟩,(R u127 Z3259 127),(R (R Z4747 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4988 u56 56) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1390,Z6242,Z1390,Z1390⟩,⟨(R u113 Z2531 113),(R Z7556 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3615⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u90 90),Z5146,(R (R (R Z506 u66 66) u76 76) u90 90),(R (R (R Z506 u66 66) u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6472,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2920 49),(R Z7736 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3873⟩,⟨⟨(R u15 Z741 15),(R Z5485 u56 56),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z6949 u88 88),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,Z3113,Z4468⟩,⟨⟨(R u86 Z1053 86),(R Z5819 u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2177,Z7157,Z2177,Z2177⟩,(R u127 Z3299 127),(R Z4809 u112 112)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z5010 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1408 26),Z6298,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7615 u116 116),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3680⟩,⟨⟨(R Z586 u4 4),(R Z5191 u56 56),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R Z1657 u88 88),Z6530,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u26 Z2978 26),(R (R Z7789 u44 44) u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R Z4040 u56 56)⟩,⟨⟨Z758,Z5602,Z758,Z758⟩,⟨Z2027,(R Z7035 u116 116),Z2027,Z2027⟩,(R u127 Z3165 127),Z4552⟩,⟨⟨(R Z1176 u88 88),Z5862,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2237,(R Z7357 u44 44),Z2237,Z2237⟩,Z3380,(R Z4856 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4909 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6072,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u110 Z2381 110),(R Z7494 u88 88),(R u110 Z2381 110),(R u110 Z2381 110)⟩,Z3498⟩,⟨⟨(R Z375 u4 4),(R (R Z5055 u56 56) u76 76),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1492,(R Z6366 u88 88),Z1492,Z1492⟩,⟨(R u113 Z2738 113),(R Z7657 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3763⟩,⟨⟨Z669,Z5297,Z669,Z669⟩,⟨Z1808,Z6608,Z1808,Z1808⟩,(R u63 Z3019 63),(R Z4120 u76 76)⟩,⟨⟨Z917,(R Z5660 u56 56),Z917,Z917⟩,⟨Z2107,Z7095,Z2107,Z2107⟩,(R u63 Z3247 63),(R Z4720 u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4954 u76 76),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u26 (R Z1314 u18 18) 26),Z6130,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R (R Z2475 u44 44) u46 46),(R Z7525 u88 88),(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,Z3572⟩,⟨⟨(R u65 Z450 65),(R Z5123 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1534 86),(R Z6440 u116 116),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 Z2846 127),Z7690,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3842⟩,⟨⟨(R u110 Z710 110),Z5447,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1894 u38 38),(R (R Z6684 u44 44) u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3086,(R Z4355 u112 112)⟩,⟨⟨Z977,Z5736,Z977,Z977⟩,⟨Z2156,(R Z7125 u116 116),Z2156,Z2156⟩,Z3264,Z4755⟩⟩,⟨⟨⟨Z244,(R Z4994 u76 76),Z244,Z244⟩,⟨(R u26 Z1395 26),Z6250,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2537 113),(R (R Z7566 u88 88) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3620⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u90 90),(R Z5169 u56 56),(R (R (R Z511 u66 66) u76 76) u90 90),(R (R (R Z511 u66 66) u76 76) u90 90)⟩,⟨Z1606,(R Z6486 u118 118),Z1606,Z1606⟩,⟨(R u113 Z2943 113),(R Z7752 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3879⟩,⟨⟨(R u79 Z745 79),(R Z5491 u56 56),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z6972,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,(R Z3121 u116 116),Z4496⟩,⟨⟨Z1063,(R Z5833 u112 112),Z1063,Z1063⟩,⟨(R u110 Z2181 110),(R Z7166 u44 44),(R u110 Z2181 110),(R u110 Z2181 110)⟩,Z3319,(R Z4834 u112 112)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z5032 u76 76) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1413,Z6308,Z1413,Z1413⟩,⟨(R u49 Z2610 49),(R Z7632 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3686⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z5220,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6548,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u26 Z2984 26),(R Z7811 u44 44),(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R Z4056 u76 76)⟩,⟨⟨(R u15 Z762 15),Z5607,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z2035 36),(R Z7063 u44 44),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3195,(R Z4636 u112 112)⟩,⟨⟨Z1187,(R (R Z5870 u56 56) u112 112),Z1187,Z1187⟩,⟨Z2271,(R Z7396 u116 116),Z2271,Z2271⟩,Z3420,(R Z4880 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4915 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z1291 26),(R Z6090 u116 116),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u110 (R u102 Z2392 102) 110),(R Z7502 u88 88),(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,Z3519⟩,⟨⟨(R u68 Z397 68),Z5091,(R u68 Z397 68),(R u68 Z397 68)⟩,⟨Z1499,(R (R Z6382 u44 44) u88 88),Z1499,Z1499⟩,⟨(R Z2750 u118 118),(R Z7668 u44 44),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3774⟩,⟨⟨Z685,(R Z5308 u112 112),Z685,Z685⟩,⟨(R Z1814 u100 100),(R Z6620 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 Z3035 63),Z4148⟩,⟨⟨Z939,(R Z5694 u112 112),Z939,Z939⟩,⟨Z2113,Z7109,Z2113,Z2113⟩,(R u127 Z3251 127),(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100),(R (R Z4962 u76 76) u112 112),(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100)⟩,⟨Z1350,(R Z6150 u44 44),Z1350,Z1350⟩,⟨(R Z2479 u44 44),(R Z7530 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3579⟩,⟨⟨(R u26 Z462 26),Z5127,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u86 Z1541 86),Z6448,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u127 Z2852 127),Z7698,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3854⟩,⟨⟨(R u110 Z717 110),Z5453,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u102 Z1901 102),(R (R Z6704 u116 116) u118 118),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R Z3095 u44 44),Z4368⟩,⟨⟨(R u82 (R u68 Z999 68) 82),Z5742,(R u82 (R u68 Z999 68) 82),(R u82 (R u68 Z999 68) 82)⟩,⟨Z2166,Z7130,Z2166,Z2166⟩,(R u63 Z3270 63),(R Z4764 u112 112)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4999 u56 56) u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1400,Z6262,Z1400,Z1400⟩,⟨(R u49 Z2543 49),(R Z7575 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3637⟩,⟨⟨(R u15 Z524 15),(R Z5179 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1629,Z6494,Z1629,Z1629⟩,⟨(R u113 Z2953 113),(R (R Z7761 u44 44) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3883⟩,⟨⟨(R u79 Z749 79),(R Z5499 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1990,(R Z6979 u116 116),Z1990,Z1990⟩,(R u63 Z3127 63),Z4512⟩,⟨⟨(R u86 Z1110 86),Z5837,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2203,(R Z7319 u88 88),Z2203,Z2203⟩,Z3325,Z4838⟩⟩,⟨⟨⟨(R u79 Z328 79),(R (R Z5038 u76 76) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1429,Z6328,Z1429,Z1429⟩,⟨(R u113 Z2635 113),(R Z7638 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3719⟩,⟨⟨(R u15 Z621 15),(R Z5244 u56 56),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6562 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2997,(R (R Z7834 u44 44) u116 116),Z2997,Z2997⟩,(R Z4077 u76 76)⟩,⟨⟨(R u15 Z766 15),(R Z5635 u56 56),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z2059 102),(R Z7077 u44 44),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u110 Z3209 110),(R Z4660 u112 112)⟩,⟨⟨(R Z1203 u22 22),Z6030,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z7422,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3437,(R Z4890 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4899 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z1236 26),(R Z6048 u88 88),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u110 Z2326 110),Z7446,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3456⟩,⟨⟨(R u79 Z341 79),(R (R Z5044 u56 56) u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6348,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u36 Z2667 36),Z7645,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3741⟩,⟨⟨(R u79 Z647 79),Z5261,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1762 u66 66) u100 100),Z6576,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z3012,(R (R Z7848 u44 44) u118 118),Z3012,Z3012⟩,(R Z4100 u76 76)⟩,⟨⟨(R u79 Z792 79),(R (R Z5647 u56 56) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2084,(R Z7085 u88 88),Z2084,Z2084⟩,(R Z3225 u118 118),(R Z4681 u56 56)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4924 u76 76),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u26 Z1300 26),Z6106,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7509 u88 88) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3546⟩,⟨⟨(R u65 Z434 65),Z5100,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1510,Z6408,Z1510,Z1510⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z7679 u44 44) u116 116),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3800⟩,⟨⟨(R Z695 u46 46),Z5431,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u36 Z1824 36),(R Z6656 u44 44),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u127 Z3051 127),(R Z4180 u56 56)⟩,⟨⟨Z950,(R Z5706 u56 56),Z950,Z950⟩,⟨Z2133,(R Z7115 u116 116),Z2133,Z2133⟩,(R u127 Z3256 127),(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4980 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1381,Z6166,Z1381,Z1381⟩,⟨(R u113 Z2527 113),(R (R Z7547 u44 44) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3596⟩,⟨⟨(R u26 Z476 26),Z5142,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6458,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7724 u44 44) u116 116),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3864⟩,⟨⟨(R u15 Z734 15),Z5463,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z6887 u88 88),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,Z3107,(R Z4456 u112 112)⟩,⟨⟨(R Z1048 u22 22),(R Z5750 u56 56),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u110 Z2174 110),(R Z7142 u116 116),(R u110 Z2174 110),(R u110 Z2174 110)⟩,(R u127 Z3294 127),Z4782⟩⟩,⟨⟨⟨(R u86 Z276 86),(R Z5006 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u26 Z1405 26),(R Z6286 u118 118),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R Z2567 u18 18),Z7596,(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3656⟩,⟨⟨(R u79 Z556 79),(R Z5188 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1654 u88 88),(R Z6516 u44 44),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2965,(R Z7777 u44 44),Z2965,Z2965⟩,Z3980⟩,⟨⟨(R u79 Z754 79),(R Z5507 u56 56),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2015,(R Z7004 u44 44),Z2015,Z2015⟩,(R u127 Z3152 127),(R Z4540 u112 112)⟩,⟨⟨Z1135,(R (R Z5857 u56 56) u112 112),Z1135,Z1135⟩,⟨Z2224,(R Z7340 u116 116),Z2224,Z2224⟩,Z3373,Z4851⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4903,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1280,Z6060,Z1280,Z1280⟩,⟨Z2347,(R Z7487 u116 116),Z2347,Z2347⟩,Z3463⟩,⟨⟨Z353,(R (R Z5052 u76 76) u112 112),Z353,Z353⟩,⟨Z1471,(R Z6358 u88 88),Z1471,Z1471⟩,⟨(R u49 Z2707 49),Z7651,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3760⟩,⟨⟨(R u79 Z658 79),Z5290,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1772 36),(R Z6596 u118 118),(R u36 Z1772 36),(R u36 Z1772 36)⟩,(R Z3016 u90 90),(R Z4116 u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5651 u56 56),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2096,(R (R Z7090 u44 44) u88 88),Z2096,Z2096⟩,(R u63 Z3235 63),Z4705⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4935 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 (R Z1309 u18 18) 26),Z6122,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7517 u44 44) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3564⟩,⟨⟨(R u65 Z446 65),Z5119,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1519 26),Z6420,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u127 Z2837 127),(R Z7686 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3817⟩,⟨⟨(R u110 Z704 110),(R Z5440 u56 56),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1871,(R (R Z6678 u44 44) u116 116),Z1871,Z1871⟩,(R u127 Z3062 127),(R Z4244 u56 56)⟩,⟨⟨(R Z967 u81 81),Z5730,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2144,Z7119,Z2144,Z2144⟩,(R u127 Z3260 127),(R (R Z4748 u56 56) u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4989 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1392,Z6244,Z1392,Z1392⟩,⟨(R u113 Z2532 113),(R (R (R Z7558 u44 44) u88 88) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3616⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z5147,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6474 u44 44),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2921 49),Z7740,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3874⟩,⟨⟨(R u79 Z742 79),Z5486,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u110 (R u102 Z1961 102) 110),(R (R Z6954 u44 44) u88 88),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,Z3116,Z4472⟩,⟨⟨(R u86 Z1057 86),(R Z5824 u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2178,(R Z7158 u44 44),Z2178,Z2178⟩,(R Z3316 u112 112),(R Z4810 u56 56)⟩⟩,⟨⟨⟨(R u102 (R u86 Z289 86) 102),(R Z5011 u76 76),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u26 Z1409 26),Z6300,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2594,Z7617,Z2594,Z2594⟩,Z3682⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z5192,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1659,Z6532,Z1659,Z1659⟩,⟨Z2979,(R Z7795 u116 116),Z2979,Z2979⟩,Z4044⟩,⟨⟨(R u15 Z759 15),(R Z5604 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2028,(R Z7036 u118 118),Z2028,Z2028⟩,(R u127 Z3166 127),Z4624⟩,⟨⟨(R Z1177 u88 88),(R (R Z5863 u56 56) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2238,(R Z7378 u44 44),Z2238,Z2238⟩,Z3394,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4910 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6080,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u110 (R u102 Z2382 102) 110),(R (R Z7498 u88 88) u116 116),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,Z3500⟩,⟨⟨(R Z378 u4 4),(R Z5056 u76 76),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1495,(R Z6368 u88 88),Z1495,Z1495⟩,⟨(R u113 Z2739 113),Z7659,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3764⟩,⟨⟨Z671,(R Z5300 u56 56),Z671,Z671⟩,⟨Z1809,(R Z6610 u44 44),Z1809,Z1809⟩,(R u63 Z3023 63),Z4132⟩,⟨⟨Z922,Z5661,Z922,Z922⟩,⟨Z2108,Z7096,Z2108,Z2108⟩,(R u127 Z3248 127),(R Z4724 u56 56)⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u76 76),(R Z4955 u76 76),(R (R u68 (R Z188 u66 66) 68) u76 76),(R (R u68 (R Z188 u66 66) 68) u76 76)⟩,⟨Z1341,Z6132,Z1341,Z1341⟩,⟨(R (R Z2476 u44 44) u46 46),(R (R Z7526 u44 44) u88 88),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3574⟩,⟨⟨(R u65 Z452 65),(R Z5124 u56 56),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1535 86),(R Z6444 u118 118),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 Z2847 127),(R Z7692 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3845⟩,⟨⟨(R u110 Z713 110),(R Z5450 u112 112),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1896 u38 38),(R Z6686 u44 44),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3089,(R Z4356 u112 112)⟩,⟨⟨Z979,(R Z5739 u112 112),Z979,Z979⟩,⟨(R u110 Z2163 110),(R Z7126 u118 118),(R u110 Z2163 110),(R u110 Z2163 110)⟩,(R u63 Z3265 63),Z4756⟩⟩,⟨⟨⟨Z247,(R Z4995 u76 76),Z247,Z247⟩,⟨(R u26 Z1397 26),Z6254,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7567,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3632⟩,⟨⟨Z512,Z5170,Z512,Z512⟩,⟨Z1617,(R Z6488 u118 118),Z1617,Z1617⟩,⟨(R u113 Z2946 113),Z7753,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3880⟩,⟨⟨(R u79 Z746 79),Z5492,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u102 Z1973 102) u118 118),Z6973,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,(R Z3122 u116 116),(R Z4500 u112 112)⟩,⟨⟨(R Z1075 u81 81),(R Z5834 u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2182,(R Z7171 u116 116),Z2182,Z2182⟩,Z3320,(R Z4835 u56 56)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z5033 u56 56) u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1414,Z6310,Z1414,Z1414⟩,⟨(R u113 Z2632 113),Z7633,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3688⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z5236,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6552 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2986,(R (R Z7824 u44 44) u116 116),Z2986,Z2986⟩,(R Z4064 u76 76)⟩,⟨⟨(R u15 Z763 15),(R Z5628 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z2037 36),(R Z7065 u116 116),(R u36 Z2037 36),(R u36 Z2037 36)⟩,Z3199,(R Z4640 u56 56)⟩,⟨⟨Z1188,(R Z5871 u112 112),Z1188,Z1188⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z7397 u118 118),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3432,Z4881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4917 u76 76) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1292 26),(R Z6092 u116 116),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u110 Z2393 110),(R Z7503 u88 88),(R u110 Z2393 110),(R u110 Z2393 110)⟩,Z3524⟩,⟨⟨(R Z403 u88 88),Z5094,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1500,(R (R Z6390 u88 88) u116 116),Z1500,Z1500⟩,⟨(R (R Z2775 u22 22) u56 56),(R Z7670 u116 116),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,Z3778⟩,⟨⟨Z688,(R Z5309 u112 112),Z688,Z688⟩,⟨(R Z1815 u100 100),Z6628,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u63 Z3037 63),Z4160⟩,⟨⟨Z940,(R (R Z5702 u56 56) u112 112),Z940,Z940⟩,⟨Z2121,Z7110,Z2121,Z2121⟩,(R u127 Z3252 127),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100),(R (R Z4963 u56 56) u76 76),(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100)⟩,⟨Z1362,(R Z6158 u116 116),Z1362,Z1362⟩,⟨(R u49 Z2510 49),(R Z7532 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3589⟩,⟨⟨(R u26 Z471 26),(R Z5135 u56 56),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1542,Z6450,Z1542,Z1542⟩,⟨Z2855,(R Z7700 u44 44),Z2855,Z2855⟩,Z3858⟩,⟨⟨Z718,Z5457,Z718,Z718⟩,⟨(R u102 Z1906 102),(R Z6706 u116 116),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R Z3096 u44 44),Z4424⟩,⟨⟨(R u68 Z1004 68),(R Z5744 u56 56),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u110 Z2168 110),(R Z7132 u44 44),(R u110 Z2168 110),(R u110 Z2168 110)⟩,(R u63 Z3271 63),(R Z4765 u56 56)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z5000 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1401,Z6264,Z1401,Z1401⟩,⟨(R u49 Z2544 49),(R Z7576 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3639⟩,⟨⟨(R u15 Z531 15),Z5181,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1630,Z6496,Z1630,Z1630⟩,⟨(R u113 Z2955 113),(R Z7762 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3885⟩,⟨⟨(R u79 Z750 79),(R (R Z5503 u56 56) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2001,Z6981,Z2001,Z2001⟩,(R u63 Z3128 63),Z4524⟩,⟨⟨(R u86 (R u82 Z1119 82) 86),(R Z5840 u56 56),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2204,Z7320,Z2204,Z2204⟩,Z3326,(R Z4845 u112 112)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R Z5039 u56 56) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1438,(R Z6330 u44 44),Z1438,Z1438⟩,⟨(R u113 Z2636 113),(R Z7640 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3721⟩,⟨⟨(R u15 Z622 15),Z5245,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6564 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3002,(R (R Z7835 u44 44) u118 118),Z3002,Z3002⟩,(R Z4079 u76 76)⟩,⟨⟨(R u15 Z767 15),Z5636,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z2060 102),Z7081,(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3210,(R Z4661 u56 56)⟩,⟨⟨(R (R Z1204 u22 22) u56 56),Z6032,(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2295,Z7427,Z2295,Z2295⟩,Z3439,(R Z4891 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4900 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1273,Z6052,Z1273,Z1273⟩,⟨(R u110 Z2328 110),(R Z7448 u44 44),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3458⟩,⟨⟨(R u79 Z343 79),(R (R Z5047 u76 76) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1452,(R Z6350 u88 88),Z1452,Z1452⟩,⟨(R Z2669 u56 56),Z7646,(R Z2669 u56 56),(R Z2669 u56 56)⟩,Z3756⟩,⟨⟨(R u79 Z648 79),(R Z5265 u56 56),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,Z6580,Z1765,Z1765⟩,⟨(R Z3013 u90 90),(R (R Z7852 u116 116) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4104 u76 76)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5648 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2089,(R Z7086 u88 88),Z2089,Z2089⟩,(R u63 Z3232 63),(R Z4684 u56 56)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4926 u76 76),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u26 Z1301 26),Z6110,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7510 u88 88) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3550⟩,⟨⟨(R u65 Z437 65),Z5101,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1512 26),Z6410,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2806,(R (R Z7680 u44 44) u118 118),Z2806,Z2806⟩,Z3810⟩,⟨⟨(R Z696 u46 46),Z5432,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u36 Z1830 36),(R Z6664 u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u127 Z3056 127),Z4184⟩,⟨⟨Z951,Z5725,Z951,Z951⟩,⟨Z2134,(R Z7116 u118 118),Z2134,Z2134⟩,(R u127 Z3257 127),(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4984 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1388,Z6168,Z1388,Z1388⟩,⟨(R u113 Z2528 113),(R (R Z7549 u88 88) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3613⟩,⟨⟨(R u26 Z478 26),(R Z5144 u112 112),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6460,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z7726 u44 44),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,Z3866⟩,⟨⟨(R u15 Z735 15),Z5481,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z6889,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,Z3109,(R Z4460 u56 56)⟩,⟨⟨(R u86 Z1051 86),(R Z5751 u56 56),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u110 Z2175 110),Z7144,(R u110 Z2175 110),(R u110 Z2175 110)⟩,(R u127 Z3295 127),Z4802⟩⟩,⟨⟨⟨(R u86 Z281 86),(R (R Z5008 u76 76) u112 112),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u26 Z1406 26),Z6290,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2575 113),Z7598,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3661⟩,⟨⟨(R u79 Z557 79),(R Z5189 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1655,(R Z6522 u116 116),Z1655,Z1655⟩,⟨(R u26 Z2969 26),Z7781,(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z4008⟩,⟨⟨(R u79 Z755 79),Z5508,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2024,(R Z7017 u44 44),Z2024,Z2024⟩,(R u127 Z3154 127),(R Z4544 u56 56)⟩,⟨⟨Z1136,(R Z5858 u112 112),Z1136,Z1136⟩,⟨Z2230,Z7342,Z2230,Z2230⟩,Z3375,Z4853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4906 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6064,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u110 (R u102 Z2379 102) 110),(R Z7488 u118 118),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,Z3465⟩,⟨⟨Z356,(R (R Z5053 u76 76) u112 112),Z356,Z356⟩,⟨Z1479,(R Z6360 u88 88),Z1479,Z1479⟩,⟨(R u49 Z2717 49),Z7653,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3761⟩,⟨⟨(R u79 Z659 79),(R Z5295 u56 56),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1783,Z6600,Z1783,Z1783⟩,(R Z3017 u90 90),(R Z4117 u76 76)⟩,⟨⟨(R u86 (R u82 Z903 82) 86),Z5652,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2102,(R (R Z7092 u88 88) u116 116),Z2102,Z2102⟩,(R u63 Z3237 63),(R (R Z4712 u56 56) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4936 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 (R Z1310 u18 18) 26),Z6124,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7522 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3566⟩,⟨⟨(R u65 Z447 65),Z5120,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u86 Z1528 86),(R Z6430 u44 44),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u127 Z2840 127),(R Z7687 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3823⟩,⟨⟨(R u110 Z707 110),Z5441,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1885,(R (R Z6680 u44 44) u116 116),Z1885,Z1885⟩,(R u127 Z3063 127),Z4325⟩,⟨⟨Z970,Z5731,Z970,Z970⟩,⟨Z2145,Z7120,Z2145,Z2145⟩,(R u127 Z3261 127),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4990 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1393,Z6246,Z1393,Z1393⟩,⟨(R u113 Z2534 113),(R (R Z7560 u44 44) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3618⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),Z5166,(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6476 u44 44),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2932 49),(R Z7749 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩,⟨⟨(R u79 Z743 79),Z5488,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1963 102),Z6970,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R Z3118 u116 116),Z4484⟩,⟨⟨(R u86 Z1058 86),(R Z5825 u56 56),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u110 Z2179 110),(R (R Z7164 u44 44) u116 116),(R u110 Z2179 110),(R u110 Z2179 110)⟩,Z3317,Z4812⟩⟩,⟨⟨⟨(R u102 (R u86 Z293 86) 102),(R Z5029 u76 76),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 Z1410 26),Z6302,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2597 49),(R (R Z7624 u44 44) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3683⟩,⟨⟨(R Z588 u44 44),Z5215,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6536,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u26 Z2980 26),(R Z7796 u118 118),(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z4048⟩,⟨⟨(R u15 Z760 15),(R Z5605 u56 56),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2029,(R Z7054 u88 88),Z2029,Z2029⟩,Z3177,Z4628⟩,⟨⟨(R Z1179 u88 88),(R Z5864 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2240,(R (R Z7389 u44 44) u116 116),Z2240,Z2240⟩,Z3395,Z4858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4913 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1287 u81 81),(R Z6082 u44 44),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z7500 u88 88),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,Z3506⟩,⟨⟨(R u68 Z386 68),(R Z5070 u56 56),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1496,(R Z6372 u88 88),Z1496,Z1496⟩,⟨(R u113 Z2743 113),(R Z7662 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3765⟩,⟨⟨Z679,(R Z5304 u56 56),Z679,Z679⟩,⟨(R Z1812 u100 100),(R Z6612 u44 44),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u63 Z3024 63),Z4140⟩,⟨⟨Z936,Z5662,Z936,Z936⟩,⟨Z2110,Z7107,Z2110,Z2110⟩,(R u127 Z3249 127),(R Z4728 u56 56)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100),(R Z4958 u76 76),(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100)⟩,⟨Z1343,Z6136,Z1343,Z1343⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R Z7528 u88 88) u116 116),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,Z3575⟩,⟨⟨Z455,Z5125,Z455,Z455⟩,⟨Z1536,Z6445,Z1536,Z1536⟩,⟨(R u127 Z2849 127),(R Z7694 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3847⟩,⟨⟨(R u110 Z715 110),(R Z5451 u56 56),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u102 Z1899 102),(R Z6688 u44 44),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z3092 u44 44),(R Z4360 u56 56)⟩,⟨⟨Z988,(R Z5740 u56 56),Z988,Z988⟩,⟨Z2164,Z7127,Z2164,Z2164⟩,(R u63 Z3267 63),Z4757⟩⟩,⟨⟨⟨Z249,(R Z4997 u76 76),Z249,Z249⟩,⟨(R u26 Z1398 26),Z6256,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2541,Z7568,Z2541,Z2541⟩,Z3633⟩,⟨⟨(R u15 Z518 15),Z5171,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1623,Z6490,Z1623,Z1623⟩,⟨(R u113 Z2947 113),(R Z7754 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3881⟩,⟨⟨(R u79 Z747 79),Z5493,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,Z6975,Z1977,Z1977⟩,(R Z3123 u116 116),(R Z4504 u56 56)⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),(R Z5835 u56 56),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2186,(R Z7309 u88 88),Z2186,Z2186⟩,Z3321,Z4836⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z5035 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1425,Z6312,Z1425,Z1425⟩,⟨(R u113 Z2633 113),Z7634,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3697⟩,⟨⟨Z618,Z5240,Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6558 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2992,(R (R Z7825 u44 44) u118 118),Z2992,Z2992⟩,(R Z4072 u76 76)⟩,⟨⟨(R u15 Z764 15),(R Z5629 u56 56),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2039,Z7067,Z2039,Z2039⟩,(R Z3200 u46 46),Z4648⟩,⟨⟨Z1190,(R Z5872 u56 56),Z1190,Z1190⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z7406 u44 44) u88 88),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3433,Z4882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4918 u56 56) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1294 26),(R Z6096 u118 118),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u110 (R u102 Z2394 102) 110),(R Z7505 u88 88),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,Z3525⟩,⟨⟨(R u1 Z414 1),Z5095,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1501 26),(R Z6400 u88 88),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z7672,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3793⟩,⟨⟨Z692,(R Z5310 u56 56),Z692,Z692⟩,⟨Z1817,Z6632,Z1817,Z1817⟩,(R u127 Z3045 127),Z4168⟩,⟨⟨Z941,(R Z5703 u112 112),Z941,Z941⟩,⟨Z2125,Z7111,Z2125,Z2125⟩,(R u127 Z3253 127),(R Z4738 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4964 u76 76),Z194,Z194⟩,⟨Z1364,(R Z6160 u116 116),Z1364,Z1364⟩,⟨(R u49 Z2524 49),(R (R Z7534 u44 44) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3591⟩,⟨⟨Z472,Z5136,Z472,Z472⟩,⟨(R u86 Z1546 86),Z6452,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z7702 u116 116),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,Z3860⟩,⟨⟨(R u15 Z726 15),(R Z5460 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1907 102),(R Z6708 u116 116),(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R Z3097 u44 44),Z4428⟩,⟨⟨(R u82 (R u68 Z1010 68) 82),(R (R Z5747 u56 56) u112 112),(R u82 (R u68 Z1010 68) 82),(R u82 (R u68 Z1010 68) 82)⟩,⟨(R u110 Z2169 110),(R Z7134 u116 116),(R u110 Z2169 110),(R u110 Z2169 110)⟩,(R u63 Z3274 63),Z4766⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z5001 u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1402,(R Z6276 u44 44),Z1402,Z1402⟩,⟨(R u49 Z2546 49),Z7577,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3641⟩,⟨⟨(R u79 Z550 79),Z5185,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1631,Z6500,Z1631,Z1631⟩,⟨(R u113 Z2956 113),(R Z7767 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3886⟩,⟨⟨(R u79 Z751 79),(R Z5504 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2002,Z6991,Z2002,Z2002⟩,(R u63 Z3136 63),Z4528⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5843 u112 112),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R Z2214 u44 44),Z7331,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3327,(R Z4846 u56 56)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z5040 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6332 u44 44),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2645 u116 116),(R Z7641 u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3733⟩,⟨⟨(R u15 Z634 15),(R Z5254 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,Z6566,Z1712,Z1712⟩,⟨Z3003,(R Z7836 u44 44),Z3003,Z3003⟩,(R Z4080 u76 76)⟩,⟨⟨(R u15 Z768 15),(R Z5639 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2066,(R Z7082 u88 88),Z2066,Z2066⟩,(R u110 Z3213 110),(R Z4664 u56 56)⟩,⟨⟨(R (R Z1205 u22 22) u56 56),Z6038,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2313,(R Z7429 u44 44),Z2313,Z2313⟩,Z3451,Z4893⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20610 ok20610)
