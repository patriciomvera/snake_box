import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s37115 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 801722100888141844) (lf 57349)) (node (lf 417827) (lf 981880382318559248) (lf 8560280143281303289912) (lf 417827)) (node (lf 1630405) (lf 1116988373153185838) (lf 1630405) (lf 1630405)) (node (lf 13577380161132323209264) (lf 105015306240048) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 22541666230281) (lf 3244397) (lf 828753594659684388) (lf 22541666230281)) (node (lf 10994520702000933650442) (lf 981877083783626776) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 117112149942421) (lf 116561118085184) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440393833) (lf 945866978798223434) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1812111379) (lf 117660831105048) (lf 1062970465587003428) (lf 1812111379)) (node (lf 16308920467) (lf 756690506821730332) (lf 16308920467) (lf 16308920467)) (node (lf 16980353181) (lf 630578720997998600) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606910172) (lf 747672308961034248) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6107389979) (lf 117660831105100) (lf 1044942872669356080) (lf 6107389979)) (node (lf 855786745484361882) (lf 8043618178033072422952) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16577781959) (lf 860285395295158292) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 8707854069482969071624) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204359) (lf 3293515) (lf 81367887380500) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 105558351282192) (lf 1044946171204288572) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 9298276001523035996206) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577880275) (lf 882810542271004722) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722763) (lf 3342709) (lf 107756703318052) (lf 9597722763)) (node (lf 1392780) (lf 864791188308672536) (lf 1392780) (lf 1392780)) (node (lf 103367511432038389123694614) (lf 1116998268758130752) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410315284712) (lf 1062970465587003455) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161436819) (lf 107212853608476) (lf 882796790993616934) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 7084387479601361141788) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942115) (lf 882780300131205128) (lf 942115) (lf 942115)) (node (lf 2023663) (lf 909801896485978120) (lf 2023663) (lf 2023663))) (node (node (lf 33537050976269) (lf 117660831318102) (lf 1098993765584617520) (lf 33537050976269)) (node (lf 516151) (lf 92366493548584) (lf 516151) (lf 516151)) (node (lf 15638257833) (lf 1098983322371915796) (lf 15638257833) (lf 15638257833)) (node (lf 3473695) (lf 909804095509135372) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 7231952420594004721684) (lf 2483200005)) (node (lf 26940786663461) (lf 138546787237904) (lf 8707908145663846449220) (lf 26940786663461)) (node (lf 59928551661581) (lf 1116992771199713334) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712114419) (lf 1062954527768805432) (lf 16712114419) (lf 16712114419))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 101159096746020) (lf 9887797105876965343236)) (node (lf 131403384938639) (lf 105558351282200) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794139) (lf 1135024762163740748) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 7453115184498247565320) (lf 16980599003) (lf 16980599003))) (node (node (lf 14295474325) (lf 981891932828155950) (lf 9002893906963499352106) (lf 14295474325)) (node (lf 9076653869361651826838) (lf 1116978477548535836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929278100447367282850) (lf 666609717040283660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105537) (lf 828737102253850632) (lf 2105537) (lf 2105537))) (node (node (lf 8117288054694580748428) (lf 14227275792) (lf 9002893911361545863218) (lf 8117288054694580748428)) (node (lf 140750441922720) (lf 981877085260431400) (lf 140750441922720) (lf 140750441922720)) (node (lf 16846250187) (lf 115455096930340) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 1098955282677366796) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3277149) (lf 8560172037099036901396) (lf 4765048839)) (node (lf 31339370061833) (lf 837755296490422296) (lf 8707908158857985982556) (lf 31339370061833)) (node (lf 133605092925651) (lf 1116994970222952506) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147507) (lf 1062957277017636932) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745222791) (lf 13087146000) (lf 134148203708452) (lf 11745222791)) (node (lf 11215908654132681310224) (lf 14227996696) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1126020317460381850) (lf 1117010369560117334) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 114852675792889672658419804) (lf 747672307484622856) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 963870385950048390) (lf 1116999922454822970) (lf 990893079265738800) (lf 963870385950048390)) (node (lf 106115288719529) (lf 7084333443002902364200) (lf 106115288719529) (lf 106115288719529)) (node (lf 15906676933) (lf 945860934504169484) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 7453367386077380771848) (lf 3293449) (lf 3293449))) (node (node (lf 1237135) (lf 783718697226534928) (lf 909828284765143096) (lf 1237135)) (node (lf 11953940561512599404548) (lf 837765195719196718) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584211023) (lf 891817740720455718) (lf 7584211023) (lf 7584211023)) (node (lf 3473719) (lf 8117450174931155845132) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548869) (lf 3260741) (lf 909808493555646484) (lf 548869)) (node (lf 1315073083908046852) (lf 864791188308672528) (lf 9003074058645175894072) (lf 1315073083908046852)) (node (lf 15637995657) (lf 981880382318821422) (lf 15637995657) (lf 15637995657)) (node (lf 8255348851) (lf 107764957872176) (lf 8255348851) (lf 8255348851))) (node (node (lf 9740061028098481635332) (lf 3375473) (lf 990883183660941348) (lf 9740061028098481635332)) (node (lf 12550791339) (lf 819750793317302296) (lf 12550791339) (lf 12550791339)) (node (lf 134705007206549) (lf 1116998268757852224) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131065) (lf 1062960575552520266) (lf 8121131065) (lf 8121131065))) (node (node (lf 5570224147) (lf 138551552344088) (lf 1099008059235991588) (lf 5570224147)) (node (lf 16443138197) (lf 7084333436405832597532) (lf 16443138197) (lf 16443138197)) (node (lf 778319) (lf 74773166325768) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 8560036922513145774088) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 138551552344140) (lf 945864778902454320) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 864783492532666408) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1908841) (lf 882810540257738772) (lf 1908841) (lf 1908841)) (node (lf 3473689) (lf 666609713080860684) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1597579) (lf 3490125) (lf 945837291111579668) (lf 1597579)) (node (lf 100616656707719) (lf 105560632983568) (lf 1044956066809086012) (lf 100616656707719)) (node (lf 128657491845314) (lf 9150422830154240180278) (lf 128657491845314) (lf 128657491845314)) (node (lf 16309182643) (lf 909832140035276850) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476787339) (lf 3473785) (lf 120952453464100) (lf 11476787339)) (node (lf 15839084684) (lf 100063074762776) (lf 15839084684) (lf 15839084684)) (node (lf 135254360342726) (lf 117653516173388) (lf 135254360342726) (lf 135254360342726)) (node (lf 1153058410315186360) (lf 1062977062656868447) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15944596496389) (lf 92364077555752) (lf 8560172046994641551398) (lf 15944596496389)) (node (lf 93696104730988573316399126) (lf 9150422815860589019164) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990885) (lf 909801897895477256) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 1062924286098276360) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 1117012567442522202) (lf 1062977062656868400) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 981877083783938088) (lf 1564855) (lf 1564855)) (node (lf 16712016041) (lf 12818186276) (lf 16712016041) (lf 16712016041)) (node (lf 3195173) (lf 1062926485121433612) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3227993) (lf 8707691946493453205524) (lf 10000343173)) (node (lf 31339370061863) (lf 136353669906448) (lf 8707773038774536716358) (lf 31339370061863)) (node (lf 61028197556295) (lf 1116992771199991862) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028069) (lf 108858027065404) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85771370446980) (lf 3506559) (lf 945857082320945188) (lf 85771370446980)) (node (lf 1071961176664227982) (lf 1116998268757737496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104576584825608357357895706) (lf 138546787516492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 8707493781512778776584) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677910035) (lf 1116999921649516590) (lf 97860561813552) (lf 1677910035)) (node (lf 35737953558553) (lf 981870486714171420) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047258181) (lf 747674510333100044) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 7748461248061741924360) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489035404) (lf 136347495104528) (lf 8560181060790966075442) (lf 990879889489035404)) (node (lf 581699) (lf 1134999473396514856) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 127550328922148) (lf 1941613) (lf 1941613)) (node (lf 3522863) (lf 7453313345080875483148) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 8707754996888236507156) (lf 13355786375)) (node (lf 101716168335497) (lf 116558701756440) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410953375891) (lf 1117009268303659066) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 909835989198389318) (lf 7986667575) (lf 7986667575))) (node (node (lf 26939175854089) (lf 107212852920344) (lf 990899676335603748) (lf 26939175854089)) (node (lf 32439284424723) (lf 136347495825432) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725718605853) (lf 1135026967092887642) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852565098911132447113276) (lf 828737101985251336) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31337759285257) (lf 107215269232704) (lf 107756703416368) (lf 31337759285257)) (node (lf 16711622825) (lf 783718701655769128) (lf 16711622825) (lf 16711622825)) (node (lf 7449944167) (lf 1044940126306500620) (lf 7449944167) (lf 7449944167)) (node (lf 3293453) (lf 8707745983091911983112) (lf 3293453) (lf 3293453))) (node (node (lf 2214830105) (lf 116559507161104) (lf 1062950674377441336) (lf 2214830105)) (node (lf 1026937276495052932) (lf 864786791201767470) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911023) (lf 1044940128051331110) (lf 16040911023) (lf 16040911023)) (node (lf 3391803) (lf 8560181039900245147660) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 1098959680723779604) (lf 286739)) (node (lf 1315106069256880132) (lf 1116992771199516688) (lf 990899676335603772) (lf 1315106069256880132)) (node (lf 1908873) (lf 116559910404142) (lf 1908873) (lf 1908873)) (node (lf 7986896947) (lf 115461539381296) (lf 7986896947) (lf 7986896947))) (node (node (lf 11342520453) (lf 3482023) (lf 801734195516096548) (lf 11342520453)) (node (lf 15772115115) (lf 95662746484760) (lf 15772115115) (lf 15772115115)) (node (lf 1098999269653364884) (lf 116561118363712) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113643749955258445950943288) (lf 1044950575089516626) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10134659219) (lf 878307490923020316) (lf 909818389160394790) (lf 10134659219)) (node (lf 134152768077972) (lf 7895990175650529263644) (lf 134152768077972) (lf 134152768077972)) (node (lf 17181671584) (lf 105012487651336) (lf 17181671584) (lf 17181671584)) (node (lf 115457138689183988937637950) (lf 8117333079141820743688) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 136352529055822) (lf 1098987168514752560) (lf 12550627467)) (node (lf 68723839311901) (lf 8043645199630836695080) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605860044900) (lf 909832138022010900) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391773) (lf 7453151215494289850380) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3457359) (lf 1098959680723877908) (lf 1089541)) (node (lf 127005875364007) (lf 14227701776) (lf 8560181070686570725444) (lf 127005875364007)) (node (lf 51132458688581) (lf 8043645207327418089526) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727597867109) (lf 1098983324385181746) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13624500363) (lf 3219847) (lf 97860561813540) (lf 13624500363)) (node (lf 26941189349391) (lf 102259682131992) (lf 26941189349391) (lf 26941189349391)) (node (lf 1108003719927611542) (lf 138546787237964) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389615723) (lf 1099008059235991647) (lf 8389615723) (lf 8389615723))) (node (node (lf 1243006692703223812) (lf 864786796906020910) (lf 8707908129171172032550) (lf 1243006692703223812)) (node (lf 101717107859607) (lf 8043645193033766928412) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990887) (lf 1044909887320481800) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 7231925392399170682888) (lf 8658034801) (lf 8658034801))) (node (node (lf 86322065875085) (lf 85763786211344) (lf 7231952437086679138354) (lf 86322065875085)) (node (lf 96716463925156082222497824) (lf 963886879764824104) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315742763) (lf 12818284580) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 828739301008605196) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 945837291111677972) (lf 13221666949)) (node (lf 57728185999399) (lf 1135024762163740688) (lf 8560235117180634153034) (lf 57728185999399)) (node (lf 63228026216531) (lf 954868686601584698) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114405) (lf 909834883244310596) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154255887) (lf 95668450738192) (lf 1098979471933243428) (lf 3154255887)) (node (lf 62125695688745) (lf 117653516156952) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510733439131) (lf 14227996750) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 6789068426640514777096) (lf 2072701) (lf 2072701))) (node (node (lf 5838659603) (lf 107214598144054) (lf 1044932977064558640) (lf 5838659603)) (node (lf 66524279136281) (lf 981901277469032476) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693605) (lf 860288693293219852) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 9002839845076273135624) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 837755296490422288) (lf 8117513246216660074546) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 954863188238057518) (lf 1630403) (lf 1630403)) (node (lf 68727060930637) (lf 134148203995172) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195187) (lf 882782497342455820) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 8707773011286746021908) (lf 13355901063)) (node (lf 101166412513416) (lf 1134992876326060056) (lf 101166412513416) (lf 101166412513416)) (node (lf 8043744303020015894674) (lf 9298276008120105762874) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 990900776048754758) (lf 16712130743) (lf 16712130743))) (node (node (lf 82208726765350394861289480) (lf 107215269134360) (lf 1044943972181000228) (lf 82208726765350394861289480)) (node (lf 11289668611578869858322) (lf 6715371533333206204444) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1567320846287716380) (lf 1117012562409291866) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139105067180253) (lf 909801896485879816) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214797321) (lf 963877535526600768) (lf 120952453562416) (lf 2214797321)) (node (lf 33539064487979) (lf 819747496258879528) (lf 33539064487979) (lf 33539064487979)) (node (lf 7449927751) (lf 1098983321835044876) (lf 7449927751) (lf 7449927751)) (node (lf 3440913) (lf 8117477194329896861704) (lf 3440913) (lf 3440913))) (node (node (lf 4362346521) (lf 1116985074618007568) (lf 8117450199120411656248) (lf 4362346521)) (node (lf 12027736550504854511682) (lf 864786793483468846) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 70926084186217) (lf 860285396771553322) (lf 70926084186217) (lf 70926084186217)) (node (lf 3326269) (lf 8560235083095773691916) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 6567806583544469602324) (lf 1204357)) (node (lf 56628540203047) (lf 963872580610506768) (lf 909835981346619452) (lf 56628540203047)) (node (lf 43435877294091) (lf 981880383795314734) (lf 43435877294091) (lf 43435877294091)) (node (lf 16577896691) (lf 134153237332016) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885787659) (lf 3195253) (lf 1098971775351734308) (lf 2885787659)) (node (lf 129204361715851) (lf 95665028186136) (lf 129204361715851) (lf 129204361715851)) (node (lf 1761367) (lf 9298122889031309770816) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 1098993765584724050) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013723795) (lf 107212853329948) (lf 1098969576328527910) (lf 12013723795)) (node (lf 31339772796967) (lf 7084369465202851627036) (lf 31339772796967) (lf 31339772796967)) (node (lf 827459) (lf 860288693024784392) (lf 827459) (lf 827459)) (node (lf 2105535) (lf 828737101985349640) (lf 2105535) (lf 2105535))) (node (node (lf 1286173) (lf 14228676720) (lf 1062960569982206000) (lf 1286173)) (node (lf 1423205656265465884) (lf 92364211847208) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 13282196226605860044840) (lf 990873288258060308) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3522845) (lf 828739301008506892) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3195219) (lf 7748434233061047418900) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 136347495530512) (lf 8707773037675025088580) (lf 8486285992611741450374)) (node (lf 51132458688525) (lf 116560446980150) (lf 51132458688525) (lf 51132458688525)) (node (lf 1675407238955417700) (lf 891813887665029176) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 42332338626571) (lf 3473789) (lf 945853783786012708) (lf 42332338626571)) (node (lf 91277957943850287122137102) (lf 102262098051096) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 189124053745688) (lf 136353669906508) (lf 189124053745688) (lf 189124053745688)) (node (lf 8255332411) (lf 6789032397843495747592) (lf 8255332411) (lf 8255332411))) (node (node (lf 117108525670547) (lf 107214061273134) (lf 1098971775351783466) (lf 117108525670547)) (node (lf 135801968418967) (lf 85767142080540) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925315) (lf 1062924286098661384) (lf 1925315) (lf 1925315)) (node (lf 2105597) (lf 8117369107938839773192) (lf 2105597) (lf 2105597))) (node (node (lf 121506840682645) (lf 102258473893904) (lf 7748515314347014651954) (lf 121506840682645)) (node (lf 96718788228421268019740704) (lf 1135023665605214248) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906726091) (lf 108858027065380) (lf 15906726091) (lf 15906726091)) (node (lf 3326247) (lf 909804095509233676) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543577607) (lf 3490139) (lf 7305793440084505690132) (lf 1543577607)) (node (lf 57727649128485) (lf 1135043453861691408) (lf 9003056054142271029322) (lf 57727649128485)) (node (lf 12470512451469747699730) (lf 9298023806540972556346) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549845) (lf 990899676537126980) (lf 16980549845) (lf 16980549845))) (node (node (lf 3154239495) (lf 13086851088) (lf 115454224334884) (lf 3154239495)) (node (lf 35737416572945) (lf 138546787221528) (lf 35737416572945) (lf 35737416572945)) (node (lf 1126020867820241098) (lf 1135026961187029070) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 68727329366109) (lf 8117233999950018412552) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 1135014320695902262) (lf 882806686598234160) (lf 14429642899)) (node (lf 66524279021593) (lf 1116978477548830748) (lf 66524279021593) (lf 66524279021593)) (node (lf 15906709733) (lf 891817738975625228) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 990866690986704904) (lf 3178761) (lf 3178761))) (node (node (lf 1564833) (lf 963856087935844368) (lf 9003001997752602951730) (lf 1564833)) (node (lf 1459221259950268482) (lf 7084387489496965791790) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16980484331) (lf 860288695038050342) (lf 16980484331) (lf 16980484331)) (node (lf 3326259) (lf 1098955282677465100) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13745036271623) (lf 3260777) (lf 8707908119275567382548) (lf 13745036271623)) (node (lf 1044936279962468488) (lf 864783491727163416) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510330785989) (lf 981890277923455040) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781943) (lf 1062958376529264710) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035244966473436872712) (lf 13086851096) (lf 1062960569982205988) (lf 10035244966473436872712)) (node (lf 12282388627) (lf 756690504540028956) (lf 12282388627) (lf 12282388627)) (node (lf 121510733455517) (lf 12818571300) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664527069) (lf 1062924286098178056) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959660571) (lf 1135012667535679552) (lf 891820483057057840) (lf 3959660571)) (node (lf 94902964506261946789871642) (lf 7084387486198430908456) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15638257863) (lf 860278798225293332) (lf 15638257863) (lf 15638257863)) (node (lf 3391763) (lf 8117513223126915891208) (lf 3391763) (lf 3391763))) (node (node (lf 1581217) (lf 864786790262095888) (lf 8707755016679445807160) (lf 1581217)) (node (lf 98531217821735768159698950) (lf 116559910109230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13577380161132323242088) (lf 891817740988891178) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3440961) (lf 9003056020057410568204) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 828743699055018004) (lf 90117)) (node (lf 1368227) (lf 95665028186128) (lf 8707854095871248138296) (lf 1368227)) (node (lf 13356277897) (lf 1135002771931103278) (lf 13356277897) (lf 13356277897)) (node (lf 13577380161132188991536) (lf 105015708942384) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 79790579942186610048679940) (lf 3260781) (lf 91263491948580) (lf 79790579942186610048679940)) (node (lf 10994736881380318601250) (lf 92366493253656) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 134704470319253) (lf 963875879145553984) (lf 134704470319253) (lf 134704470319253)) (node (lf 8658034805) (lf 990902975072010314) (lf 8658034805) (lf 8658034805))) (node (node (lf 3422724115) (lf 119859854393368) (lf 1098999263142838308) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 9150341751067296202780) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1135028616763703452) (lf 860268901815189512) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1139548161054703836) (lf 7231871349203642138632) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85232590957988797898440714) (lf 119859854393420) (lf 1062957271447273520) (lf 85232590957988797898440714)) (node (lf 1126004372998078634) (lf 837761897184313384) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16577781927) (lf 801722103908155412) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 8707908112678497615880) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597575) (lf 3391821) (lf 882786895388868628) (lf 1597575)) (node (lf 100617059377319) (lf 116561117970448) (lf 1062960569982206012) (lf 100617059377319)) (node (lf 99740291179273090748661770) (lf 7084387493895012302902) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577880243) (lf 882803389875388466) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403029131) (lf 3252619) (lf 108856349163556) (lf 10403029131)) (node (lf 1933482) (lf 100060658843672) (lf 1933482) (lf 1933482)) (node (lf 135804116164807) (lf 1135012667536048192) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360888) (lf 1062970465587028060) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7748434236364146507923) (lf 1116999920441557020) (lf 1044926379994873894) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 837755297698627612) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 106994141370981130044981282) (lf 891817738707189768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 945830694041813000) (lf 2023615) (lf 2023615))) (node (node (lf 51129237020685) (lf 1117010368419266646) (lf 1044956066809086000) (lf 51129237020685)) (node (lf 516143) (lf 1116985074618302504) (lf 516143) (lf 516143)) (node (lf 16712016101) (lf 105014500835364) (lf 16712016101) (lf 16712016101)) (node (lf 3490079) (lf 945832893064970252) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3539287) (lf 7305739396888977145876) (lf 4630683653)) (node (lf 31338833174565) (lf 117661971955728) (lf 9003056050843736145988) (lf 31338833174565)) (node (lf 59929625468941) (lf 116560447275062) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104664576213) (lf 1098983324787834936) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9887797112474035109892) (lf 3408255) (lf 882806686598234148) (lf 9887797112474035109892)) (node (lf 855780147877691534) (lf 116561117970456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133398278219) (lf 119854284357708) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 7748263089678137262088) (lf 16980598971) (lf 16980598971))) (node (node (lf 14295408773) (lf 95668451278894) (lf 8560181056392919564330) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 1134992876326453276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 105012755988492) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 7231952413996934955016) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489084564) (lf 117653515730960) (lf 7453376416366379712562) (lf 990879889489084564)) (node (lf 1153027620231119008) (lf 9150566937645734903848) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250155) (lf 120959097602084) (lf 16846250155) (lf 16846250155)) (node (lf 3359023) (lf 8560090967907697573900) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3293533) (lf 8707745989688981749780) (lf 9597689991)) (node (lf 57728186064937) (lf 864776894657298456) (lf 9003056064037875679324) (lf 57728186064937)) (node (lf 118211795902611) (lf 1135009369000869946) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147479) (lf 1062957271447494724) (lf 8121147479) (lf 8121147479))) (node (node (lf 95667109314694) (lf 136352529055760) (lf 891820483057057828) (lf 95667109314694)) (node (lf 11216124835161333678120) (lf 136353669906456) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1810525) (lf 1135024768069632086) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 765686706262540296) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13745439023113) (lf 1135014320964337722) (lf 1044936275599491120) (lf 13745439023113)) (node (lf 136901614297257) (lf 783718699239850024) (lf 136901614297257) (lf 136901614297257)) (node (lf 16443547845) (lf 990896930777956364) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 7748515291257270468616) (lf 3326217) (lf 3326217))) (node (node (lf 1564823) (lf 837761893560287248) (lf 945857082320977976) (lf 1564823)) (node (lf 15369674949) (lf 9150422825756193669166) (lf 15369674949) (lf 15369674949)) (node (lf 7584210991) (lf 909832139229970470) (lf 7584210991) (lf 7584210991)) (node (lf 3506487) (lf 8560172032700990390284) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 90119) (lf 3293509) (lf 945837291111481364) (lf 90119)) (node (lf 1315106069458231330) (lf 100060658843664) (lf 891820483057057852) (lf 1315106069458231330)) (node (lf 1908933) (lf 95665028448302) (lf 1908933) (lf 1908933)) (node (lf 7852679251) (lf 107758515421232) (lf 7852679251) (lf 7852679251))) (node (node (lf 9740061028098951421958) (lf 3408241) (lf 1044926379994693668) (lf 9740061028098951421958)) (node (lf 11745452171) (lf 837765192095219736) (lf 11745452171) (lf 11745452171)) (node (lf 134704470204565) (lf 1135012667535769664) (lf 134704470204565) (lf 134704470204565)) (node (lf 8658034793) (lf 1062960569982378058) (lf 8658034793) (lf 8658034793))) (node (node (lf 3422773267) (lf 756694358065217564) (lf 828753594659766310) (lf 3422773267)) (node (lf 16443187349) (lf 783712102170083356) (lf 16443187349) (lf 16443187349)) (node (lf 2105565) (lf 860278797419986952) (lf 2105565) (lf 2105565)) (node (lf 1007735) (lf 8707610875103090622472) (lf 1007735) (lf 1007735))) (node (node (lf 14698127515) (lf 14228676686) (lf 990900775847247920) (lf 14698127515)) (node (lf 35738222026781) (lf 864783492666884136) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642343) (lf 882786897200971796) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490073) (lf 666609713886167052) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3359055) (lf 990873288056373268) (lf 1335443)) (node (lf 127005875314855) (lf 1116998268757737488) (lf 1062970465587003452) (lf 127005875314855)) (node (lf 119860392116362) (lf 864791189114060854) (lf 119860392116362) (lf 119860392116362)) (node (lf 9224480056519836713138) (lf 945860937054306354) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624270987) (lf 3506553) (lf 127550328537124) (lf 13624270987)) (node (lf 1933452) (lf 1116992771199516696) (lf 1933452) (lf 1933452)) (node (lf 118211594469526) (lf 119852807864396) (lf 118211594469526) (lf 118211594469526)) (node (lf 1153058410180968632) (lf 1099005865245966440) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10182728842672787832836) (lf 116561320149032) (lf 9002893904764476096550) (lf 10182728842672787832836)) (node (lf 101717107957927) (lf 864776895462899740) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876163) (lf 945860934235734024) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 1098953083654111240) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127537679366701088780) (lf 1135026965952036954) (lf 1099005860212703280) (lf 85837127537679366701088780)) (node (lf 1564847) (lf 92366493564968) (lf 1564847) (lf 1564847)) (node (lf 1117020816129425576) (lf 105015306240036) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227941) (lf 1098955282677268492) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 882786895388966932) (lf 13221568645)) (node (lf 26940786663433) (lf 138552693194768) (lf 8560235114981610897478) (lf 26940786663433)) (node (lf 12322920488879339945998) (lf 9298276005921082507318) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104933028053) (lf 891820491177246788) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1171471) (lf 3539327) (lf 990893079265738788) (lf 1171471)) (node (lf 8781505959233624260750) (lf 1135012667535654936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825607806998102042) (lf 1135043453861691468) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846250171) (lf 666607514057605128) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 1135002774548742190) (lf 882803388063301680) (lf 3691192343)) (node (lf 66524816023607) (lf 85769423798300) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047258149) (lf 860280996711710732) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 8117396129536604045320) (lf 3227907) (lf 3227907))) (node (node (lf 270351) (lf 138546786795536) (lf 9002902918560800620594) (lf 270351)) (node (lf 614467) (lf 9298275998224501112872) (lf 614467) (lf 614467)) (node (lf 68727060930667) (lf 129755190755364) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211569) (lf 8117396131735627300876) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 9002902902068126203924) (lf 11208351879)) (node (lf 128105521160359) (lf 981870486713761816) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605092909203) (lf 1135023666813173818) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 909835982755938374) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143082815497) (lf 95668450738200) (lf 1044942872669356068) (lf 18143082815497)) (node (lf 63225878470707) (lf 138546787516440) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725718491165) (lf 136353669906544) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792886373586534460) (lf 74770817515528) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1677893641) (lf 107215269249088) (lf 108856349261872) (lf 1677893641)) (node (lf 136902151184553) (lf 9150368779262130241576) (lf 136902151184553) (lf 136902151184553)) (node (lf 7986815079) (lf 1044912086343999500) (lf 7986815079) (lf 7986815079)) (node (lf 3326221) (lf 9002893888271801679880) (lf 3326221) (lf 3326221))) (node (node (lf 2214830097) (lf 963862685005709328) (lf 1098979471933276216) (lf 2214830097)) (node (lf 1630279) (lf 954868685796278318) (lf 1630279) (lf 1630279)) (node (lf 131407344877742) (lf 1044926379995160614) (lf 131407344877742) (lf 131407344877742)) (node (lf 3506491) (lf 7748542315054057996300) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 747678905225494548) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 864793387331960848) (lf 1044942872669356092) (lf 1368103)) (node (lf 127556637982856) (lf 1117009267498352686) (lf 127556637982856) (lf 127556637982856)) (node (lf 8255332435) (lf 120959097602096) (lf 8255332435) (lf 8255332435))) (node (node (lf 92368171745412) (lf 3506545) (lf 93462515236900) (lf 92368171745412)) (node (lf 15771984011) (lf 116559909863448) (lf 15771984011) (lf 15771984011)) (node (lf 1098995421161226388) (lf 1117009268706312256) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775554793) (lf 1044950569250971730) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10403094675) (lf 85767007526940) (lf 990883183661023270) (lf 10403094675)) (node (lf 16376021140) (lf 783712104586002460) (lf 16376021140) (lf 16376021140)) (node (lf 843877) (lf 74773166424072) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 8560054936911655288840) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 138551552344142) (lf 945866977925742640) (lf 14698111115)) (node (lf 1423172670715281436) (lf 864783494948585512) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 108807751488355205487820840) (lf 909808494965243924) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440925) (lf 8559955859918876213260) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3490127) (lf 7231925398996240449556) (lf 872488965)) (node (lf 127005875298439) (lf 117653516156944) (lf 8707755023276515573828) (lf 127005875298439)) (node (lf 59928551710789) (lf 864791191529979958) (lf 59928551710789) (lf 59928551710789)) (node (lf 13724936103172250681444) (lf 882810542673657912) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 882803388063301668) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 116560715268120) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120885273) (lf 117661971955788) (lf 8120885273) (lf 8120885273)) (node (lf 8389615707) (lf 5460866824533992112136) (lf 8389615707) (lf 8389615707))) (node (node (lf 1243008891726479364) (lf 878307492130979886) (lf 828755793683021866) (lf 1243008891726479364)) (node (lf 135802102669479) (lf 864776897878818844) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892547) (lf 1044940126038065160) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 7305712368694143107080) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506572230805) (lf 92361661284368) (lf 882803388063383602) (lf 121506572230805)) (node (lf 96718788228421268288241712) (lf 981901278274338856) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7181262891) (lf 107764957872164) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 76969840869388) (lf 3162407) (lf 3162407)))) (node (node (node (lf 882786900221427845) (lf 3391835) (lf 990873288056471572) (lf 882786900221427845)) (node (lf 57727112241161) (lf 1117012562409111568) (lf 8707809069770579001418) (lf 57727112241161)) (node (lf 50033618214931) (lf 8043645209526441345082) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114389) (lf 945863686705791044) (lf 16712114389) (lf 16712114389))) (node (node (lf 5301739535) (lf 107214061027344) (lf 107756703416356) (lf 5301739535)) (node (lf 35737416622097) (lf 119852807847960) (lf 35737416622097) (lf 35737416622097)) (node (lf 138003542139083) (lf 136353669906510) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084845) (lf 666607515668217864) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3691175943) (lf 116561320263734) (lf 1062947375842476080) (lf 3691175943)) (node (lf 35737953443865) (lf 116558702444572) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852564549) (lf 828739303625916428) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 882780298319200264) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 864776894657298448) (lf 8560235103986494619698) (lf 1319067)) (node (lf 1663171) (lf 7896026214343152943150) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 860280998456541222) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227955) (lf 891789696731414540) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 8560235087493820203028) (lf 13356032135)) (node (lf 127555698237606) (lf 783718697226534936) (lf 127555698237606) (lf 127555698237606)) (node (lf 8929188018558074372242) (lf 105558351380544) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 1044943972181000255) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035172900632860393480) (lf 5100560408) (lf 1062958370958917668) (lf 10035172900632860393480)) (node (lf 11289920813158002606098) (lf 6862945485923151052828) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14832853205) (lf 9298276025712291807322) (lf 14832853205) (lf 14832853205)) (node (lf 141304224719085) (lf 945830694041714696) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3825410057) (lf 981891934036115520) (lf 127550328635440) (lf 3825410057)) (node (lf 67624059232307) (lf 954863187835404328) (lf 67624059232307) (lf 67624059232307)) (node (lf 6912794663) (lf 1098955282677751820) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 8560199052099731406856) (lf 3457297) (lf 3457297))) (node (node (lf 4362346513) (lf 1134999473395925008) (lf 8560172056890246201400) (lf 4362346513)) (node (lf 12027664488512300269574) (lf 9150449847353957941294) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129722695729) (lf 860288695306485802) (lf 62129722695729) (lf 62129722695729)) (node (lf 3350935) (lf 8560280119092047478796) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 7231889370199221420052) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 1116994970222805008) (lf 1044943972181000252) (lf 88858040197222780681601030)) (node (lf 58829979639883) (lf 9150566940944269787182) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846332147) (lf 134148203995184) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033271307) (lf 3228021) (lf 97859890708516) (lf 5033271307)) (node (lf 129205167022219) (lf 1116988373152940056) (lf 129205167022219) (lf 129205167022219)) (node (lf 5839151175) (lf 981890279399964736) (lf 5839151175) (lf 5839151175)) (node (lf 141303956283577) (lf 1044956066809086015) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161207443) (lf 116561320050716) (lf 7231925408891845099558) (lf 14161207443)) (node (lf 65424767508531) (lf 819740899189112860) (lf 65424767508531) (lf 65424767508531)) (node (lf 876647) (lf 828737104602660872) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 74770817613832) (lf 2056439) (lf 2056439))) (node (node (lf 33537051025429) (lf 136353670520952) (lf 1098989367538040880) (lf 33537051025429)) (node (lf 1564735) (lf 116559507456040) (lf 1564735) (lf 1564735)) (node (lf 13282196226605860028456) (lf 1044940126843371540) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359007) (lf 76969840771084) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3227987) (lf 8117369114535909539860) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 138546787221520) (lf 8560235113882099269700) (lf 8486322021408760414342)) (node (lf 59928551710733) (lf 100063074943030) (lf 59928551710733) (lf 59928551710733)) (node (lf 1675407239156768868) (lf 945860937456959544) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 15944059559941) (lf 3506557) (lf 990889780730806308) (lf 15944059559941)) (node (lf 96218744414351) (lf 1116994970222805016) (lf 96218744414351) (lf 96218744414351)) (node (lf 189124053745688) (lf 138552693194828) (lf 189124053745688) (lf 189124053745688)) (node (lf 8255135803) (lf 630578718649188360) (lf 8255135803) (lf 8255135803))) (node (node (lf 14295408787) (lf 107214061289518) (lf 7231925411090868355114) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 116558702149660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925283) (lf 1098983321566609416) (lf 1925283) (lf 1925283)) (node (lf 17249050817) (lf 8560090965708674318344) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506840682637) (lf 105557411430416) (lf 8117450195821876772914) (lf 121506840682637)) (node (lf 106115624272032) (lf 8043744278822639026216) (lf 106115624272032) (lf 106115624272032)) (node (lf 15906726059) (lf 111063492804644) (lf 15906726059) (lf 15906726059)) (node (lf 3162411) (lf 990868890009862156) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617319431) (lf 3539291) (lf 7453367392674450538516) (lf 2617319431)) (node (lf 31338833158153) (lf 756690501989793816) (lf 9003074068540780544074) (lf 31338833158153)) (node (lf 12470512453668770955282) (lf 116560715415610) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443547861) (lf 1044942872669356095) (lf 16443547861) (lf 16443547861))) (node (node (lf 5301723143) (lf 13086867472) (lf 120952453562404) (lf 5301723143)) (node (lf 62126769446953) (lf 14227718168) (lf 62126769446953) (lf 62126769446953)) (node (lf 990912328639266970) (lf 138546787516494) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 68727329366077) (lf 8559955857719852957704) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159239) (lf 878307492936286266) (lf 891813885987192880) (lf 12282159239)) (node (lf 12953526455) (lf 1134992876326748188) (lf 12953526455) (lf 12953526455)) (node (lf 16443580645) (lf 891789698409218060) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 1044909887320457224) (lf 3211529) (lf 3211529))) (node (node (lf 1269911) (lf 85769423388688) (lf 8707908135768241799218) (lf 1269911)) (node (lf 1459208065340948484) (lf 837765193303277614) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16980484325) (lf 105014501015590) (lf 16980484325) (lf 16980484325)) (node (lf 3359031) (lf 7305793435686459179020) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541129293831) (lf 3309929) (lf 9003056024455457079316) (lf 22541129293831)) (node (lf 127555698237576) (lf 92364077334552) (lf 127555698237576) (lf 127555698237576)) (node (lf 134705007206611) (lf 105560633081920) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577650871) (lf 1062958370959122502) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035244966473436856328) (lf 13086867480) (lf 1098989367538040868) (lf 10035244966473436856328)) (node (lf 16308953267) (lf 954855490448588828) (lf 16308953267) (lf 16308953267)) (node (lf 139103053766813) (lf 105014501302310) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 1098953083654012936) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107144219) (lf 1135014321366990912) (lf 909834881834975280) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 837761894768394280) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257831) (lf 860280997248581652) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 8560235080896750436360) (lf 3178773) (lf 3178773))) (node (node (lf 303139) (lf 95662612267024) (lf 8117477220718175928376) (lf 303139)) (node (lf 15503909063) (lf 963865983540887598) (lf 15503909063) (lf 15503909063)) (node (lf 111225898279995991999184944) (lf 891806191083634730) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3473729) (lf 747678904554389524) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 81367887282196) (lf 155653)) (node (lf 1400995) (lf 1116988373152940048) (lf 9003002001051137835064) (lf 1400995)) (node (lf 1908935) (lf 116559910125614) (lf 1908935) (lf 1908935)) (node (lf 1990771) (lf 12818284592) (lf 1990771) (lf 1990771))) (node (node (lf 9739988966106397196292) (lf 3342701) (lf 882796790993436708) (lf 9739988966106397196292)) (node (lf 10994736874783047434250) (lf 1116985074618007576) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134705007206597) (lf 981890277923471424) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131113) (lf 1044946177043005514) (lf 8121131113) (lf 8121131113))) (node (node (lf 5570207763) (lf 13087146008) (lf 1062977062656868388) (lf 5570207763)) (node (lf 12416606357) (lf 9297915703657241051164) (lf 12416606357) (lf 12416606357)) (node (lf 778331) (lf 666607518017028104) (lf 778331) (lf 778331)) (node (lf 1153060609204256988) (lf 7453232278088559411208) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10537361555) (lf 13087146060) (lf 1098986069003108400) (lf 10537361555)) (node (lf 1126004372998078618) (lf 9150422822457658785832) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15503777959) (lf 860288693830090772) (lf 15503777959) (lf 15503777959)) (node (lf 3408153) (lf 9003056017858387312648) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204363) (lf 3440973) (lf 891794094777827348) (lf 1204363)) (node (lf 96218610196615) (lf 963875879145439248) (lf 1098989367538040892) (lf 96218610196615)) (node (lf 99740291233316286277107722) (lf 837769591349788726) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846315731) (lf 891817741525762098) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476770955) (lf 3424633) (lf 111055640854564) (lf 11476770955)) (node (lf 15839084684) (lf 100060793061400) (lf 15839084684) (lf 15839084684)) (node (lf 118211661586583) (lf 9298276011418640646208) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284664) (lf 1098999263142862940) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1220629) (lf 1135014318951071772) (lf 1062940778772791334) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 954865386053386268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892581) (lf 891787499385962504) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 990866690986606600) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569877) (lf 1135024766928781398) (lf 1062970465587003440) (lf 51131384569877)) (node (lf 1581247) (lf 1134999473396219944) (lf 1581247) (lf 1581247)) (node (lf 136904835899561) (lf 91265840758820) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522847) (lf 990868890009763852) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3178841) (lf 8117396136133673811988) (lf 4630814725)) (node (lf 22542605918217) (lf 119860995244048) (lf 9003074065242245660740) (lf 22542605918217)) (node (lf 12249124504285601153036) (lf 1117009268035223606) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16980549875) (lf 107764957872188) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537246859) (lf 3441023) (lf 891813885987192868) (lf 10537246859)) (node (lf 1071961176664260774) (lf 981890277923356696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104575551798932480008470554) (lf 1117012562409111628) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315739) (lf 8117197971152999383048) (lf 16846315739) (lf 16846315739))) (node (node (lf 954848892909928580) (lf 107214061568046) (lf 8560280135584721895466) (lf 954848892909928580)) (node (lf 1515577) (lf 116558702166044) (lf 1515577) (lf 1515577)) (node (lf 7315726437) (lf 76972189581324) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 7305739390291907379208) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084556) (lf 119852807421968) (lf 7748524321546269409330) (lf 990879889489084556)) (node (lf 1597507) (lf 9298140890235679752232) (lf 1597507) (lf 1597507)) (node (lf 15772246187) (lf 120952655151140) (lf 15772246187) (lf 15772246187)) (node (lf 3440943) (lf 828739301277106188) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10134560903) (lf 3342685) (lf 9002893894868871446548) (lf 10134560903)) (node (lf 57727649128457) (lf 85767007469592) (lf 9003074078436385194076) (lf 57727649128457)) (node (lf 120410819158163) (lf 1135009369000886330) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147447) (lf 1098986074036666436) (lf 8121147447) (lf 8121147447))) (node (node (lf 9346855575561) (lf 138551552344080) (lf 909834881834975268) (lf 9346855575561)) (node (lf 11216124835161333628944) (lf 138552693194776) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 68725718605901) (lf 119860995424346) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658288700) (lf 74770012209160) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1677910037) (lf 105558217064483) (lf 1062950674377408560) (lf 1677910037)) (node (lf 12953526441) (lf 954858789788827688) (lf 12953526441) (lf 12953526441)) (node (lf 1099008067021611204) (lf 990868890211549196) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178765) (lf 8117450172732132589576) (lf 3178765) (lf 3178765))) (node (node (lf 855771900466610318) (lf 864783491727163408) (lf 990893079265771576) (lf 855771900466610318)) (node (lf 14295801989) (lf 9297996778346138517550) (lf 14295801989) (lf 14295801989)) (node (lf 7449731119) (lf 945860936248999974) (lf 7449731119) (lf 7449731119)) (node (lf 3522871) (lf 8707745985290935238668) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 1044916484390027284) (lf 155655)) (node (lf 10773348921001831055364) (lf 116560446799888) (lf 909834881834975292) (lf 10773348921001831055364)) (node (lf 1613961) (lf 1116988373153202222) (lf 1613961) (lf 1613961)) (node (lf 7852679219) (lf 108858027065392) (lf 7852679219) (lf 7852679219))) (node (node (lf 9740061028098951421956) (lf 3441009) (lf 1062940778772611108) (lf 9740061028098951421956)) (node (lf 15772016811) (lf 864786790262095896) (lf 15772016811) (lf 15772016811)) (node (lf 1098999269653364932) (lf 963886881375436864) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 70926621024313) (lf 1098989367538212938) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 5570453523) (lf 783715955829489692) (lf 91263492030502) (lf 5570453523)) (node (lf 12349489300) (lf 783712102304301084) (lf 12349489300) (lf 12349489300)) (node (lf 1810593) (lf 860280996443275272) (lf 1810593) (lf 1810593)) (node (lf 1007727) (lf 6789167505832317108232) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 117660831105102) (lf 1044943972181000240) (lf 12550627475)) (node (lf 68723839311931) (lf 954868685393625128) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642341) (lf 891817739512496148) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277083) (lf 6789068428839538032652) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3408207) (lf 1044916484390125588) (lf 1597587)) (node (lf 127004935774343) (lf 1135012667535654928) (lf 1062977062656868412) (lf 127004935774343)) (node (lf 128656485138570) (lf 864791189248278582) (lf 128656485138570) (lf 128656485138570)) (node (lf 2007157) (lf 1044940128856637490) (lf 2007157) (lf 2007157))) (node (node (lf 11476885643) (lf 3539321) (lf 129749620228132) (lf 11476885643)) (node (lf 1433647) (lf 1135007169977434136) (lf 1433647) (lf 1433647)) (node (lf 135254360342678) (lf 7516831820) (lf 135254360342678) (lf 135254360342678)) (node (lf 2056315) (lf 1099005860212703327) (lf 2056315) (lf 2056315))) (node (node (lf 10182728842672787832836) (lf 819750800632234030) (lf 8560199068592405823526) (lf 10182728842672787832836)) (node (lf 101717107957911) (lf 864776895597117468) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876131) (lf 945830694914506760) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 6789203534629336137736) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280084) (lf 136352529055856) (lf 1099008059235991600) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 1116985074618318888) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 105015708942372) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 8560036924712169029644) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3293529) (lf 891794094777925652) (lf 10000375941)) (node (lf 57727649128487) (lf 981902372551442448) (lf 8560280150977884684358) (lf 57727649128487)) (node (lf 12322920488879339913230) (lf 864793388137316410) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980582645) (lf 891820484734795844) (lf 16980582645) (lf 16980582645))) (node (node (lf 1140973579) (lf 13086425104) (lf 1044936275599491108) (lf 1140973579)) (node (lf 35737416622121) (lf 5235114008) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510733439179) (lf 117661971955790) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 666607514862911496) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 1135014320159031342) (lf 909824986230177840) (lf 5838675991)) (node (lf 31339772715033) (lf 1134992876326469660) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852630117) (lf 105012756086796) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 8560117987306438590472) (lf 3260675) (lf 3260675))) (node (node (lf 221199) (lf 756690501989793808) (lf 8560199075189475590194) (lf 221199)) (node (lf 680003) (lf 6863008546213539004462) (lf 680003) (lf 680003)) (node (lf 68726792478797) (lf 129749620613156) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244337) (lf 8560117989505461846028) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 8117477200926966628372) (lf 13355835527)) (node (lf 128104447402121) (lf 85769423388696) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605361344659) (lf 9150566947541339553850) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130791) (lf 945864786217418822) (lf 16712130791) (lf 16712130791))) (node (node (lf 26939175837705) (lf 107214597963800) (lf 1062957271447273508) (lf 26939175837705)) (node (lf 63225610002451) (lf 1135043453861691416) (lf 63225610002451) (lf 63225610002451)) (node (lf 1567320846287716428) (lf 138552693194864) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 139105067245805) (lf 882780298319003656) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3825410069) (lf 116561117995072) (lf 111055640952880) (lf 3825410069)) (node (lf 1116998273120780456) (lf 9297942731852075089960) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7047274567) (lf 1062954524816015372) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 8560181037701221892104) (lf 3375377) (lf 3375377))) (node (node (lf 4362346525) (lf 981877083783626768) (lf 7305793459875714990136) (lf 4362346525)) (node (lf 56630687948871) (lf 7896071250339426730030) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856946281) (lf 1062954526560845862) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178813) (lf 8117477196528920117260) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 7231871355800711905300) (lf 1106053)) (node (lf 30239724216359) (lf 102259682131984) (lf 1062957271447273532) (lf 30239724216359)) (node (lf 1663051) (lf 1135023666007867438) (lf 1663051) (lf 1663051)) (node (lf 8255332403) (lf 127556167467056) (lf 8255332403) (lf 8255332403))) (node (node (lf 1138699) (lf 3539313) (lf 882798990016725028) (lf 1138699)) (node (lf 102816082649227) (lf 963865983540641816) (lf 102816082649227) (lf 102816082649227)) (node (lf 9003002017000365523092) (lf 1135023667215827008) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554745) (lf 1062964968028889170) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013707411) (lf 85767007789084) (lf 1044926379994775590) (lf 12013707411)) (node (lf 16376070292) (lf 9150368772665060474908) (lf 16376070292) (lf 16376070292)) (node (lf 876645) (lf 860285394489851912) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 9002776794681489833992) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 117661972848726) (lf 990902974870536240) (lf 14698373275)) (node (lf 1423205656265465914) (lf 9150449844055423057960) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 13282160193960349040680) (lf 945860935041040404) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473693) (lf 8707529812508821061644) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3539279) (lf 7305712375291212873748) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 119852807847952) (lf 8117477227315245695044) (lf 6715398561535624495238)) (node (lf 42336231399437) (lf 9150449851752004452406) (lf 42336231399437) (lf 42336231399437)) (node (lf 1675407239156768882) (lf 882806688410271800) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1155085) (lf 3391869) (lf 891810587452260388) (lf 1155085)) (node (lf 61026049810471) (lf 963872580610506776) (lf 61026049810471) (lf 61026049810471)) (node (lf 23086432342) (lf 119860995244108) (lf 23086432342) (lf 23086432342)) (node (lf 8389615675) (lf 630578717038575624) (lf 8389615675) (lf 8389615675))) (node (node (lf 1243008891927830532) (lf 95662612267043) (lf 882798990016774186) (lf 1243008891927830532)) (node (lf 100617327796375) (lf 9150449837458353291292) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892515) (lf 1044909887320743944) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 7453286321284087955464) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572230797) (lf 95660598820880) (lf 7305793456577180106802) (lf 121506572230797)) (node (lf 96718788228421268288241696) (lf 116559507750952) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 107758515421220) (lf 16040960235) (lf 16040960235)) (node (lf 3211559) (lf 882782497342357516) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3440987) (lf 1044916484390223892) (lf 1105927)) (node (lf 31339370061861) (lf 136347495825424) (lf 8560280153176907939914) (lf 31339370061861)) (node (lf 12470512453668972421186) (lf 864793390553235514) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104664461525) (lf 945863680263340100) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3154239499) (lf 107214597963792) (lf 108856349261860) (lf 3154239499)) (node (lf 62126769446959) (lf 7516815384) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510733373595) (lf 138552693194830) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732019261) (lf 7231790284410349322248) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5838921751) (lf 107214598438966) (lf 1098976173398310960) (lf 5838921751)) (node (lf 66524816023593) (lf 1117009266290393116) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852564517) (lf 882810539720867852) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 891787497708158984) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 85767007469584) (lf 9002956961756329164850) (lf 1319063)) (node (lf 1728707) (lf 819750797209681966) (lf 1728707) (lf 1728707)) (node (lf 13429734148749317144652) (lf 105014500917286) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3277107) (lf 945832893065166860) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 8560280123490093989908) (lf 7305658333200028598407)) (node (lf 127554691580040) (lf 819747494782369816) (lf 127554691580040) (lf 127554691580040)) (node (lf 8929206032956583854226) (lf 116561118068800) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880247) (lf 1044943978019749958) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035244958226898321416) (lf 10939367448) (lf 990902974870536228) (lf 10035244958226898321416)) (node (lf 11289920815357025861650) (lf 7084306414808068325404) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16980353243) (lf 1135043453861691504) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719069) (lf 990866690986508296) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 84626873552489231146975240) (lf 107215269527616) (lf 129749620326448) (lf 84626873552489231146975240)) (node (lf 32439015923739) (lf 9150404808059149271080) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040927463) (lf 105013292859412) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 8707773004689676255240) (lf 3490065) (lf 3490065))) (node (node (lf 12953329821) (lf 819750793317302288) (lf 8707746009480191049784) (lf 12953329821)) (node (lf 12027736546106338197510) (lf 9298023799943902789678) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 70926084186161) (lf 882810541734133802) (lf 70926084186161) (lf 70926084186161)) (node (lf 3375425) (lf 8707854071681992327180) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 8560054943508725055508) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 1135009369000722448) (lf 945866977925742652) (lf 88859811120685952419553314)) (node (lf 50033081278475) (lf 1116988373153480750) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443662547) (lf 860288695843356722) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885902347) (lf 3277173) (lf 101158828245028) (lf 2885902347)) (node (lf 8633913991695749628042) (lf 1135002771930857496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7986667603) (lf 9150566950839874437184) (lf 7986667603) (lf 7986667603)) (node (lf 136905641238713) (lf 1044956072647655516) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013756563) (lf 963877533110681628) (lf 7231952430489609371686) (lf 12013756563)) (node (lf 30239992635415) (lf 954863187030097948) (lf 30239992635415) (lf 30239992635415)) (node (lf 942183) (lf 74773166522376) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 882780298319101960) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569883) (lf 138552693776508) (lf 990907372917112880) (lf 51131384569883)) (node (lf 532543) (lf 963862685006004264) (lf 532543) (lf 532543)) (node (lf 16712016103) (lf 1044916484390510612) (lf 16712016103) (lf 16712016103)) (node (lf 3408159) (lf 882782497342259212) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3277139) (lf 8560090972305744085012) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 117653516173328) (lf 8560280149878373056580) (lf 8486322024707295297670)) (node (lf 59929625468997) (lf 1116992771199696950) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104933028083) (lf 1044940129259290680) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 42333143965709) (lf 3539325) (lf 1044932977064558628) (lf 42333143965709)) (node (lf 131403384971431) (lf 1135009369000722456) (lf 131403384971431) (lf 131403384971431)) (node (lf 189124053745688) (lf 117655261069388) (lf 189124053745688) (lf 189124053745688)) (node (lf 16980599027) (lf 7231754255613330292744) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312389) (lf 116559910821934) (lf 882798990016872490) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 963856087936237596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990851) (lf 1098953083654496264) (lf 1990851) (lf 1990851)) (node (lf 2105593) (lf 8707664918298619166728) (lf 2105593) (lf 2105593))) (node (node (lf 121506572181645) (lf 5100470288) (lf 8560172053591711318066) (lf 121506572181645)) (node (lf 140750441922744) (lf 963862686750916648) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040943819) (lf 111057050353700) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 1044912086343614476) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764803079) (lf 3178845) (lf 7748515297854340235284) (lf 4764803079)) (node (lf 57728185999397) (lf 783712100156669976) (lf 8560280157574954451026) (lf 57728185999397)) (node (lf 102158438020456222074355730) (lf 981886979388571706) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298276040563618513108) (lf 1044942878508122180) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5301985295) (lf 14228676624) (lf 127550328635428) (lf 5301985295)) (node (lf 62125695639569) (lf 136347495546904) (lf 62125695639569) (lf 62125695639569)) (node (lf 1126020867820241050) (lf 1135043453861691470) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727329235005) (lf 8707529810309797806088) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642887) (lf 116561320296506) (lf 909828284765110320) (lf 14429642887)) (node (lf 12416639145) (lf 9298275991627431346204) (lf 12416639145) (lf 12416639145)) (node (lf 15638241477) (lf 909804095509356556) (lf 15638241477) (lf 15638241477)) (node (lf 3227913) (lf 1062924286098374664) (lf 3227913) (lf 3227913))) (node (node (lf 1269903) (lf 1116978477548142608) (lf 9003056040948131495986) (lf 1269903)) (node (lf 11953940561512599404548) (lf 837765193437495342) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 138554371817700) (lf 882810541465698342) (lf 138554371817700) (lf 138554371817700)) (node (lf 3408183) (lf 7453367388276404027404) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13745036271621) (lf 3342697) (lf 9003074038853966594068) (lf 13745036271621)) (node (lf 1400875) (lf 92364211552280) (lf 1400875) (lf 1400875)) (node (lf 121510330785941) (lf 1116998268757835840) (lf 121510330785941) (lf 121510330785941)) (node (lf 9150697582724241866934) (lf 1098987173548294214) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 14228676632) (lf 1044950569250865188) (lf 1204243)) (node (lf 12550824083) (lf 7895963154052764991516) (lf 12550824083) (lf 12550824083)) (node (lf 16980353237) (lf 107764958093380) (lf 16980353237) (lf 16980353237)) (node (lf 1153060609606975724) (lf 747672308155727880) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3959644179) (lf 13086867532) (lf 945863679390810160) (lf 3959644179)) (node (lf 94905178124558541550600218) (lf 837761894902612008) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911047) (lf 105013292957716) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 9002956938666584981512) (lf 3277077) (lf 3277077))) (node (node (lf 319523) (lf 116559909863440) (lf 8707773031077955321912) (lf 319523)) (node (lf 14430036103) (lf 981880382318805038) (lf 14430036103) (lf 14430036103)) (node (lf 13577312605488510992432) (lf 909832139498405930) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3506497) (lf 765693303332306964) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 882786895388770324) (lf 286725)) (node (lf 1466531) (lf 1135002771930857488) (lf 9003056044246666379320) (lf 1466531)) (node (lf 1630345) (lf 963865983540903982) (lf 1630345) (lf 1630345)) (node (lf 7986913395) (lf 107756703440944) (lf 7986913395) (lf 7986913395))) (node (node (lf 9740061023700435124228) (lf 3285391) (lf 909818389160312868) (lf 9740061023700435124228)) (node (lf 10994736881380117200906) (lf 1134999473395925016) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510330671253) (lf 105560633098304) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306077753) (lf 1044946171204460618) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422740499) (lf 136352529055768) (lf 1099005860212703268) (lf 3422740499)) (node (lf 16443187379) (lf 6862972507520915324956) (lf 16443187379) (lf 16443187379)) (node (lf 778327) (lf 105012487553032) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 8117315064743311228936) (lf 1056891) (lf 1056891))) (node (node (lf 10537361547) (lf 136352529055820) (lf 909835981346619440) (lf 10537361547)) (node (lf 1126004372998013082) (lf 9297996775047603634216) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076870068535266164902) (lf 828743701672427540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424537) (lf 9003074032256896827400) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3457357) (lf 909808493555744788) (lf 1335435)) (node (lf 127005338443943) (lf 981890277923356688) (lf 1044950569250865212) (lf 127005338443943)) (node (lf 99740291233317385788735498) (lf 954865387798216758) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315699) (lf 891810589130145842) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624254603) (lf 3449251) (lf 115454224236580) (lf 13624254603)) (node (lf 15839084684) (lf 116560446799896) (lf 15839084684) (lf 15839084684)) (node (lf 135804116066455) (lf 14227718220) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121531563521933496) (lf 1062977068226936936) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15944596496403) (lf 92364077334563) (lf 7305793449980110340134) (lf 15944596496403)) (node (lf 93696104730989123407757334) (lf 837755300114546716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925349) (lf 909832137216704520) (lf 1925349) (lf 1925349)) (node (lf 1153058960071049406) (lf 1044909887320358920) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 51131384569869) (lf 119859854573658) (lf 1098999263142838320) (lf 51131384569869)) (node (lf 1564859) (lf 116559507472424) (lf 1564859) (lf 1564859)) (node (lf 15638241449) (lf 105014769303588) (lf 15638241449) (lf 15638241449)) (node (lf 3178789) (lf 1044912086343516172) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3211609) (lf 8560117993903508357140) (lf 9463472261)) (node (lf 57727112241189) (lf 14227996688) (lf 8560199086184591867974) (lf 57727112241189)) (node (lf 12249124504285601103884) (lf 1135023666544738358) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16443662549) (lf 107758515421244) (lf 16443662549) (lf 16443662549))) (node (node (lf 10537246853) (lf 3473791) (lf 909828284765110308) (lf 10537246853)) (node (lf 1071961176664260750) (lf 105560632983576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357961242) (lf 136347495825484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 8559919828922833928200) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 1116988376039227438) (lf 828760191729549360) (lf 1237015)) (node (lf 35737953558569) (lf 963856087936253980) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852597349) (lf 860278797688422412) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 7453313342881852227592) (lf 3195139) (lf 3195139))) (node (node (lf 990878240020267148) (lf 7516389392) (lf 8117459203021131530290) (lf 990878240020267148)) (node (lf 565315) (lf 1116985074618597416) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 127556167467044) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506479) (lf 7231952416195958210572) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 8560181044298291658772) (lf 11208302727)) (node (lf 57728185999369) (lf 85767141687320) (lf 9003074085033454960744) (lf 57728185999369)) (node (lf 133605361377491) (lf 116560715710522) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896983) (lf 1098986069003329604) (lf 7986896983) (lf 7986896983))) (node (node (lf 26939175854093) (lf 85766403489816) (lf 945863679390810148) (lf 26939175854093)) (node (lf 1466419) (lf 1117010363385823256) (lf 1466419) (lf 1466419)) (node (lf 51133398229021) (lf 1117012568583372890) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672121417788) (lf 801715503818375176) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2214797333) (lf 105558217089088) (lf 1098979471933243440) (lf 2214797333)) (node (lf 16711688377) (lf 7895990182247599030312) (lf 16711688377) (lf 16711688377)) (node (lf 1892455) (lf 1044912086343737356) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 8560172030501967134728) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 92364077334544) (lf 1044936275599523896) (lf 1318945)) (node (lf 15369543813) (lf 864786791067549742) (lf 15369543813) (lf 15369543813)) (node (lf 16040943791) (lf 990896932522786854) (lf 16040943791) (lf 16040943791)) (node (lf 3359035) (lf 7453376395475658784780) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 1062930883167944724) (lf 155659)) (node (lf 10773348921001831055364) (lf 100063074762768) (lf 945863679390810172) (lf 10773348921001831055364)) (node (lf 15637979273) (lf 1135002771931119662) (lf 15637979273) (lf 15637979273)) (node (lf 7986896979) (lf 111063492804656) (lf 7986896979) (lf 7986896979))) (node (node (lf 11342520455) (lf 3457393) (lf 93461709930532) (lf 11342520455)) (node (lf 12550758539) (lf 95662612267032) (lf 12550758539) (lf 12550758539)) (node (lf 990909030104334484) (lf 981901279884951616) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121032761) (lf 990907373118521426) (lf 8121032761) (lf 8121032761))) (node (node (lf 82814444134824463330082835) (lf 878301993364799516) (lf 882796790993518630) (lf 82814444134824463330082835)) (node (lf 16376070322) (lf 954858788983521308) (lf 16376070322) (lf 16376070322)) (node (lf 2105505) (lf 74771018940424) (lf 2105505) (lf 2105505)) (node (lf 974959) (lf 7231889363602151653384) (lf 974959) (lf 974959))) (node (node (lf 14698111123) (lf 13087146062) (lf 1062958370958917680) (lf 14698111123)) (node (lf 68723570860061) (lf 7896071247040891846696) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642281) (lf 891794096455729172) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375389) (lf 7231790286609372577804) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 1062930883168043028) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 5235114000) (lf 1099005860212703292) (lf 100617059360903)) (node (lf 1053962173196812426) (lf 954868686333149238) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727597867123) (lf 1062954527366152242) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624369291) (lf 3187075) (lf 134148203610148) (lf 13624369291)) (node (lf 26941189349415) (lf 864793387331960856) (lf 26941189349415) (lf 26941189349415)) (node (lf 135254360244374) (lf 136347495546956) (lf 135254360244374) (lf 135254360244374)) (node (lf 8389615731) (lf 1099008064269221996) (lf 8389615731) (lf 8389615731))) (node (node (lf 1243008891927830546) (lf 837765199141748782) (lf 8560280133385698639910) (lf 1243008891927830546)) (node (lf 135802102669491) (lf 954868684588318748) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925351) (lf 990866691188293640) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 801715504489578504) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280076) (lf 1135043458626453624) (lf 828760191998033970) (lf 85837127663781805736280076)) (node (lf 35738222010417) (lf 1134999473396236328) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315742795) (lf 101161445556260) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 8560054939110678544396) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3342681) (lf 909808493555843092) (lf 13221601413)) (node (lf 31338833174537) (lf 117655261069328) (lf 9003056051943247773766) (lf 31338833174537)) (node (lf 1728595) (lf 864793388271534138) (lf 1728595) (lf 1728595)) (node (lf 136905641205973) (lf 909834889686761540) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1140973575) (lf 107212852920336) (lf 1062950674377408548) (lf 1140973575)) (node (lf 26941189333009) (lf 14227701784) (lf 26941189333009) (lf 26941189333009)) (node (lf 138003542139091) (lf 119860995244110) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 6567707497755597504520) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691175955) (lf 878307492667850806) (lf 945853783786012720) (lf 3691175955)) (node (lf 66524279136297) (lf 963886878959517724) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315693637) (lf 860285394758287372) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 8707691939896383438856) (lf 3285391) (lf 3285391))) (node (node (lf 188431) (lf 783712100156669968) (lf 9002920932959310135346) (lf 188431)) (node (lf 1614019) (lf 7084369475098456277038) (lf 1614019) (lf 1614019)) (node (lf 68727060930661) (lf 134153237332004) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162419) (lf 8707691942095406694412) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 8560199058696801173524) (lf 11208417415)) (node (lf 128105521160329) (lf 1116978477548142616) (lf 128105521160329) (lf 128105521160329)) (node (lf 8929206034056162730178) (lf 1135009369001164858) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130775) (lf 945864779774967878) (lf 16712130775) (lf 16712130775))) (node (node (lf 26940249612297) (lf 107214866432024) (lf 1098986069003108388) (lf 26940249612297)) (node (lf 63225878437907) (lf 6420223628153316507676) (lf 63225878437907) (lf 63225878437907)) (node (lf 1567303803656044572) (lf 1135043459767304312) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 139105067245789) (lf 891787497707962376) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 31338296188937) (lf 116561320345664) (lf 115454224334896) (lf 31338296188937)) (node (lf 1531963) (lf 7084369471799921393704) (lf 1531963) (lf 1531963)) (node (lf 7047274535) (lf 1062926485121916940) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 9002902895471056437256) (lf 3408145) (lf 3408145))) (node (node (lf 2214797329) (lf 92366493253648) (lf 7453367412465659838520) (lf 2214797329)) (node (lf 47834057990151) (lf 8043645202929371578414) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129856946225) (lf 1098983323579875366) (lf 62129856946225) (lf 62129856946225)) (node (lf 3277117) (lf 8707773006888699510796) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 8560036929110215540756) (lf 1138821)) (node (lf 30239724199943) (lf 116560715268112) (lf 1098986069003108412) (lf 30239724199943)) (node (lf 50033081294923) (lf 963865985285799982) (lf 50033081294923) (lf 50033081294923)) (node (lf 7718199347) (lf 127550328922160) (lf 7718199347) (lf 7718199347))) (node (node (lf 1812045835) (lf 3178869) (lf 1044928579017981988) (lf 1812045835)) (node (lf 129205167055019) (lf 981880382318559256) (lf 129205167055019) (lf 129205167055019)) (node (lf 1098999269653250196) (lf 963875880890449984) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775456441) (lf 1098993770618060882) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161191059) (lf 107212853313564) (lf 1062940778772693030) (lf 14161191059)) (node (lf 1499191) (lf 9297942725255005323292) (lf 1499191) (lf 1499191)) (node (lf 942181) (lf 801715506838388744) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 801715503818473480) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 119860996104282) (lf 1044946171204288560) (lf 8043618171440365453450)) (node (lf 1423205656064114716) (lf 9298023796645367906344) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 13282196222757368004648) (lf 945837291984273428) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490077) (lf 76969035464716) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3162451) (lf 7453286327881157722132) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 7516815376) (lf 8560199085085080240196) (lf 8486322024707362447522)) (node (lf 59929625469003) (lf 9298023804341949300790) (lf 59929625469003) (lf 59929625469003)) (node (lf 1675405039932162148) (lf 891817741928415288) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 15944059559947) (lf 3416479) (lf 909824986230177828) (lf 15944059559947)) (node (lf 91277957943850287122169870) (lf 981886979388424216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 23086153752) (lf 14227996748) (lf 23086153752) (lf 23086153752)) (node (lf 8255332443) (lf 630578717843881992) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537312403) (lf 95668450983982) (lf 1044928579018031146) (lf 10537312403)) (node (lf 135801968418983) (lf 9298023790048298139676) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990891) (lf 1062954524547579912) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 7748434226463977652232) (lf 17249050873) (lf 17249050873))) (node (node (lf 88521223348365) (lf 100059182202896) (lf 7453367409167124955186) (lf 88521223348365)) (node (lf 96718788228421268288176160) (lf 1117009267095699496) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16846266603) (lf 108864469516324) (lf 16846266603) (lf 16846266603)) (node (lf 3309863) (lf 891789696731316236) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3473755) (lf 1062930883168141332) (lf 1006706695)) (node (lf 26940786647049) (lf 138546787516432) (lf 8707854105766852788298) (lf 26940786647049)) (node (lf 12470404365078690807826) (lf 9150449853951027707962) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549861) (lf 990899682979577924) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723147) (lf 107215269134352) (lf 111055640952868) (lf 5301723147)) (node (lf 62125695688721) (lf 136347495530520) (lf 62125695688721) (lf 62125695688721)) (node (lf 138003407855819) (lf 119854284357710) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889492541) (lf 7453151213295266594824) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12282159251) (lf 1116999922186387510) (lf 101159096746032) (lf 12282159251)) (node (lf 66524816023577) (lf 1135023664799907868) (lf 66524816023577) (lf 66524816023577)) (node (lf 6778560549) (lf 882782499154460684) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 909801896486076424) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 116558701756432) (lf 8560280139982768406578) (lf 1319055)) (node (lf 1613893) (lf 9150404811357684154414) (lf 1613893) (lf 1613893)) (node (lf 13429788191944845590604) (lf 860285396503117862) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3309875) (lf 1044912086343712780) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122313) (lf 3228009) (lf 8707854076080038838292) (lf 1122313)) (node (lf 1044936279962468488) (lf 837761893560287256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929206034056095482002) (lf 963875879145537600) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 1044943972181205062) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035244966473436872716) (lf 5100822552) (lf 1044946171204288548) (lf 10035244966473436872716)) (node (lf 12550856883) (lf 756690504405811228) (lf 12550856883) (lf 12550856883)) (node (lf 14832853149) (lf 105012756471820) (lf 14832853149) (lf 14832853149)) (node (lf 141304224653533) (lf 1044909887320260616) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269787) (lf 1116999922857476160) (lf 134148203708464) (lf 1269787)) (node (lf 67623924949035) (lf 9297978760649094119464) (lf 67623924949035) (lf 67623924949035)) (node (lf 16577798375) (lf 81370236092436) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 9002920909869565952008) (lf 3522833) (lf 3522833))) (node (node (lf 1319069) (lf 837765192095219728) (lf 9002893914660080746552) (lf 1319069)) (node (lf 12027736550504384708614) (lf 95662746730542) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 70926084153393) (lf 882798991828877354) (lf 70926084153393) (lf 70926084153393)) (node (lf 3408193) (lf 8707908114877520871436) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 828743699055116308) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 105558217064464) (lf 990902974870536252) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918146) (lf 1135002771931398190) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16443662515) (lf 882803388063408178) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033517067) (lf 3309941) (lf 4026925092) (lf 5033517067)) (node (lf 15906201741) (lf 837769590141796376) (lf 15906201741) (lf 15906201741)) (node (lf 5839052823) (lf 9298140903429819285568) (lf 5839052823) (lf 5839052823)) (node (lf 141303956185273) (lf 1044956066809110620) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161240211) (lf 981891931620196380) (lf 8560118003799113007142) (lf 14161240211)) (node (lf 65424633258023) (lf 9150404801462079504412) (lf 65424633258023) (lf 65424633258023)) (node (lf 942187) (lf 882810539452432392) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 891787497708060680) (lf 2056383) (lf 2056383))) (node (node (lf 33537319477269) (lf 981902379597906006) (lf 1044950569250865200) (lf 33537319477269)) (node (lf 516155) (lf 981877083783921704) (lf 516155) (lf 516155)) (node (lf 136904835915945) (lf 1062930883168428052) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440927) (lf 891789696731217932) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 828743699323617300) (lf 4630618117)) (node (lf 1384489) (lf 136347495546896) (lf 8707854102468317904964) (lf 1384489)) (node (lf 51132458639373) (lf 1135007169977614390) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905641320661) (lf 1044936275599810616) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9887580933094851559428) (lf 3359103) (lf 1098976173398310948) (lf 9887580933094851559428)) (node (lf 131403384971407) (lf 105558217064472) (lf 131403384971407) (lf 131403384971407)) (node (lf 23086432280) (lf 1117010363385823308) (lf 23086432280) (lf 23086432280)) (node (lf 16980599019) (lf 7305541231908302716936) (lf 16980599019) (lf 16980599019))) (node (node (lf 117108525670533) (lf 981880387217866798) (lf 8560172049193664806954) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 85769423781916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990819) (lf 860268902083624972) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 9002812823478508863496) (lf 17249018049) (lf 17249018049))) (node (node (lf 720662262378037388) (lf 5234688016) (lf 8707746006181656166450) (lf 720662262378037388)) (node (lf 1153027620231119008) (lf 9298122875837170237480) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943787) (lf 115461539381284) (lf 16040943787) (lf 16040943787)) (node (lf 3260715) (lf 1062926485121531916) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4764852231) (lf 3244381) (lf 8117450179329202356244) (lf 4764852231)) (node (lf 57727112224777) (lf 819740897712504856) (lf 8707908153360427843666) (lf 57727112224777)) (node (lf 120410953392339) (lf 102262098198586) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 1044942872669577284) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 119859854393360) (lf 129749620326436) (lf 11745222795)) (node (lf 62126769446929) (lf 138546787237912) (lf 62126769446929) (lf 62126769446929)) (node (lf 1126020867820175514) (lf 117661972168790) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68726792364093) (lf 9002677715489687502856) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 963877535123947578) (lf 945857082320945200) (lf 14429905047)) (node (lf 16711622839) (lf 6862972514117985091624) (lf 16711622839) (lf 16711622839)) (node (lf 16443613413) (lf 909832137485139980) (lf 16443613413) (lf 16443613413)) (node (lf 3260681) (lf 1098953083654209544) (lf 3260681) (lf 3260681))) (node (node (lf 1564827) (lf 1134992876326060048) (lf 882806686598266936) (lf 1564827)) (node (lf 1459221259480481796) (lf 954865387261345838) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1957999) (lf 882796792805621798) (lf 1957999) (lf 1957999)) (node (lf 3424567) (lf 7748515293456293724172) (lf 3424567) (lf 3424567)))) (node (node (node (lf 22541129293829) (lf 3178861) (lf 91262686642212) (lf 22541129293829)) (node (lf 32438747488267) (lf 116559507161112) (lf 32438747488267) (lf 32438747488267)) (node (lf 134704470319301) (lf 1135012667535753280) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 1098987168514957382) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 117658683621400) (lf 1044956066809085988) (lf 1543675923)) (node (lf 16308986035) (lf 8043537106642709839900) (lf 16308986035) (lf 16308986035)) (node (lf 14832803997) (lf 860264503768612872) (lf 14832803997) (lf 14832803997)) (node (lf 1153060609606975708) (lf 6789149491433807593480) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107127827) (lf 14228676684) (lf 990899676335603760) (lf 6107127827)) (node (lf 102816351084699) (lf 954865386858692648) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911015) (lf 801722101760671764) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 8560280116893024223240) (lf 3293461) (lf 3293461))) (node (node (lf 352291) (lf 963865983540641808) (lf 8560235107285029503032) (lf 352291)) (node (lf 1035945575395639430) (lf 95665028431918) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13577380161132323242032) (lf 1098983323848310826) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3522881) (lf 81367081975828) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p37115 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11d21dec3a507790eee1d283baa7270f449c952c587524b12955c203255520860288820914f225c31b4787914e1e1a9d8d27d047615ec209479d8f3a07429d7c04307bd4eb609993aba67a0f7a3efc8a70fbd4ea603581e4a74f0a241c053a5831206fa9d1c0811e354e8631b939f87be4e76405889ea737040c9be41f583ea0f029ccc77f113d4e5e2b083e8a55b064c956539580ce01cc20942c18e4e0b040f2539380e616141ff5391840e1b0c35e8302a71f038406f802e87bf0f1c1ef538d89fa14429c5d02b22e206847dd5273832249ca27dc6c109f61bfa239c3d508e54e1e0f6838b02f206b23ccc8010f313b163618382914b229c4524a759d8a4e1c53c834b14e94e1e1ab835116dd3b161ac834f06aa2a82759d3871d8a06940d38eb29d8b3b640d08ec4a71315ec2d553879da63aec0d18f58a70b019c0248092a7071c5438d86faa6fb0f1c0218131267a0f7a239c62908e52dd65ba937ca703061c06281bea6ff19dc1fd84ae88e704842394c3587a617142a04385874e0e125bacc3506a60d245ba4c35972a0d3461a537d95562a141a38ac8a6f7045c23a5379809205149bbc02101254dd6181802f052a4dce0c88386a6e3160c2bf8726a6df0a241c142f384020bca9b6c3af145632849b5c2d717e54da65aa8c690716324a9b3c3d5022e11ca9b2c6c30709318663e8b41071631829b1c3d508e54d862b6805d0b2e02249afc87b0ec3219c3b0535d8e4606ca950c2030af608da3e1d2a10f854d6e06882b8870f0e9c1c35359874e1b0c1c3535783120712164c3ab05914d561d281f507754d4e2a48596a6a30b149a7c5e90bce15029a5c1ff01320a1a7f6c3ff08253f967f68fe51fc210cc7fa4fe59fda4d2c2188fe4a69b15241ef534b886e3fb67f78fed087a3f723b2d29d0ec94d2680f816b1e314d1e38d87130d514a361e585b3251a4d1291fc439086a48fa9a2c1ff013e0a1a9a1c54f07c1202e433880aa683041402092bd267f4adc098477f90ce1dfa99ec80d0f031fcc3c0527d8b0a49f21dfc3a50e8207e41df533b8e824ce60fc83c0a66f178c1d182d701a20ada99ac72f07691c16062870500d600ba999c54d266300dc3be532f8a9a1b6c2eb532da53a1e9a995c60d020604c417993298f9e1dea993c17302d6410234fc6970d3e1c9a992c16b02614c8e04f82848f9f22bc3e7532182d6408a98fc2d105b627e298ed31d0aaa1544922531da1da1534877531b84ae092c8425319a14209148875317824211da192c3a106494c563ad880487bb00e41ee5313865649f2988c0a708554c3e0c5818708554c36941802f030a0792985c7f5261323043e153079ffe09148094791916e1e42982c60126074a8441553018d7e1af42a04239840608e297fc0a7085949f6101927ca5fb17042168429004e1b142a043c3874a0f0a97dc55b0d3a16aa97cc1cd01ed4bde0bd84c8a5eb178c1688600a5e7178c10a82b8a5e3029c21752ef874208542f182b9039e0c9a976c4ff0a214bae2ce86a08393192c37f41c7838e074c0e452e9820604ca973c353069a30aa107c54b041d4b962b9806107ed14d605685350a6614bc14e818d005d4b8e12292e1841a4b7e04392dd8f521d6e458875aa5b7066426092d98da2140a355c1fb0f4e083a353c6ab0e2a1a9a96bc8810f554b563a28802a5a7096410652d18db218e2967c1fb007a0842966c5af0ba94b2e0cc81328efb07ec108474f90121d3c3be8132a5930f742eb88071103228c44052c38db618e23ddd2c30f754b1e3a7889d0c714b1633d815f067d206e40d92c3915e200a960c53d0a520fa295fc10502654af62aa8210a57719ec0af84aca57304cc95bc7ad256b221c3be52b383a2214c45b879ca5631a4c34c8726a55f075c0ea82c90e420d02956c6c109b94a9e1e992a6a55715ec135833100de08ea954c5af086e175a953c5c5016210b2936c6cb07051ee628d8594800f001c00287b88227044c08881e4858f0eac1634705836206dc06281e5022249b2381c7030e261c12936c203019200bc0d881b724d94a9643985968f73183417947578eae1ee240bc867102d4a8e3888601117e4a864608888901f22bc40d47458e8a203a94fc80f115e21ca413c891104d20861e78820a53b22bc3dd529b9022207294cc43722fd20f63a7883c8013002400092978ada0fd243ac5970e931d2443a52958b2e147431947d58e9e1f52408c74910214a4e3428fc0a5231a142cb528f903e228c41d47b58f6a22c43e8528d88464a2e3a987c090ff206c457887ea5131cb430048218ac6122c1f442c387560b0a3a9c75310411ece45787b2a50f1f4c3dec8a30f794a162b785968ee722443b9528382b20574017528182b6055c01743c1874a0f0293fc0d105a603e293ec073047522ce3f388c111650ede1ce83b6a4f71c6438b828b058d49e60ea81db038949de93b91f1086a47ea93bc439087e47ba0dcc1b923fa11048f741b9887610d48fa41b3836606e40f252758406008c299823c841b07ec10652738e321c4c1478386928b1c643898189070924ce4a2897511ae0b5c4994945a4e6251416988e0a4e70b5416f88d2a4e31c64937c06b24db01bc0f2526b85aa0b7c5025269809e0fa21edc3c707b53ad675a9269006600dc7c452699d6a3b2c01e8eb29d6b00d401d80411d69) (ReplayFast.packedGroup 6 0x4fe29e6c7392799518e13e941b82f2506a95ec5e3257a1f0c2ff5461830a061c017545f8b920aaaa0dc38f283551763b9879aa8b7214c4165459830a04e40e154578e2a1c6c38054558ed62212a29c7390d861c02a28c72f071a4feaa27cfbb1f6a10c47dc544d886a460aa25c6730e4d512620b94478bca112aa22c6c7070a510e3118726a883179415b543f8b2e50f63a487a8a83f0624a0f47538ea61e7aa1dd43b087e10e48bd543ba2fe10d48ca54398b860a72a1bc6cb070d50d636084f50e0150ce3a194318f4e1df2a17c0d10bc64d0aa16c28927f207749ac542b87221cbc1db5429a78203daa13c0d105a603daa12c2890e261c5c1c3942383ba4fe2a10c27d266d507e144941da7f21c741c3541b8d6a0df2a0cc72f282f0edca0ac6e72827221c3fb4603819607343015411839a4feaa07c7b110195036984876ca81713d428854098d76105c2645407851a171aa02d2810681500e06e844ca8031b3427053ff84260c9a9e5c5e127954ff602680c8a7f70edc9e780f6a7ef178c16a93f6a7f30a2416353f7a7aa4fd69e385fea7e7174439684eb02f61acc20b86e727b213229f8c7910f394fbe37393ed8f3222f29f5c1810d760df29f4c18109914f9e13e82a4a7cb019c11c52f9a5f206ba9f1c57b04714f860c584dea7bf178422553dd82f613a49edc6b309914f663f988baa7af065436684de8c070df413e82c68bfb180c38485fca7ab07b49e9c735076d4f46373870d0bfd4f3e3ba87fca79b14049e253cb81a6112a9e4c88f0c014f1e3ff8894a78b07dc28853c38bc218029e0c82b0ed94efe2f282b8a77b03e43bb86008f2b03ec3b98794a77720f440448a7906e229a9dcc6b3098d4ec62f085f8a74f094c85553a1a15e182c853537590161e7a9b7c06300ca07929adc7510f3d4d462ac85aaa69b0744436534381ee17fc3bbc77711294d0600f8092a66b154c9d0532b8ab24e22992c6b3117d4c8e06980f8a63f42842a990aea637037c16153198dca153437352fd840e4dd2382c04d0e090b061d582c0a5930f1c96452958a8e4a5297bc20327614bce1d59350a5df080499542d185a24bba971c03725c54bae98d9318a5d300d499252d18a9a4b42969c55525854af616892f2a55f0e9c9d3523f887648fa94bc03926994a3604f928ca4ff0e8c9ad4b7587564dba465ca7516e9232616e931e918f0e7499a48c583f64d02461c3c726850f761e383dc918316cc99148bf8a0a4bda45bc1d9255d22d61e492969163010495e48af8aaa1df2107c1fb041d228e1e992fc9123010c97448698cda4baa0e4c7370391219e2a592d285e30804178420983f608221dcc39d07710ade1d182b6850707fc141428783fe0a1a142c1ff0509109e1e5842690b307cc93f43f187920fc21fbc3c907ed0c9e1d08326844307f4110421d83fa087210fc1fd043d086e0fe821a85730e8c15c44238796108a194c3a106510c8e1d0832286430e84190420b83f6082a140c1ff05010bd610082f4876b0e741da43b3873a0eca1d8c39d0761200602183da87b30f1c1ec43e1878e0f8222cc3cd08b10fce1e483f287eb0f241fa43f987920fe222ac3cd08a911761e6845c88af0f3422b44c58a0a1312264c5050991112e284844a8f1b20043c647ff90021ffa3f2c8010fc91f2640087c88eef20043bb41d190d207423cbc8690f2d20a64348828906721a441947f390d221623bac8690ee91e2e434878a80271fcc00947f18fe61fc23d8c7f30f611dae3f9876a8ec71fcc3b147d98fe61f623a8c8670ea1218e4338862909b219c426476990ce1da241fc867107d223e448888e90632244418410f916e043a443c8b71169214e45b8852904722dc41147e9916e1fa23d2c8c10f491d56460875490a32304428482b918220aa3f3c8c10fcd1f6e46087da8307221c0c1489d910e2272430c88710c1212e443884a8fdf221c3f7485f9146217a40fc8a3103d1f3645187cc8ecf228c3b348479162211a3e5c8b10f951e8e45787a28e8722bc3a14837915e20da388c8c70e2121c6465871090df230c388486d91921c42435c8c50e211e9645f87108a4721b429147a390d6148a3d0c8710a451e7e437852283a31e8c0e8479b8f4207423c6c7a503a11de63cf81d08eab1e6c0e841838f1a060a087c779021d004e3aa80128ea31d44009474d8e9a004a3a5c74b00251d1e3a380128e871d0c009421183f6153410853b780a2121c1f44379873e0de21bdc39f06f50df61cf837c8997141426544c78a0a131a250c50709411136284844c88430f2c21044258796109220fc3cb083d116e1e6845aa72f0f3c9cb4ec5874e3b12934c3cf24d130d61028c34a6cb0e9c9b2537b87aa4dea989c58526254d162d99344a61f0f4c987531187a64c4298bc629262d4bc61e992f0a76b154496752ed83ee4bb297fc3d325fd4b961e492e4a583013c960526d874e49b2162c3ab05890b2e1d582caa7670f4c93443e9879e0fa2215c3d3085510a61e98428867b0ea419e434187520d021a1c3a9068511be1ea846e87130e9c1c44383874e0e0a1c0c3a7070108ee101823a846f080c11b423d840608f223bc3d508ed11c61ea8470846b080c11a433b87520cea19fc3a9067d49ee06f927a8607081c181429d840a0a721ffc3d107fd10b61e9842c885f0f4c217447587aa)) (q (ReplayFast.packedGroup 6 0x551caa895210415558644e8636aaa303646f4951b1b45551e18586851bdd25b606c8de91bb21a3c4b654fb87520eac1d28979979e0d44546496d92da368c06c8de91bb209741d383a52a8e2de24b6c9790612375c6ec8da301b237a412e8ddb074a0dc46e9896d0c9a1944aa38dd5172617cca7d8decaa8f0364139496d9b4603646f48dd904ba0e944b649799b4603646f48dd904ba1c6439183a51bde1a8c343896d84e62e52172c1a51bb5036606c8da30aae551a06ccda305ca01043be87af2aa237bcab080d58efe55746d1804103f633ec1d3839b07520eac1d28131026607a406c8c9518a22fac617896d0c9a05e40a58c9301aa535a06cc77f1b460104aae8133026207a40fd8cfb074e0e6c1d483ab074a194c32c8ca512f2316461b8bf529ae05e40a580d58fc6074406c80d50ea1559630e865caac355446f7855b1b460b94020877d0f5e202c3bf955d02665584ab28d470342376aab2cda30efa1ebc405956307be3772ab1c48524d155861728da30082379c27583e12a8d553e306954f1bad557608281031bca555c6eb55519b460b94020877d0f5a22743d7877f2aa255746eb81030c1a368c02083a9074a18dc098867f06da09bcaafc16b1a1555766d182e500821df43d6889d0f4e20dcaa795571bca2314082955b8c6e55662598458aaaf0e9c1d49555824218a418155538b721772aa8cda305ca01043be8dd90f5a2274316812506225534aa7c3a707521814305830302423792172c2e51af1551e2058ddca7cf02d49f342e59b460e9c1d482e51bae0c1418481151bb237bc18185550c0a551c3be87ad113a55363448636aa8f368c01b80452a8e342aa9dc5b12a76374aaa5c8810ba50b9620882e4aa93368c3be82090aaa09546f7830b1bb1551e2078ddc85cb0b946ea553f99420d4461947c98f9221c2172cda31a1600dc6ed8cfb074e0e6c1d483ab074a095c10487ab0f9a54fc6a380ed13ca284c50489f905ca09c41b985e306d226ec515866529ae1cc4a59553f9b46342c01b825704121e9c94e8ddb2a7e374c1518371268a378caa2c5b925fd54fe6ed8da31a16095c1d383ab074a0a7c0528ded053a14bc29395452a7e5524aa38b78aa932e5c32685aaaa8f0e941c786df15ea06f46f3553f9bda376c38f8719074a54fc6f755459b4637b4685803704ae08243d6889d1bb609c41858def0c1a4b4aaa1c60d0206550c17987d70f9e1dfc44b813106ae18daaa1c34b0692550609893990c6d54fe37e86db172d54f604c80c2aa770e9c1d585ad0b5e0a740588de2aa730dc4a9bc5b1269554d609892b7041d54ce2b6953180ba0fdaa97c04102624adc106552d8e321c8c354552b8ada4d4aa94c6172a4f043422c55258e321c8c35255238efa548631b951f913a1eb2a8ec60d0c6d546e12c8dd4aa33095c6ea55178c3a4deaa8ac7190e461a82a89c3a9075654460338234a973178ca5c550f873e1ad43d2550d8fb61fd2a85c73503e60b7c9fd55098ffe21c2a07c04507b2503c1065507840a080c162550588d612c2a21c6272885540e35a86e6aa0300bc9c7949aa9ff01041044655817a07ac0d746438c8619549a754fd858e0b2414682270a81314e2888715095d2c8631684ff1642194c62b8c5509fa31642798c530d661cac62684e30ba21b8445d87f3117e105c62754fb8b761772a23c0dd288d53e604494f7a5ba0832a7ac73d0d4953ce27f94f18e7a4f129e7d3cf07710dee0bc86b506f553be33c8342a4e31c5c93882c8a9db19a40aa8326a9d713ac9f754e98ba229eaa73c5f9111e1c42a72d1a91f06095c88254e384b642aaa70c55707bd4fbe1c793eea9bf537ca7090cd04ae458aa70c26504be4272a6fcf191e9a096477454dda50200bc17c833ea9b70bf41c254d9a50612baa6bc351029653563328326a787163c9e154d3873e1ad42f087a4a46b057c258411f9fca48fc91a844124ad046e08f811b03c953461d3818903c9533e0c48386a73b4e7431954a982aa52a23f4c37d0fd21fdaa66c1f3266e1cd498487f50771532e0f5872d017a51aa97cc1eb0eea1e5c97c54c985120e1aa63c1550cd207443f18324a98b038411782c8a8bb517407b54c388be12b23cac1eb0f2a06a23c9c179073e07ac3c981a901ce03b43bc878702e91e4e3c9878f0f0e1d540748174a983016c11054bf8e821442a5ec74125d952ee35986e6a9730b5c2ff549da93a06b2a5bc71b0cea19ec9b384dca96b057c25754b38fca21c2a58c0d301a23032a57d38f059152b61ea83d309b552ae0c481c2a95319a419248358f1a20d2a53c1550cd24d32a52c07701f1528e9e080f8a9430d841e194958e2a1c5ca4a549fa7da06baa4ec7970fd54fbe0bc86b527de06baa4dc28b058d52661cf87e70eaa0dec0a382e7067d525e3a48522a923088c16282c30e4252423a9c44d089615b43a98424a92b088ca49c2c9292307841a0548f82fa0dea3b5c76b101952363a887c0a9171d2440254898e3e1c02a43c04f272d52163658291070d51161d39444a90701249b7802ea9034dbc049547f89d645c2892cf5d224a091486f547d8f2206baa3dc18b09ee0712a14d429089551e644785fca8ef0edca3ac1af28e71e5c3fe547181a603daa37d40f07bd51b60699342a8d71744a175469a84a0a241e0946783a6075ca0e54658e3a) (q (ReplayFast.packedGroup 6 0x31f213fc5310605055606a8d0b03c60e9c38c83a90e460eac1d28cff081a102c2578155046a08dc6ea8055003e008429785310ace1aa414e8303119637cc70e8e371c7a34646958e3b1bba185c13f4d2b890211fc6c28e43156b040c6bc8a95a7324ba213fc3c907ee206440a883d04fe361424095271c7509fe0ff83a7075600d4081816b00262ad413f8a9482ab035467f840d08161c640ec823f1bc605546ca8d031a6634ac7158d3a9a5715b42a386850b2e21cc43c8837113a35e468a95571a56126c082860b08b135e62a38d789b2b33fc2058de3047e1c640ec805d1cd237b46cd8da10ada151c342859710e61d141fb849b1b2a11e42884ded80ba08fc01a816b01121d6c3d48def047e00d402e816b01121d7c95a8ddb1bda555c7188103026139a638c81d91c5712142884e2987ee147422c4d8188b22b9e41e88149087152c250d43f041d055606a8d0b1cea348c6c681551a1600d43238d811b6d055606a8d0b1b1a05ac01a8e750e46078c257871907520e943508e7d0a8e1a145738aab159219a40aa8e29089e555c2508e2510861f94aa194ec9c5336340b58e7d1cda23146db4dfd806e083a6f7ceab1b8e15541064ded80ba02243ac87450ada376c1fb849b1d2d37a62a585971bcf21f43d8820a9bc74edc38c81d90a21377671b849b1c75375638c83a90e460e946ea4ddb8a8e1a149b04dd98a1203740e84dd7936e0d2c4dd4dd586da194c3504dd382d602226c0c25f074e0ea40b58d7b1c4a0c0c07e95349af7040ca9a4d798c1a036267fcd0b074e0ea41d583e9002a005c00c803100a2012c0278235047a08fc29785310ace168414e842d19fd356641f87ae99ff0e9c1d4830303c61c8c67f8d590796026c6bd8d811af239d46fc8db71c4a152c0ff85b3041a12bc3d393630f46185c7364d8187960e9c1d4830303c61c8c6838d0d1a6634540fd85b30a9612bc10693630f4e368c6954d7b87960e9c1d4830303c61c8c6cd8d751af636042a581fb0b6612bc10693630f4e36546d1c6170f4535e602e83a707520c0c6bc8da71b5607fc081874302d61d640444d7980ba0e9c1d4830303f635e43a2874307ee04140818d9189324d8c7154d798f4e53fa6accd911cd237f46938dbb1c520f240ff809900ba040c3a894fe99ff35a469f8d591a9e357c67f8d431a960f24100810300ba027c10787518ea21eba685c3a9075633862c2807304790b962dc92f081ab0b946bc80d51bba20846f7954f1b46102c6f4854b0d0a18dc45087b119c200dc2068d0a9a8f007c0644ce19b46152ca8d820c81ab33846f382e51af203546d1871f074e077c1d580452ae210f421f84311bda351c6f185b9009a029c978829d09ba374caab8dd71baa55243d687ef019206646ed83af06e237641cb830b0dba37baab8cda32adf01142ab956d87c22034a8cc7b10ef93796a3981ac99c30b946bc8da319c237a46f28ddd0aae01143be87af1016368ca70c04529c137962ae93b69bc3026c3d7876901853386a8c8de50b120b946bc8da303c61c6439184ad2ad2377441084871bde1a8420086851bc2126c67055698a96558aa8ccda30a960b946bc9519276e3774ab1c04528de1df2aafc80b07bd55762b683f0aa771be4187551985ca35e423e8da30a9614a49b395191bba01143be87af1016368c022854b07bd54660f18723080212ba67dc4cd25e125b604f85b308490b966ed95692aba0b946f3896d0f4e1f3c3d6889d1b4601043d7877f026604c4a8c95631bde557c6f6953b0f56220406a8cfb074e0e6c1d5838b0722174c39a956d1bb20c1c6eb82f10c2e1854308814b1bca0c9c23d87df17be178c435556daaba25b46d180412ad71ebc3bf82b0aad355744b687a70f9e1eb444e8da300821ebc3bf81332a32558c6f7819901aa0e9c1d48ddb0716068417a8d471bae187c181956780320094064556381aa553c31c83911bb5557e6d180412aba0b946f3896d0f5e1dfc09881330f4e1f3c06a83a70df205b46ec83071bb6375c1c5839105ea31ac30b847b1bc9551e30282f4aa33368c020955d12da1ebc3bf81310aae152c6ee8de9081e557a4b6cda300821df42ab854b1bba37a4207951885cb55746d1804112da546417287aeaa33342c6d1951929fd25b66d18041081a37742ab896d0f5e1df24b6cda32aba0104172c77f05ca04ca158c16d0261035606a8dda81b31a1431b40d59b4603646f4854b12da01043be87af0efe557406a8d47034204ca06ac0d51bae0ac46f78da301b237a42a5896d00821df43d58881074e0eacaa383711ba60a7c052829d1bda37542d685c50be6378c2ea84370866558aaa3c96d01aa375c1588def1b4603646f4854b00821df43d687ef0f4e1f3caae83a7074a0bd41c98617034a37946f3847b18a103561588def01b237a46d183a7074a0c1c6ec825d2a8e368c06c8de90a9625b4020877d0f5e1dfcaae80d50265558e6ee95511bcd03561588def1b4603646f4854b12da01043be87af071e0352aa8c5632ac5551e1398b788563368c06c8de90a9625b4020877d0f5a22743d7877f0f4e20dcaae812519f60e9c1cd83a907560e94316954f062a0c4c1a282e72aae379495f84590342066c0cf863925a6351c1c78ded18462f6414f94c71ba60ac46ea496d9af225b41858def2a9e368c06c8de90a96) (ReplayFast.packedGroup 6 0x202c1ef83d9007e350c6ff8dbb0862370c6fc80431ae937e61d483ab00ce08f4298927504060e9c024813b005e0c0c6d58201014a369c2d987a30c1a12246e74df1aa561a1c6e786590bb937b607e8103060636aa6d1c56d00ba0f1c94b88030e8a0fdc4028749101a1d8c01c8e912a5536461d483a511960db46d64d859a1636dc6e383a9075619fca9685cd06d2341c11a823704fe00e400f80210a5e14c46d58d850ca60f7c6e788090c1a55826c2c3a707560a746d3820100ba15b41e38d3b10061d141fb8499085a4d8c6dd8dbf0b66368a69dc3c7252d34de0228d910419349e02e80888bdb01040b4825b29f11736134951285db17b468582ed1c9639746d98e610ada173468f825f006e55b410645cd9a16392c2b6951304d208fc7048e330be61a1c105943d0b250bb62f68d0b0b9a183469d82ed1b6e36146858e791d12525c69385b11c7637e2176cd3b05da372c0228d851a6e544c134823f1c8208343438d918f521d24a954d85808a097c6c283de85db34ec2b6860d074e0ea41d58ded1be2341c02e80391b2208fc11a8237003e14bc1764d918ada08041e38d911b7638ec6d385b11cd21e7a6f8c62d0e321c8c1d583a52a2609a46d48dad0d4617cc3438c1d19420b4c52a4ded8c1a0e9c1d483ab287e08fc12f8235046e544ca4b801f0a5e16c414e8d0c9a770b9c6f845cd8bda17346e38e2d008a09fc612c23f285117361e38d0b184a36dc7128e7903f60114aab827f1cda08fc305820d0f4e1ebc3d6880b113a4a5c46186391d5617343d14c259c5e09fc11f8c25287e372a612c27f047e555c2b683c7074e0ea41d5943f1b7e182c612823d0a5e14c41818025022a0a746ba8da7008607fc2d8937507bd30961e383a707520eac00f802100ce0c0c6838537252e0a744018da703fe38aa13fc3a707520eac11a8237004209fa2f6cd0b074e0ea41d58c251d3a38bc2f6802100ce0c0c298861f046e399473e8d3b1b9e3abc11f80392a6917b671783a9075608d411e823f0ace17b46d98ded1cc155b63d487490b2a553e2f98e088bdb0ea41d58235047e342caa785ed2a9236daaa7cdcb2a930114aa1d46f041d17b61d383a9075608f42988303022a00942b3852f046a08fc2f68d7500860f7c40287490b2a17cc6d445ed808a083c2f68e89085a349a717cd0b07520eac7108e251b5638bc0229543046a08fc107823f0ada1ea43a485950be63802aa1c04500ce345412f95358bda083274ece5d2ac6371a612c2e7184a39746f8cdc71be23a746994ea7814a0a7274ecdc7008a3a9c70a8257041a1ebc40583dd08663a1471d82a29bff14bc97f4df1808a3a9c1d483ab24ea080c0f181df2a26019c11f823d0a5e08343d7880b07c210f422084331d3a35a47428047014e4bc401780c9099a06f40914c259be230947558dff1a3e3984a89823f1bdb38242f98ded041537fe68580451bfe34dc73c951304d208fc720820f0f521d24a93c68f2a55546e6f6877c9bff3a24a8d4d27808a3aac6939513047e37faa8dd43f047e4b32a4bce89008a0f1c75582010f421ec4966823f041d4b361d483ab046a08dca89801f0a5e10b46934eab9a160ea41d585670ada08f40338d229d1310cc022956c984b37c468583a9075636cc6838db71b9e372ca8980670ada08fc6d4823d0be614c42ca887310ee22046128dbb08664b32612c3c7040238ec6d385b10f4630942ea4df1874e0ea41d58df1047e097c11a82371b66372c02a801f0a5e159c01c82ed853a369c176842d1b75309630b8e891b7d0bb62d883c704020e9c1d48433013e0f8440187a30e860bbc1768c249be3342c6f88eab1c9636dca1fc045285351bc1064eab9b4236cc6e58d911d5636ea6c8c0390ada017421983e11006203440287450ec63642755c0390ada01741e482011c76369c2d88e6910f61e7c2cb86050c2e36fc74483e1100620343a2876307ee3a4625980889d130ea41d5843d0882370c6a1847b099a029c23a842f004239d6297823c9cd300e4aaf45ed80721ebc40583dd088210cc2f64da18ada017401b8da09b0b00dc6c245ed8ada01743d387af0f521d143b08749116a0224043859503de034c2f985ed285138ee1d383ab1c631714058829c9bff08343d48e0f0e9237ce2f985949be3399473e8dcf008a37c26c2cd85101937c62b6805d1b4308343d387af0f521d143b08d918e920fdc04484b30b2d055606a8d0b074e0ea41d581550a4a150c29385290aba158c2b08237047a08fc02a801f0042019c14e83031be60f8c6c88e7d1d5638c46e78eaf1bfe0f242b68201006e16c410687a70e8a1e8c1fb861709324d8c74b4d91874e0ea418183ab053a36847128dab1c5a37c471783c90ada07ec01b85b1041a1e9c3a287a307ee182c6c84da1874e0ea418181e30e46080430684af26c638ec6d08685074e0eac14e856d1bba165c6d38e2b10e538ee3068e751b8e3a4401b849b021a083471bcd5908b138ae2b683c90f4616cc2d8842d1d1137ce69d8d371a4634cc6838d0d1a2a16c41e4856d0d0a07ec3068defa92e165a6f6d43d0b29378e2d887a29bbb15b42cb887d0f6237f26d0ce751b6e389473e80370c1a1a1431b951f041d12862a5825d0941366e16f82d717cd365656b8cff99fe30f26c2c7b1041d34ae50f89fb05aa28da67fc34906a2)))) (q (q (ReplayFast.packedGroup 6 0x504511431b9b520ebc6838cf90b120e9c1cd83a907560e947348d43141227e45098a1f063616a41b9844126da28a439885e329cd36462ab83a9075630949504d8d90f60ea41d592a1047e09b46858e4b1b66347c01b8e3d0411340e29b829c82d334dc43d83a9075615ec11e8055254208fc1368d031b66347c6c4803702d202243ad87a9041134560828da29a070ea41d592a104da15ec11e802100aa08fc6858d910aae011468a8d031b1a083471ec7af0ec205cc6934d15808a155c10687af0efe1d840b68131020604146d180891a29368e1d383a92aae0c0c30f8e969b230ea41d592a104da08fc6858db71a0e35d401c81691a4e1d7c95a81311b0b040c0828dab2aae36fa69bc87b07520eac2bd823d003e015400a92a1047e09b46858d851b22154c69b8db71a0e35d401c81691a4e4c541ef4d919b66347c7048d890aaa00dc0b4820d0f5e1dfc3b0808301da35540648199118a04ac72981032aae38826c2c87b07520eac2bd823d003e015400a92a1047e09b46c28db31a3e38242aa8037041a1ebc3b08da31b2203b47178d549b47155468f8037041a1eb43f78e09003e005472b8da30192066471e8e449b47155468f8037041a1ebc3b08e0900aa35540768d9182e6020a6c2c3a9075615ec11e801f00aa0054950823f04da36442a98da300720f7c6c2880d0f621fc4720820d1cd336a40768d429c8303240cc820d1b6236a46e18e3d875e1b741cc4da38aa6368a6c8c3a9075615ec11e801f00aa0054950823f04da3644717c1bd0191368ea1f8d069b0b00e46c24d918aa634dc6d48d071a8600e40768d8587be4c540434d378aa650fa699c2ab054216ec14e4d23837a051243dc3a907564a841358e3307520eac950826b1b5a1736022823f0aae50a2176c7611a4d00260aa8009046b08d42a585491b6508d672e85571b8d00260aa80d5001208d472e804505da173443d94289a1b1f7c3bc487b9a66095c70a42ed9c7a50fc11f825b2a2634ca13fc27b119508d606a815500120bb438c8723046a19fc43d86a30abe19346868d911a1a0ea41d58d371a4601dc13f856704f608da691cd0b07520eac6918067047a346629785dc9a1b08fc12e825f2a26346243dc0d502aa21ea13fc045041a1ea43a49352846b03540aa80091b0a368c1e38045046a08343d7880b252e002411a862d07520eac13f80670b9a08f42988dfe84ff342c69186851a6d08d602283c703f60e9c1d483ab047e097c11a82372a2609fc755801f0a5e345414e860d1a1a1df43d387a30b664b326d1c15501aa368c10587a90e92035468581551c9638b62b692909bff0c543e1830e9bf31d242c94d8581aa055400482ed1b0a558c0aa80d51cca157c32c8d911b4708fc12f95131a3d364606a8d0b02aa392c2b681fb0b920ea41d5820b0f4e1ebc3d4929d0ec21d242cb85950e62177429785b90b7608f47278df500aa019c4608d1f0bc600dc0b780869b0b03540aa80091b22379c6c24d9187520e9411f825d04be544c1b68d189b0b03540aa80091a163614725856d0b2e16546c88d1f006e368a6c8c0d502aa17346c84da381aa055400482ed04161ebc3b087a70e8a1cc46858e4b0ada172402e808707ea17840b78df9024a368a6fcce651bda1be472b8e4503b2077c1d58d89038606945874ded8abe37e26d1c1551cca36241858d918d1e38ca6c2c0d502aa50fc00447c3874e0ea4346c115060505be16b94b90f8649fa004c2ed1b66371c1e38d851b4600240b7874510064ebc6ba868d1b9e0c2c6d68dff1b211a361e3868d2a26364694b8d068d1b342c6db823f0d0a54aa0b7c2ed1b6636146e38da30012342c6db856d02de35d402193af101a1e043b1868d1b2208fc6f685949c570b7c16b8bea9bdb370c6ba83a707520eac715823d0a6236c40d28ded026538ae11f8dc31aea07640ef83ab00aa019c68380871b62070c6d481a505ae2c3a346c2ed1b6636146e38da30d1a373c2af86f91bf3197429b85dc8d1b0bb46d98d851b8e368c0048d0b1b6e15b42e4868d1b5a1734683805d07ea1a142b6839b07520eac1d2952b0b22324c6228c13059a1cd406e92bc82df0bb46d98d851b8e368c0048d0b1b6e05bc6e1887b1b5a37e46e786872a5608fc13395131a0d21ee68585cd082505be6d18d0b1b6e21ec0b78dcf07be202444e868d1b5a0c146d58db11c4b183436e86388d1b0ea41d286872a56324c1a38c4482df21ec6858db70ada17241d483a5061638946d6880d0ec637fc683805d04ce0fd4a9585951a4e021c34685e106a20d5c0b780d329f630ac16b843f268537fe6858db72a2608fca93487b9a1636dc2b680391a0e17346d68dff1b61002643d880b0012370c1ef83d9007e10c46a195451b7538961858dad1b620f7c6ffcd0b1b6e1c7c0ef83a907560e94000803f00720fdc6a18d070932019c6d4823d075e14c46ff93671b7613846df8431098631e2004cdc710f6202c9d78d7510e600246e78df98abe37e2004c7451a1636dc2b683c70e3e077c1d483ab252e0f7c1ec8d07000200fc00480670b9a0fdc6a1823d1b5a12642988dff0d0e4d9c6dd84e1082e339a6fcc3a907560c2c37c865d0a6208dc11e806704f537c62af86f90cb9368e6858db70ada0f1c1d483ab1b2208fc6d18d0700ce173411e8dad0a4a14bc6f8887310f6) (ReplayFast.packedGroup 6 0x373c3ca8a89155635d46128d611b7e12240868dc309ba0bcc17287d71b7620fc261845a9557040c021813126520bca544ce3d1b4e002418c83a707520e941ab8a8918451e5671e8da70f2a2a261b88db08f2b0e9c1d48c290ca6309a27dcdab00120c641d383a9074a2a2427d8795185e309c1ab8c45155619346d8838d188d2aae1a2830e8f2b36ac5448d7509f60d1418780090632120c6df8617021a05cc1798d070fae20fc22c849b080e36da27dcd7500120c641a2871907521c8c27d810d1b7e30946e786a50d122aaa27dcd7500120c646a88d711b7e00e430b82f30fae20fc22d8d61074e0ea41d2814109f62a7c55089b714be06041c587949ae3002418c8d511b7e185c179955f0fad35861d48aa69aa3002418c8c251b9e183417987cf112e553268ac1f328a130961d48483154d2a265448daa8eaf1d5c4064a8980120c646d4816d09f70ea41d583a515422a2416989b68563087428e82f282ab05541588db31a8613ec6e78309060e35d46d68db11a2a30946d38d511b5200241d383ab074a0abc1d78bd917d62c241c7865917e935466ba804303324eb253ac043074e0e941f0880d100e1e0444081330bae06941c88a74984b010c1d383a51c7638f47368dbb1b9636a42d68433075e0f8440688070f02220409985d7034a29d61c78dc31642314227dc1552aae0ac46a18db309f61f0c6ba83a707520c0c07e8dbf0c16146628c8637008629d440483de94eb010c95a883d0f3f5564098451980864e7a27dd5571b7e182c29b8e6d1b4e14646e5879f14ea18e444b883708b613049788dbb013e16cc27d4a758a6e39b46d383010a7a00241d383ab1b520abc6d886dd1b8629d404f8dbb05ca30941c6839117be13e45834c25874e0eac1d28bd917d60e3c27c8b0894eb002415783c7040e07f41d383ab074a29d45ec838f161206f406280c71aea00bc021813300aa1d0c3bd4a7580120abc1d7838d072236b414083050f8235d43bf80430265226e1d383ab074a2f9c1c68bda8f3f14646e59557001e36146ba83051b5a36c429b8e6d1b4e36fc305879f0c6e39e46d4479f912e01347368da70e3e077c27d85b31b76029c1728e2f09b913ee94e8e6d1b4e13ec00445198a6e39b46d395571b7e182c00485b10a32003c6d886db0c72225c94e84fb89f60a1228cc5371cda369c2d895571b7e182c6d886db0c721e7c44d883f1102116c28c932e8f3f0f1c00481fd0f3e15cc2b78db7080a371a28cc4c108664bc46dd44fb855e36a2158c1550562154c6d942b182aa555c1d383a91b66373c30f8303061203f46df8d75008615242a785170a3200240fe83071b8e350c6e58dad1c7a369c158877b106e116c26082e51b76027c3a1805b00c2341c2048db682ab00240aa85570aaa399418383091c66362412180411a2a55aca7f41558012055427d804514ea30946b883071cd23542612c4fb02aa29d469f95571ac2011474b80090482353253aceaf0012309433f8a75287e090473e83071c3129d60229557074e0ea453a820d0f5e1eb43bf889d0c6e181418180fd2596559a53ac045001207f41208a7511613096612943f1cfb39f40044c2587520e94612836ca4eb4b4ca8f8210984b01146124eaf9afa011400482412851345607e8d149d570e3c6114e979d2e083253ace971c2113ee0aa8a751cba355427d8d889d3b09047044e978c1604143d387af0f5a20dc3bf889d08b204c4259863689f70104aab8e53020a00241d383a91c12090410687af0efe13ec6fa80a51cda14dc181801925960322748c60b258513ee0048e0904820104aab8e53041a1eb444e87a7106e4a7408281fd04fa0abc4608e4f09f6182caad88c489f7029c1e98e092aae081c38f83a703be0ea41d583a51cca156c30f83071c8a0a8c1818e3305ca16e400c83af09ba15040648b610df2167c27c865c82ab002418487c30a6e14a418281551aaa38cc026824304161e9c94e8e091cda37d400481fd0e320abc15188c11c9e0b9405385dd09f6032273ec2410486380a0aac30505ce39f40aa4e8986960d5c5444e7d808a51bc4574e7980120ebc15794fa82ab01140048e6902a939b61d383ab1d4d39a612194289c8717449a14e1d8d0e18da53aca75008a0024123954294eb0024123820b1aaa1e9c3d687b3113a29d468f8e431cc2553c7308009048e162410983a51c3a39941838e451c66382413983af1725390e71e8df5001215bc1238e09055e087c03084071c9529d63d387b31aaa00242b7824700b6087c53a8e611c7a37d4720c2af1c1138f61d383ab0b763a9a53ac009048e15bc03b87a90e921eb444e8a752a9e164a53ac5890012084c1d483a51c3a3994183827714ea38ca70ed5571ca6182c9698e449b471f7c3b84d91898610926c6c20b0bab4b5c2ea4d5f8d1e165a69bcd4b1c76357a67cc5f30b2521ee2b6859486e7347c02e8e4a86370b5c16f8a8c82d318749b141559c860c2470e40d5874e0eac699400981aa0ea41d5815500124a84136887b1a6e05a46c6831b008a00e4683431b87520eac2bd823d003e0054950826d074a36446d48dcf0ab60c246d58db1075e0c6c1b980c9037a33e45f382d718f50dce1d483ab0af608f400a801f06e533e61d483ab24ea080c38f81df1b8610f42188dcb1b760b942dc84dd0c3a15021b9c3a50192)) (q (ReplayFast.packedGroup 6 0x1f5a1f3c04b00a20f9c6d38ede9b7f54644204da78c16012c0288ecb0aaa00c43be87ad113a102c31b86851db50f9e0258031020a0f9c3058da71dd637f43bd88371b7d38be34284b49bfb068495f4dcf8d82136265ac4c31969369e2aa8d4f83f6182c08288c51b4e22c21f3c04b08163e1477d8d4f020a0f9c018801b0032005c1e784011ede126c7178f6f0ada152c0fd8105079a113c2d685370b763c546fe87a7253a373c3d1934b1966185c1b787bf06063cfa717cf6f0ada152c79582590d563dbc24d844f106e373c22c8cb30c0a12a433b85409bfb152c3be4dcf8e8a20dc1f88457082e36dc7bb4dc383424ae43be4db78b7210b26a7c40b1a9d369e3d387ad106e2274aad4d4f820a012c0188da70c16353c77b8ef90a8e370c41c88370e92225c6db84011dde15b43428dcb8c66371e2e885909b6f012c77b844f080236dc6598685095219bc65c4dc38c1636fe22c8db78096100424d8eee9a9f182c08285551a9e3e0c9da87a70f5e1eb441b877f113a116c95f92d10c7213040cc92d91efd353e2aa860b020a353c6db8f811b761e9c3d787ad106e1dfc44e845b257e4b6c31c4dbb83f622c26dbc1fb03464afc95a87ad116136c62e2842e9a9f15546a74da78096369c7c34daba87a08326d3c04b1df6041401893b50f5e1dfc09981a11ebd361613290ae9aeb147c21340c1813610ec0604d6d84ae40b26b4c25f1bf9358e12f860b021a38dc6fe4423813616bc2114d4f8c164ed43d6889d01b1352e2b68d4380ba0fd269fc32b047534de2b794c099fb15b42cb4cf996fe0e2c5c644238876108a67bd33f276929d622083e08fab1c6c38a87d38cae1bf23dfc67b24691ed601e80371d791e86147819107010ac608682f505621df236bc04106e2040c14387bf253a1f543d382f50a2e1df236ad3bb07c10a0e266937a821713ec441810b09f605546aa8e210012362436a83191c66040c0208e450dae1df428a85170aa2398471e8df506e253fc17a82150fa61ef414146d79c8a38846c4810300821e9c3d787a9106e1dfc3a481330262069472b86d7062608fc081800908f6394c30b845902d612cc68f826f046a4a1472e46d787520e941b6865306251b560048e9d0206010436a8e651c8a082408187a70f5e1f3c3bf82f30266185c0d28e5308f6395a36ac5550c1a083417982b18f9e1e9a10ec2b10f4e083428b851305e61ed410e42b18f661f3c1584615804a0a72308d42b0eaa1fd21e3c1ed28ed0bae08682ea8737155c178c0450ef90bae30b845a821713ec0858e45008a155ca378009041a0904702410b89f6055400482f11aaa353c69f80450aae040c3be87a70f5e1eb43d587a90f621f3c3bf880b0fde22043a4830d06260bac17a851d0c0a042c6b6839b0cfe1a746b4824726a50e6e2af8df10cba358c36881a5072d042e3e7929d19ee042c69b843307c10bae081813306e234dc6a58103078e0ea41d583a5034a0e3c1c58d6306e635b437c8c3717ea0bac10c4373886616bc2eb4219801207f41d383ab0432085c3d087430b5a025414e42f189f605544418d890082388467e8009061a0c4c1b98d431cc215443be87a70f5e1eb43d587a9253a1f3c3bf88810e92042c6fa8e6d0a4e14dc704865d048219fc34e8e5d0ade33e2085c7ef068a040c004839b06e216c430a82f505e20a0c14386d70daa184418e82af056a0acc04e886d14ea07440f4810a9a8738f42af8df506e238240818009074e0eac12082af29fe2d7c3d383690f9e551c32e43739b1200241d381d903be0eac36883731cc238f437c8df51cae070c1b881a51c822c1a1b9c04119fa00242a8877d0f4e1ebc3d687ab253a1f3c3b087ef110218546fa8e6d0b5a38242e982410be63974202841106e6374c68f4615820600241cd83710b620a0c14382f5072a0e5c17885d3056a0acc04e86110c2a1cd40cf831d26992aae00782f48307174462a410b86e21fbc1c981f10e5e0ee43fe87f503a21e94085809d0d66060a53ac3a7074a04ac1c88aae9107155cab1471f8ffe22b227dc1551b66350c27d8db11b5a36ac53a8d750616373c2a9860d0e3e369c71d8e3d1cda36ec6e585ad08661b6c9978639113a220a38fcdad0616373c2a9804d1b621c7c1d3871906e22aac07e810d1b7e36146db81bd02821bfc6354db78e3207640a2847d0a2136161d383a50dba370c0de847d164a0e446284aab86e2183417a87d70fa61f3c41f87bd112e18e436d86dd1b96370c9a28dbb05ca1304266845b1b7d29d66d88dab024a0c4c55581990086040c099877b256a1f3c4048a751b4e0dc417a8d718a2e0f7a3f6c7cf0fd9358639983b89557040c6d88009074e0eac53a8da706e22aac30b8dbf1b520abc5ef8b0708f606946e14c258b920a8a555cdb1020629d46d3837100860f1c00481fd074e0ea41d582f50fae1f4c3ec877f0f7a2aac09993451b7e06946dd8dc3099a11ec17292f1184e2f7c6e585ad0432153c3d04a759c7638f47368dbb1b9616b4219854f14e92aae6d8880d1082116c2608aab184a372c6a8c54f07bd309626086f905ca370c2618dba955700241d383ab074a2aac6e58e3d1b4e36a41b882af17ca2c1c1c88bd89557230c21993111b752a2605384cd08551e5629385370cb913ee6d580090632350c38f81df09f6145c2a785531b96) (q (ReplayFast.packedGroup 6 0x214c437549d8aea16aa1bdc37b071e05e4a4e52df806e4b7c6b4564185fe0e12b1dc35d044658eab1fc71d0e421184323862aac7b01340a2563b85f60cf2b1cc3d507a212a2a50c15f06864aec45bc20707aa18a42a0436186c2528411188b6ac6f16a4354563586ca0ef2b19c5010dfd58c638b87210c820d7c35254ed842653b2b17d0090866403ab16c461095158ae2a0962988c24aeaac6d58d04c2537ab13c0e303c9589620b8834ac0712bcb0184a8ac475024a2d9448ac431acc0bd86e527db4fb40d6561f8282125ab0ec25904823c22b0dc2650496095c845474b8e96030ab0cc34504f5585e012802101c5585617b92c4ac27057c1a1561184ae4032b07c22304e558363db8e3ca9670e8433494b329d9582e17b8312ac13074c26e4c4986ae0d24624560786ba0c52b02c4fd092d580e0ac8474ac03088caffc35d04e557f617b9364abf743ac12b8f66abf30bdc9b281db068557de0a595808e8f1d6c3a355f589ea137aa7bc7df064d020ea7b8082abe715b442155f180ba56a6ad4887aabdf044c0b055ed87c6196c2b24f6f806e3dbaaf5c11d03c906e60dc8fcf1f8e10cc7e452058dbe1b6c90255e99f063dcc21d8ec6abcf15cc1fc48c38866230aaf2c195031a11d2af1c10508b1578601b8d6900ba4b7a6d5cdab10f5379e6f3887aabbf057c1a055dd86ca0efaaa5d54b0f5538f62b98e3c8f971f2c3d4820cabb707b4aecc391118d575e42987f68fa71c7438b87d2abab138c0fc55d380020f82ae8c4b3171d098e13182492115573e1ac8ac6ab9b01bc11d55cbab963d341268efeab970994125911ea1f309841248ee09f5343b47d4843521f1568e5418bc709662ef2880d5a321f243b42189100ab9301cc11c55c79dc2093477b55bb80de56eaad5c0df2b55543639981f12a19571620b8feeab871c5c39086a8ab83101c25755bf8cca052c9a655bd80ce01941a14817a72a08ea3e0c7610f810f7621983dc8f6f1edc40b92e4ab770cc411d55b988663bc2adbc43b089556d625992e4aa1b535ca8683b4ab671a2488355b18e8a0fdaad6d5ad201956be01a8eecab5b05ac77b55ab814a0b0a35bc6b708495676ace88a8ab534d7c04355a7823611daad2c7170e421a82060c7690181568ead190e9086e4392ad1c433087a43d2ad0c039010e4c5698a83dcab3f06241c2559d911e17e2acdc2bd0bd55666acc90e508763e72accc44108663e82acbc60d26695656306810305e9564e2948525065634fc01083028e0b080c382474d84021d326c6c5511b190ac630b82b099ef00f467b5501aa0e5402a7ed34f29f9531e28394c6a85f0b5ca1753fb83e64fea964c54f259138762a38e1caa931524aa44f7784ae3dda6e1c03d1b8520fe2a2883e9af701046bd416f8bc605ba9fbc73527ed55de2ba9576ab2300f4106558f808208329d7c549275d37f601d8dfca65f00fc99743738a9e0dca6ecc3a31bb1533616f94cca4e30384938544981ba5122a04c1812811509e0f99426aae7155cac7550582b655ca69bc2531a6d1ed602287b4a8f719cca82437b871e0deaa15c1ed28554e360fb947a91831ce49c6434f83fe2302168c34f0cca0b42a8bc4832a2d563e02283e0ab1b537c12a82631ded562e04c95898b620a12ac3c55307bd5616266842ea96b19eca5a55838aea15dc393557989f255e2ac0c665064955fe1448e96aafb029405082c6aaf3117cabc557b804a00640dd80c8aaf3062c26e55778b6a15642a0415d8e4a1c840ae84af2aeb01b40f2557384520d02ab8d4df29c7098413394e2aadb0d7c1b48236aad7040ca8c421f8ade087aab1c009048a0904688490184060f442c2930091ff23fc4808540aac307b40f981f11361557eaaf843d0866487aaafd211086e4832a5fc0d30bc211320fcc1f9297d556e30f865caab31cdc350554f8ca61a9a95fc041257d553630682f2aa8f20dc22c5543893654a2a9ac61d08ed549e1f585890825546602092b904194cb600083de916307ec458932d1181544e40b87aea9f705ac9be54e7a65a4d12a60c56324d1525e95b9450a917011ca3bc0a5019151be092830ca8a3010409848af8f4e22ba65ac4311969513e02d94f8a62f0f5498b8312a8831a14319543b8e8a4b926f1c1ff0a8a378a2c8c5cb0b2150a6a4583e0a5c7016c9714867807a219a3b5c76b01854f269e48804906b20d4225474d87960bac086874ca82f4e4c209539780a24e5aa08c54b259d0bae26182eaa7931d242c8474f8e9e0f6a9ccc745106e116422b851d082e0fc295fc60b25b64afa666ccd3096633323a6c83d0e994dd69638808a6db15849db4801901220029a5c5e101a64d3295ec2df25794cbe21f83e0a65304c496dd3990c714b660a081c2a5af0cfc1a082fb04561502966c0dd28814b0e25b884710094af639a85e103e64a5e94883b88e971d9c3a55291a7921fea91ad4130dc93dde01980ed1edf53dc0464f1587aa4c5a757c5b908513a7627580bd03d61cb41c882df282251da74bc6cd032a0e1a73ec391071e2aba73cc51307bd001e2a98897113e1f3c405800707bd39b639786b3282d39a6a1d944e9c83080c1394df387b2522c2ca483f84ca37ca06cc54701b11e7e3bf883f0f3d38f6030821e9b23026c21c8d909c6f1e9c9da43e787ca0f9a6d3c13308b620dc3bd47d7907e) (ReplayFast.packedGroup 6 0x5b62b8bc2f71d89566e2bf959aae133c648b1825322152dc653d8b8906922dc2898cf2904be42b2785cf0b226244141228f829e175c2477c82471e155c2612f9708ae2b15f42f545fba78e17eab89d71127a5565e3429596ae234f1cb6a561da1a610d486b561ba55a36daae3d61b2c3a571a87dd0fb069e42623e0c7c1010d5c3e117836cadff5bfc1b6570d8aa6441ab85ca7b17460d5c5c45087a1ee094c8435709a11a094c8824efd84b63bf2b83c10526f95c1601c9596ae070c54b69830eae030c54b7fc32b06255be601b808525ba1df2784d6ff1e123bdc77082511dd13c26b7c825d04863c22b7cd6f91e995bfeb7f8267049e096c84556ffadfe420412990ccadff097c122911eadfb153c2a49104adf7152c2a8855724815be61238efeadef15bcb7ac24710855bce01c9334a63f4c7c2aa855723091f4e2ed87d2ade3182c3068f36addf183431c56e9809a11f4b4c53a7a74e3c9cb748ee4a74f5bbc9d3907eaddf097c1229114addb3c9c12e8ee4add705ac8154cb5a04e40ac8118cb520515ba612f82471df95b9e875908504a63bb2891c60b0c713c068918f5b1dd6091c7805123a24643741299082a247091412f9122adcb2e0c1c58b00adc71934aac4aa586962a92b45c2072d155b860219334ad5718a4b5556df80823b52b6ec55104194a462a7931c8daf027c36b4c2d8e6a4a449ea4b1f86a230b24abc957163d297e3928471823611c24abc35714bd23b64768956adb7196424656d98e6a0ee2b6bc557281d253e1a58357154523b64768357129d5b5639a85feada704540a256d18f2e06a22fdc7350bf55b3e9e393d2a5af0d74b2392d6ad9b0f441e78412ad97048424953d989ca4f62b64c6b502f24fb2b63c28905fe3b12b62c6b302f613a426353eda7da1b9a58fcb1f069229bab61c30306255aee14482a2ad5317a4b5d86452d515aee38e87170dfa1f4c322934e98530a24a674b5d95760d24614495792ae241a594cb5d071a0e445944b5d96ba0e2c638523f95da0d246255239926628b27f2c5bd0851375eb5d82df1bad047e7f2811f247e110c21f9238ad7f13dc9e253d98e5e0e34a0493d92a055ae62598c98ad6b0814150422180c20882b44c141038d59ee29496aea8c7113c95d4a138fce518a499c93313a60e3c50956798ba2540ab30c1d50a2138ae27e86fe8aeb15d415596611c564cecb3c96af2d2e5ae2715d33b1c565a5cb585661acc215d415596b12d2e291ab30c57505564cecb5896972d6a288a5e7c645062527d65e789f4ac4b13dc9f053a98c8e0c041894e41808e0322674d66118fd274627584e719d124ce1c6839113a115d6b1293cd2c4a15d438b81f503ee24cc06280c72d6239041ae872505460814b4281892d1200bc9b782752cf64ea2b12d6250e2e58d4b4b96bf2d8338acb5cd6b919215afeb4b87172c6a5adab4bc71d0e2e13f4b4b56bd83e207a44e956bb9bae0b4c60f56b985a63042b5bd6b7144558962ba9624ad67101ca5a5625ac4a011cb5956b7948e5ad616a89fcad67032405282a32d6359e4b57c5b50bb95a06b408a2cad5316d4b3bc5db0a813906720872129ba09ec13980672ced2f3e5e782df2d515a2eb4f802ea7531c94b4593a904795ab616a89cead57048423a4bcf979e30caa3bd477054559a616b8b08abcf0bdcb3483849baf328c16b8bf4941f0184af34a09855e58324faca0913ea283a508ca111bae0d5c1a88a08942328ac4e4834914212f3e16b8bce956f1acc35a8ab6ad530b4c5ea49f585aa27d2b53cbff05a631eab40ca0705aa295a2bac5752d0216d42f556818aea5a02b41cbe70ba22fd29b5d68326d627fab41d68305ae0b4c64b568397da0b7c60b536b944a0b54527526bad0649ac65082d3183949ae935936aad075a0c52a431bad4e0c6c4dd82d513695a9e56389c705a62a62b40d6810bd55a0e9358a2a804f045c246401b8036009c0645625ad06351e00a8d46955f04dc0df4a9f8a12589252fca630696297a4bbcaaf06962a7a476c94f069623b24abc9770692255ab52c2f70f415a8e2af85dcad43191417d830ead3f1c94af5c1192bd55a7614780b2ad371ccc1da4b23871a2c8a632c38b18c95a6608b8144ad2f196437f5695886a418ab49c7b31a6d4a361b8928cad232cac2e88b36ad1f0174970c03725c154fe554834b158d3126624953ead1b15442f6568b80de59dab44c71d0546536cb4256878ba231f2a6ed50529b95a162df829cacf31494b3c568384ea09ec1ae9676ad0316fc151567f99462ccc1c78c54a9b358e4a6c56678c3e599ab3ec20505493fb67f6857d082559ee2ba857f04e959e629385eaab43153cad056778e4a1c7438b966caceb16f42165673814602840f256719df61a1477b566f802a005c071566da6e208f2b35c2f726ca59a60ed833eaccf22dc2495665804a0512b31c17b03a159862748c78acbf13f40fc559f85fe567a4a7c8f106a2253ab2ec8d506a22332b2dc5e70bd21c841ea88b7269e080c1a1565986ce0efab2bd4492cab20cc3fe446788ce18aab29c5310a6e17aab21c50928121aecb2147938a12052c3c947ed8fda0e5a0adc33f067a056c11c56519ad2544ca99446188c212b2b27c1d307815676ace8690ac9b1934352564b8312592617b8384ac8f080c103833cac8b1c7438b86fcac87))))) (q (q (q (ReplayFast.packedGroup 6 0x38c4727809b07520e9417080bf034e395c10e8e2106323aac00483a9074a0b9c18c953b186d0b866d98e451c6638241d7803d00120ea41d282d7043a388418c8c32843b0c243e18e650c0a108210dce09001236cc1208e4504260e9c1d583a5155637d471885bb053e393c14e8d550796026c10e821b1c660ebc5b0821f84e21044139421d807a002412083a703b20eac1d28d89270206841048b09160e0b8416f8b128437355401e8e09001209041828e21043e082410e87a7001a1ecc10d421f9aaa00f47048009048208243d387b30f9e0ba410f830b0c1a3992174c009048200f410487a70f6638f472582e92ea6101c68f42e18f561f343d7876905c20e2c05f421f9aaa382400483a707562d7c17a800d043e39741378d1f01da27da555ce09001236cc12083a707520eac13e82a1016a05540858e2106e22f3418c8e33061639942aa860d04161e9c94e87cf15560a02c03c4091c95601600482af1be9600eb3b86fcb00316c42eb5749ae923e2c0d28fb2ab5303b4ad457ff893654cabfec1050c16116abfdc5612aa55fe60c781229bbb152c12f8ddcafef062c0fb84f703855fd633784a8afe7193c31f8540afe30eac2f48726afc7187423f865c8327064cbf157bb808e5eeaa4fd49f0dc95fbe96296ab25750edea0983b6a67f53fc0208103267d5fb61ad83beafd3065474084732fd15fae0ca97e98d9a0e1238fc71f0d2114fe296853f0cb95f9e2ad865cafa70f4c2af97d2afcb01441f457e3831e00baa0ad41507695006a3983b49d030654a004d599ab20832364d6e91d011b1636286c90a815f862aa86dd22455efe2a997beafbf02bc2175665802e5992beec5770ce61502bedc04f014e0322001c5090a0a000abe3d55d1a495ed6aae97b52f8d5f662db85b909b15edebdb97bcafaf35a46e24dc19ad23702beac7b1109d5f4e2dc8540afa300fcbd6881b07c15f3e31b8847113116ce6b48db4813f1424282809f0b66109abd3d7b32f4e5f02be6c73d2ee95f2e0108144af933a54b748d9eaf8f141c71744218d12548a001c8130e8a207c401842100060f82bd6c5090a0a5eb2be2c80910965ec2be1c47d26f55f0628284eca7774eec1ef57bf87be4eecbdec5050a0e182c22a57bb814e00ba276c6d909d95ee6283816b096e5ea4bdbc83710895ed64258814af67142428285af083d5ec60b584b6aabb1424283955caf5f212c25b57ad81361082bd5c04307b64eecbd4c5050a0e041422b57a7901e2172bd2c117005d5e8e02e83f2813b4a7404e828702fa1d0abd0c61705e55e7e39d83bc884b16bc212579d8f4e35a2bcdc8192f331ec46b457978db615342e947c981ba1f22bcac3a90ce21c9abc9c213059136c60588db0af2349bc11e578f87aa118c9c755238aaa548abc6d07720c610c4838578b81c208eabc4d2a70f9610b2310c6250c421c9abc3cdb7254e1f2e06f82c685c71f2c17157858af608eabc1c1e903d626f2459c72b0d6a506c45986e4af03186c30c8726aa9b1834086954d0fae1162bbfc137027a4e3a9dfc0dd277d5df6336866b0a8159de2ec9676aef716a41b4827aaef317842ff53cf83e64f3abbbc1f301a61cd42f093bcaeeb19bc350577383e6020416c93cfa79e03e2b9cc2df2db15ade2ce85a326014b6e31e955888db19bc257408d88da1382045c08d0002022a448c5531122183496d49e193c22da44f782d317254456b6096b684a35ce488a825d04a241fabb8c5e127e95dbe2c0872693c35dbc16f82d513c15dbe5b082d713c95db639e8510aed7541c017938f00ce0b22bb4cb9513e20b7c5e3511f8482095488f5535892e54d4247575783e60eda3e4c5e5288e5d5c15c43a38a120e8c2f287c905715d9e9e780f6aecb010410692b702555d8e2c792bcaec30c54186861f06055ce68b1973921395d7e2e08428aebb3c9421b8f20aeb73a9c15157598e261c6c350575790661f1a9fac73527ea0eca09ac1052a5d04be09a8005025d5d562ac852f0b6e1a7c2d5575383f6091402d87518ea20822ba8c2572e7556a602e85f30a8a0994ad4574f8e5a540a264c4170bc21cb42e884e50d6617e444987f310661324ba6c1cd08955d2e082810323712bce1c68af2ae93068c0d39020ae8f15842ee54db816238c4a6d802e989f2cb4627838f19155d1657a8b97071e2de25adc38d16b55d0e8c08fbd086a465aba0c03507bd4afe2aa92bea9970b5ca655373851e4dcaacdc5bf2b355bf62ab96fcadd306f4b7452918b924a42b5ec1ef2d7911863398460abeb1b04afa573f8e7658d2b1dc6752c7557de1a895f6ac5b19ccb1654038bca500ab9ec0392b0d5cee2a89590ab3f1b1cacf55df8cf6577aae4c5852b915b362de92fea8f70564a3d48358a1220d23cfc1050f3d3fb6b668feca22b445412190aaae73091c885573786a60d54571572fa2ca45642208fb0ae175c2cb9b972f18f95cde1aa8359157d5cd684e888322b15cce344868f23555cc62528476ae5f0d4c56b572d95ee2dec1c58b88ae571a149cf5729815a0dfc08e8196ad8f5b1c9a7572785160a82b92c1db09b9201e42f8806a87750ec401572397be2fac1c58b0eae432d7c577838b16c15c7eb0e8f9aa73f154c021939f0c755c768b9971ba13e091c886571983da5c42ae3c38b157117ee2fd96d8a74f571c9d35711ae22) (ReplayFast.packedGroup 6 0x4744240811707d214a48e142839042102c29093b7090e150c29385290506164485d90bd23ba00f424d860b115e20dc22a84c10851164620685211b8e004485f8f3f2f365ffa008c49b0ada0f24342860b1b96004400683f7102a1d14408889d10e6148c2c886329b8f42e479b8ddd0d0a4752290c45b1b8e151420684011e6640d441091cb216a1a1412f8d690f5a1ea444e87490b36174494a445b8a42116c6e3c40b0802472222dc44308b61484797803b0a8a10342008f331b8e471a797cf2f08f25a42797c4012389148622d803b0a4211e47978f3b23a610348a78f36a3a704146e5c60b0ada153424d868508b220e441b8749112e372a79dd0bb025a102c2068f3aa177102c8e94f2f88b6148423c848523aa04b42068f3e8a43116c2218f2f23b211fcb63852123a13cbe22196c70886017485d816b0a9a3cba8a7d5a9229d04b60b58105079a00ec096452182d604141e6803b0802471c096c05d09365944290851d07ee20643c08763002604b405b8084a38f471c24291caaca305ac082803b00ba126c22c965110815b1e2068f389e5f36ecb7c87af017a1dfc0974dc78d0a05ac755445b8876110c6e3845b003203f401283e90a4e3cbc0b58cf72176561485b445b88b63cbe6e3840b08023cbc8e990bd02d6041467b4f2f807605ac79790b52172017424d9533020a2064b28c7810ec604b405e808488b75b1c22d8dc708764d8c43f84992ca15b1e22d8dc708865c348e8936309325b1ab86d6c709365a4620091c681731e9c05c8742a3874d8c24c91c310fe5a4485d51c3a38642dab28d0b7081610048e691c3aca2470ab63d0bb081610048eb9691aca2471ab3ecd6904be0bb617687aeacf35e6c6a5445b8a520fa400b85370876116c205842d2399116e6e3816b0a520fa400b85370c0a10ec2218f2f217642dc2178401098242d422d95852171116e082845b15ce5ffa797c545007635a412f87af1ede1dfc3b080bd011200340964dc7888610347738f390816100479d8f330ada371c732801908863ce42a8843b1e6a598c79b81051b863cba6e3cee70aa23cfc9da86850f5a1ea444e87491b8e18eab31c61d10ff133423a45d781a607b41ce85092e724af43fe96630ff6223c3fe88330eea0b7c39a81f32ef217840698545089603dc2d780b70bae21fc2124d0d82963434afb542f83d602f4a174a1389d64fbcaf785c90f1e284c15153d587164f52b20c34905aa5c42af7c179071e06baaf0c25f2bc1573eae789f305be2e5aae7c2db05ba28b2157c2af2b1555060e19551037d54e62ac85dc9c6f54e494e8e36aa77121cb3254a3a8860c0a97dc9c915d20b7c97d4e438e5a390a97dd33b15914a6629485dc9dfb0b7cb8947d38fa65b1a755c60b020a5502732c4851cc3158c1f44da798922ba20e5c1051b86145c6d340fb80925e9207ac0f5039603ea72ec3a102961e32683c0091a0e092c6d446318c62173c3704e5783b60e121e3c72f02f613a41e34e5381a6542a727c1f305be034ca5194be9c9719d417d83429c8b10cc94c47e987164f540bc87e886d71cfc1b583bc9c671b1cb204e218e5a59e2704d303289137f612182451e3137d677e910a9b671c7438b958325f5363633886a888df133c23748f991f223d40174d89821a5e826aac54b0415347e2dc842e9967167c2d28540986757bc0f24bcd875e59f25afc5570a9647ca555c5492e19226e2ac84210bb91f361aa95ce8f872ba41a98ca08bab338c2598ae48a772b3c65984b31971108629785270b550ebe29d852d0bb90ba629c852b0bb90b8695d927c846b52d4ae495de843719c419f421985f20cea0fed461037d03060fe82a31b66382410c8d55018203b468f82e1046a0eac1d38e311c9e07f4730843b0b5e0024b9d821b0f4e17cc3d98e5d1c7a601a060c0c105c3382400482411b6508d61d583a71c62393c0fe8e610432355421d8e0900120ea41d28235059a0854615423587560e9c7188e4f03fa398410c8d55087616bc70480c105ae36cc10dc5510baa5cea060c2191aaa0eac1d38e311c9e07f47308db32e7600f406087ae843307f473083ab074e38c472785af0796382400480b502aa39146d9810b1c4209042a8820b0f4e1ec43e7821b046a10dc72b81bd2916347c01b96e91ca6185c10c42359c12002412081fd1cc2154410587ab11020e9c1d28d8d0bae0b5436886df1cae06f4b48821d871e313210dce09001236cc1208e4503fa39842a8820b0f5622041d583a71c62393c2d7821b1136175a10dce09001236cc1208e45016a07f4730855104161e9c3d98e3d1c96042c1d583a71c62393c10983a5086e395c0de97212916101413a41fd9c8a38241d383ab043660142dd829f053a355410e8db3007a6014004824104121e9c3d787a90f621dfc3b4874905c238840fe82350332069c72b87cf07560e9c7188e4f07965994185847d1cca394c2aa860d0433043410c97a0846b36cc01e83ab074e60147188e4f0136002412080bf01da0b5c68f84111cba08d42b7859483fb0eac1d398051c62393c04d83cb001207f40ec83a9074a36249c081a1020602fc3a182d3042e2c62170c3a7075255541828e531bfa362210ec3a70756382410d98050b760a74012829f1aaa0ea4bb08e09001236cc120803d1c8a38cc10487af0ed20ebc1d383ab300a)) (q (ReplayFast.packedGroup 6 0x4e1c0d6895f1d02267a0d6c1ed02f606b2b09c6b30e5e1b92a2dc67129e950ce12d84d48dab12cc4cd42eb808a155c21886d505d54fbe338833ca50f04341b882f5250e4d129dec1890701395e283850508b923b60fd803d013650ca1e1c3c311d91cfe39f83bc86770bdc19e833b0e36395a1eec54f07b94c562f0897ca4af4b541ef4fefa62a02226e7c71b0e261a924bdc7372c9908862b9822084a31c6c37e424d849a09424bac6590e05127624e84c692b713d44ad49738e62034c2f082dd0b1e4ef24b8c0811d6d25be1e783d50282123a26cd33b09b125ae1e783d50ca612324b4c17b1cb9256e1e983d51b9d1cee39d964f26c924469ef945b117d23c605e95ee91af0bdc18744d992d2235c4b58975005200741e983d52c4e256c9e68911019223c44b986c109ea1362478c8d7017a178406983d107a60f5420b817b1aba20d44788147029a12ac4b8495b92d225ac4ba897b05d21cb42e8896f12d2235c014801d07a60f5448880c909d602f49f78fef12b6105cb09496f92ea17444b583d32ab625cc20b84e524ae13fc4b7555b89ee556ab15c77501e9589e0f788f0ac273a044b955a983b607540e155998cde58e2aadc18b2959540e2f0898aa943034c4c5505187a20f540a5814d20a1086e17b821aa0a710d44bf505192a61efc4ca504fa09e414c2619050a87f061409b81c29f5356647d453ab86b20d5456551cba3962e829b5c43524414b8e37b86f10e4d4b7e2af914ea54b194435352958c4211d28eec2f7068547660c8969c9fbb0e34a814dcb8e7a1aa2131c2631f4200fc8724263807a01147ee424d9b96098c12651d5899e1b3a8e9c5b50b6e1c9a8e8d6732c4d473e30e8312a39b3cdc1e04d198a4a34628e5cf3b05be279a8e4c3fb238f19eca50503ba0760b7416d89baa38b2e545c2838d1795470e25989eaa38319146f651b994ae0b6465151b585120a828d8c2db1445453e9a785410b760b1a81ed03d150544ee39b86a896b719442b24b27acfe2d6c593839118dd2d6e1c58b5aa17759d485d511f85b60b6451b4f3b943e3cec5c449db93b60b4c589511b826e0c4a876d36b24d612cc18d50bf83ae1c5c16350bba54e0b1285cc4b319bd42d614682a2a07b271c16c8ac6a07726cc53c82df150540e630e8474815702a405585c68c935becb7e90ed0a8a43aa31ec63d0c92150252ad76914aa0b7416d8a2a94ab295416c8ca0a06f291c5da82d9192140d616e82df171940660ac84ac9e675a9c51b45818b0219bc1ff40bf8a6e02fa464c3d107f658aa166c8c9059a3cca79dc2dd18f53cde0eb82c8859b0b3c1668a289e67280c16c8bf09e5f556c1864ecf84b2552270fc3d107f60564256846b0a8109366e59081049a43326e5c259223d371e866868521a12b0e30e97d2915f04dc0644885818a59923e0c2ab0ed302941514101833604040994633a6762b0a0b2c16501fe51422c8c25509ab155ca1f437b8df25a8a15ac66f09590abe9d5812e821f19ecb094109899a5aaa075c2910d960e2205fc28d25e5021e1578885021e1104859914b01d608fcb9d87af0ed21d843d3929d0aa2043c22081091e6200cc21d91b7088603b47bb808725c605cc0b581710016446c8d880bf04d64a9c8de913b0be616c4a9b837b0ba50abe087844101d608fc157410981d608fc220810f080e10448da91bd0ada042443e82af8f625cec85941098a8a08fc2ca85f3229503ae6e58441021e03040758f31056a4dbc0848017012504260878441087646dc216810f088203ac79882af237a10ec8db852f0b8a44ec084911b27ca0ab4ac5929d0f4e42cc433914a8213110408782af021246f215ac10f0882110c8dd843b236e0ace26a80af815e10aa084cdc7229503ae1578dcb0882043c0608443237610ec8db807701d646e4266845b0236104c2158429015e14dcb9881e481d7110408782af237a22bc08784410b2247041e6844f00660abc8de8e1f088646ec21d91b7254e44ec17081ff013216c488d825300b618cc94e809d0e86562cba58109056a0acc819848921662e9c96f80eb106918ce3d38d69216516461e6844f0882043c15791bd0a8a10ec8db860b0b2246d4953913b0d0a0b8488d856f04a6378c95242e185c24e4a2c8c441021e0abc31991bc855f1104087843b236e4a9c08784412276452c0878441080a46d42088f3100ba00cc07682af010e095c85942af821e11042088f31080a46d402e82af223615ec076809903fe0f240198dcb0182110c8dd843b236e1d643ae929d0e861d9c2c8958b2a6e03f405f82ad06de066411c806f00d6079426a8196855f03b4019824b0f820aba6e5c10f0882110c28691ba9b8f043c22085f30a8a10ec8db824d0ade1654439929d055e4a9c89d4d7f88f6598a457d1b50c67452c01995a88b2310ec220810f236e007c058823922760ab4ac544d38b82134c2174521af5e205222dc0ab08550a0e269975e82a308ec950806b058d043e290845b0876102c206810f206e473479a8821239e42dc3428ddc821f1034205852108b60a0c81e8ecf021e40e4bff979b2001043e290805d0066116c221903b1b0635fc1e4844f099a36c4800901903f602642d895e12f3a5e6c3a180eb01ca0274a998151021e1e72141c40d081614841f5843b08862084028828323b23ce48eb854d0022) (q (ReplayFast.packedGroup 6 0x74011896f1329008e009801d09b214e4299852b0a7a23fc1e783d307aa2474011848d091e25ac4d1865906160c241ab89a50722477c8f091af23ca430417591e28047265400ec01305d200744b5873d09b21444ab0839d03a652b447e814d123626644cb88dd1316540ca50897f02f62a7a00ec2e900260f3c1ea801d00465b6c47e402380260f3c1ea96db0da9007626c801d096626bc49189ad11c63a744c3401d89b200b40118029003a24244748905119a3a7447c42e980260ba44b786d511f90ba6a788013864a0ba4009819909fe24aa192d5990026066427f93cd12720c944bf449da2b245742199164878b4274b6b915885d324ec009c0130052007406442b18c2e4a1a131c58f2545036e39a82d50c01004e06d8012835f152c15840db89c6036c0a681af09fe13f427982e904c6262448b898511b25e0c4c1897d0e5a1acc0bd931501a612741ce84d884c70f141318918878b0f1446f88e111ca105c2e88668878b0f1420b8669098a02f449085d1124913161e883d307aa3f9c24d8fea878b247c4d59627134d06be0a6850709c60f4c1ea897f133224ac46e898b03d602f406985e1035e265c740895b12ba26741cf817927e223c20d7c17b082e357441a40db919a23ec47e8023003a00b401488f9120a0f4c27f84fd09e623a448482e9120602f42e895c4802706bc009895101b600b40118029003a23e446a81e907a258e41e983d50956076c38d84e1074256644c3898312fa2624282817b0e561acc4c288d9262a034cadf40db89fa25fa009c1af0026036cb1c871507a20f5425583d303b61c6c27088d50742197cacc8939064a4bb448f8919124224944678505082e1cb42f086b301a621b441993de864b0ba41e8963907a60f5425581db0e361384acc853d0a56265c4c58999133a197420b84c90ba21a1492d40dba79a13f448d4013835e58e41e883d509560f4c0ed871b09c223541d08147064a0b9c06d81e9002613f44cb898b133205ec20b9503106a034c46e4013835e0c9417380db2c720f441ea84ab03b60f4c38d84e103c2051c39088d52b321efc2718263002626ac4d3962711bd098e4c789932c4e236a009c1e90742004a06dc3d12c720f4c1ea84ab03b61c6c27088d50742197cacc84e3120e240c47d89050e621784b21838511dd004e1e783d3082e098c0bd8505078a004c42b885b10621ffc3c6944701a6234c471965d1281004e0bd8201117e1314386810d2a5220d442080d701b6004a49cc99b09fe248a0d7c995035e13621e1c435244906be4c084ff123a0f0c4d184fd134a24e419284e3035e13cc4cf41af872207b439982e7035e576c1a2868928de58820d7c17b072207b41e783d30ffa1fdc3cb888712be06bca5d810319ee587249cc39103da1ccc27183572bb613cc3fe87f71302267c3cb87f3110e05ec0d79325087652ea1e1c4ff123a0c9427184d9078613f44d243c385ce0e441e783d50ca6124c1878125068a257ca3995da864b0f0c1928939123a24ee27f899492730c9449c892a8cd30f441e983d50cd124ae1e883d307aa246caad93cd132e25fc4ce899905d224ac4c5493987a20f4c1ea84ff09fa13cc48b891f124a248417489191257174420b8669a4a6126c9244325864a19a42598959127602f44664669878619a2192c3c3064a19a64ca84fd09e626044d2899f0cd226349f989a08cd30e4426c43259272253426c81ed064a13641c88199005a00740a28315133619344ce432589b2266c1a2835f06d223f4495895320a219a419289990fb60b6c3fa96d8929b24e427e84d9072226244ac80bd11c924e649c894d12aa10d44b089870ca613cc27e83cf07aa124c09284d9130605ec4c486b309c607b4397945f27d925864aa9053127125661e783d512b2126c7d188831fbd25661e783d11fb6220c7cf4955879e0f441ea920f0936482a4a6c3d107aa3f4c24d8fd492933794bab449d8a0a07443ce886d10a6127249cc3d107a60f5490c849b24390f0e1e883d50f7e58e425595990cbe1c540a381d50786235419287db0fea24e44a4892309b2576c4a689ae929356641e883d509560f4cb1c899103b61c6c27089a90cbe051c46a83250fc620cc3f984e3130e5124a0489491852258249cd6390cbe0f441ea87bf2b321c5425581d50786051c46a83250fbe0e841e981db0e3613844a6893912aa0f441ea84ab07a658e40ed871b09c2197c4cb898b133a1414359872b10d617844cc495589fe247c48c89250a0a1acc395886b0bc224824a8c97f09fe245a49dc02d004600a400e88f8927358e438a83d107aa12ac0ea865f0f7e56641e1814711aa0c943ed87f50fc6076c1e9871b09c20784390893b005a008c014801d11f2260c4be81e902f625046ec8938929b13f4686493bac721c541e883d50956075432f87bf2b320f0c0a388d5064a1f6c3fa87e310661fcc0f083d30e42076c38d84e109c624ec4818909121e23ea49dc3d307aa13840f4894112762534aed84d8929b264ca2489aa92831364aed969b07164fe44b1493b929a24ec4a0890f882e4c9246ac3d107aa58e438a87bf12a64bb427e895511aa243c4a889592c4f3a7426c43c3868a0f0a686c3d107aa12ac0ed83d32c721c6c27095990f7e254c4cd88fd132e0e8428293cd123623740f4817b294234324afc3d307aa) (ReplayFast.packedGroup 6 0x1d3a829c10329f5414622096d6a07b4b7401b805b048a022281dc03f07bd40de0b6937c95cf126c81b8ae72a511d3e021874ea06f126c9725035807a548a7f7c5552ddd3fae02c84d89fcf0104b7a42638cc61cc41314fdf8ec205c243ed79910f938a602e8e289fbb0e9c39c86c30af93f6e06985e505a60ada7eac25d04b657a27e9c17b0a0a034c959890e9cfb39f4530838d14c53ee64c389ac9f47011ca404f9f8ca219042a04f7dab9252d26d1c1ef29ae368c07b4e29893605ac08284b7108a1d1441b8e289e7f3cfc00d898c9e7f16d479f91190df254e279fc60520fe4db48878557008a16d4a9c86d10efa4b1c3d64f3b89024e5a77ece9706053b1622191829d031cb42e894b89c3b19bc35243b38d6613a41d94e098ba25c42659c4e9196523c60f584eb11e137f603895749beb168c2ce85409bcb02f497c4dd3832a1b34b244db3a44210dc9144923ac960bdc4b789229af719c44bd47d5935e0a443ea85409abb031c062896a9a1b1874683d5e526c932ce0bd93b92bae576a5e6c55504ba3874a8f820a955f0004006813095571b0437e42e989ca178417447b78e5a1744a5d475188fa4d9a345c1fb0ea117de279851103aa530a110c7b70441166e2bd82030ab61a6495897810b8615022ccc59b0a2616620b8c0351ba503be2fb868b0b35022e0778171011515f62be976e8027004ca6d4a9f8026453a4f0c01325bd18f6009863c935f004cb3b49ad802652ba4d5c0132d5102fe00980be81f7004c07d49a9802632ca4d3c0132fe5269600997ba9347004cc0146c580261b124d0c0132fb9064e009819283fb004c0fe499f80265daa4cec01328c1266e00996b69333004cbbe499780265dfa4cac0132809264e009968a9323004c96b498f802653724c6c0132aed190e00986429317004ca804989802653f24c3c013269d261600994829307004c97e498180264bca382c0130e0925fe009930c92fb004c980496f80264a024b5c013250500be009802e8a83004c2a046e98722576ca0986e892c713942f085d10e5a1acc17488bb0dc11f2e953842b1fca1f2a4b0c625099e11da4afc60d2a452576087836c92b700fc1ed493b8a5224ea49cc72d1271231e0f988c691d71cbc475491d87222472487c4e5121d25663978fdc81b7178c06d43c787220f1a4abc2411bf925563928db292a710d4be8495185be5dda4a6c0772ae1086e1af821a88df1894237494baac6341a4a3c553265d08662ab8aaa831f07ccb9c415782ae0862046c18f0119250e33592da9283004c156853f271d24fe1d095be927b0e3cb64493b8a62599a49cc2d728d524de1d689569263141ca59492f8742531a496c185155d24ae1a4950c924b3e040b5907692471c6c1a1424f919a41fc84e824f1dc91c260f9876d0ee64c243fd927f0e12231e16983b88037006c9e688c692431ce4a1a491f83aa0d0a15cd30b05710dde01b9752863f10dc7b2431d86ee0c7418f934c9237034c9e74919816a4fea48bc1f106a62352454d479115124361aa858f11a90b2e0f082ca9213589427b87132789241635a84e5082e4fa2011c1f3004523ae1c6975691a30d4cbb9453f8a7e541c468801a91bf105c48848d18e2e4f1428088c7875e081415148bd82d635ea29fc8bd0a7e4f34486453f917a240c497853f121224c44a18735040e07b40bc838b06260c3c0928345076a1ff43cb88d0917b252c4848931117a24341c881ed0a7e081c46395d90ffa1e5c189812511d624bc46f893f09d206b2475c90912620e440f6817911a306a405a96b4918f2424498820704060d1447583570692247c4a348bd8a7e081c1898141127914fe48489311232252c29f8391071a243448d892e8a7f250c48c894b0c5a24244988735120a243448d892f122e1ad437188bd0ffe14fc46381f311a114fe4848931040e080c1a2830d028223ac29f8349123f4fbc4964905928624644a5862d121224c439a81ed120a24fc0bd84e90d66247a482c909126207b44a18919129618b439a88df125e05e435a8905123f527c05a8bcc923b13a4b09491b840e08149de49198cb224f2484c909121a52f449e49178ba224da484c1990035241e0f7808102e92416275893691bf065446f4903840e081476247078e664f3a375c1f709fe0702374c6eb0e0e1ba23e9c0130fa5001e30680070c6d192e009864b0e365adcaac48ff86ca4d5247ec5e111a923ee0de88f9814e4ff2477c56f0a96091c2cb48e98aae152485548e5848e35ea1d9c72f246a0eca471d6f11e7e185c7be48e1ae924e2a46fc207040a1b341c4401b80365ad2166c2cd13c1072e0d081ca91bb3ee48bd84412331236e81b9035236227a246ccf3b223e472a46ac735252d234e81d903c8c7f004c31f864f29f9233e2f18e092da91b562f186d4919b37f46fa485990b2503493f47bf8e3a1bfa3a3c73d2c6d1b5610982b88c230e740bd86108d6300e47f746698d621abc291453da4ee3f2a29cd1a51c8a4652299c71b0dfd0f561cf873107a914aeaaf9223242a10c491544d98e8e0222262c5e32545114e1ab81f12e710f562f0964287a74a7c67e43d187da114c9ad43cf906e225c891432585ee0c32174c8330fe6105cba693da805b084c9df401d86ae576a009c3d107aa004c00e9639005312ac38a96608047178477e401d8026)))) (q (q (ReplayFast.packedGroup 6 0x13943db47d392061f4a384c2d30e1126b6a8389ac9357006c4d540bf8a4e02fa49dc5371275262600d89889303006c4c046c78d8e5a52121c2431b590a5606f8294885f133423c8527085e00942948474addf024404796ed803600ba9b8c21326e1529e28394a6929307ac4a448ed879623b2467c2d5119d18462828610ac83178cb2040118a8e004204ec1ff01394f0e39893c290b30b4c42c51c9a39252d2318c7310c61072e02081ca91670e3c45956eb8b6a5d52b70c1bb036a3e8a0aac0b5062a0c3c0db81b102aa3e8ab6dcc0316160e3c5ed56d583b638cab3bd677213959361ac8a2aa683005c9a045c582824ff2009c5c52c9a004ab64d555052222da973c493092e13e423b4249a5ce0922aecd5d927174e2c775826521b95b1e1ab8af4ad6f007c11c5647976e2e341ab8a7e932b591c4ca56b586ae0d2c55651fb886647ea5b9cb7314fd092655f83471545090e0048243049236a2b54c353068e2a9a6d6cdad00115a9e00b8d32ad3b3d0c2208f4eab97572cb844af3ad3a2bcab25d64b1595536ea6d8a86ad3b5d141c8838b170d2bce5828af315e95a5617f8382a22707b48895691871a444aa0ac6b522271cbca0a4495892a0c4a7bac5370b8619f43934ec992d612b2760cf751d8210cc7644f75888210d47ba4f07815a0a7270fcf071e4a444c12290a8805700ac70f568b871e2f624b0c961092d512eaaa8312a103095c87f4957a8961c9a466c255213a3ba4125908084ab23344ab825704aa3bfa844c9992ab61bb43934dad9c0609046d64f07a1123c1c1208ef4acff427cab79168acef55bc8ac56678e3a1c02b31c1372cc304f4017565dacba598486e825b1eb5598612e82671dd559768f390c104be3d02b28c019294508de109823726e300249b84f7d9efa043ab27c4312151537e122910c8d2b1a54a6f408d805e36dc046564d83265f7a1d1c0dd07454e9618993a50605592e5cb834d186d5926900825f2195404e809910f2dc24462a6fd1d31f3d2dce5c6834916e54ee69b793b8a46b48d4a6f557782b255daa50c6772941451e5d18a7b09662e72175d15922ba45848a3915f05d64272b21cfb7086a461ab1cd2eb1e3958de52d8a8714f20f1c5404083806e020ab13c1130236124ab10c96f06d9421e8438ef0ac3b1494298865cabe30d641a98b34abd3105c3e455d9a13e45cc78d825f2bb1579684f917304be3c6a8eec15f0cf647724b0c961092519f62bb867c94e339f453855d9a13e45cc78d916b0a9600dcaf84fe78ade3f9aa07d09f281e45a2313c627061d57163378160a0e3010c7ff4d95add63c924a7cd9519fe253c55f4cffa0e233faadfc16d02e63b32ad3c1e125560b22accc40529695636ab18270aaef118c255508984ae092c84455758d961b1c6fa52918aa6155c9489108aae34c442e355638af65e42352c7210e2e1a920f1c72303c612baaafc13b005d1f5e3eb9528aab726643504495aaaa1252aacc66d0479553607980d317d154fe3109362aa1b4dc4bc8550384ea09ec1ae8ce0aa03520c39354fd87560b14163806b298d53ee035823a855f010c15754e3a4fa104aa6ec67106be44eaa6dc34916ed531e9b8823aa967048c01754af944627041a48a0ca95b16dc3638540a897512c33b8540a813502465254a187f6161aa4fca39137a287c4958a0aa5f31b2c2a046c582e605b476e44678d8a119a838d2f9293d3e56b4a90709f233e3c7ca84331f21527e1a88c2aa92f324457083491885520e33c86750a8151e6362819309bd269e156853f0bd2179c4d395a4a8e71cdc156853f0d2a5fc431e45c18b821c9aa37d44b186951ae34a869b0e4d51862dd8540a89f555424945818e7a160435054358152038aa09d4130d1e1a249174bd797ae0d2454d46a393321a8aa0ec16b1e9d504e8f5868523cd50362c3897ca8174fc438d913aa81330dc1a88acaa80b006ca00c1dd03ae265c0df53fb8b0608f29fcc2130012510c19b91d30a8133866708412a7e319349f7c7370df94fb60ee81d703854fa60dd81b503c91d7e3af92b5025d4f6e1359388a77b5e04a218312a77305840f2538f8c8e0c529c5c25904ae3d6a9c3c2ff061d4d6e34292169b5701142ab82591b5521f643e887aa69f0d74670533585fa00ba8c9c115005d453636c86df22ed44468c9918722222b9c8a646fb92fa1bea997d49729fd4c9614885c69b4f04640b04c49989254fc6d34c4199120d24620528f8aaa563a453c8a708b1364626185150a2e36449478454a62b25ac255530d909612d2985c9a724454c0636284de832306440c6c18d005d4bf63a48598a5f30d241ab8c3ca5e73a5cb554295852a0644a0e52dfa502095c12c8f84a5bb1c5428852db8e72502a96bc25f09a94a162a39284a58f155c9cd52b3a1be135412c9174a52f06c40f252878c8e2782941c3690d4d4a0685791ab04be3caa4c7c35d131d1376216842b0b82137292dc2bd2d09494e929817302d6400a929cee902da3b2a924c551041548d61a294e32b1a5bb2915c1ed071650049c352258c42569a911c9990d4921d62a388750c6d48769b2865ca43300fc99a51e38c662b941c68ab2a3c31ea43a4887aa397126caa651b18a5216aa8d7c0371085453e01b8245289d40f681e8d6890eb21d444c45198c1604142a48518a23f4e241a1474f8206) (q (ReplayFast.packedGroup 6 0x49dc29e937908623f227c8cf911f2a10ec220905a885311a4214487fab0a14dc43f4fbba0261a14ba14cbd95aa32f42598cc69d8b3eec7da8ec522fd3eee7dd843d087e3efa7ddd1a508823eeab65c27d299959be5188cb718ea50a665388dd8e6a246a33ac67511b9422684f84d522d115fe2bf90888b831524a95803f285116f6b29978088d316f42e042b588d20ad2b21c04b1cc900ee01d8043007e3e2aaddd7f12b760b02b20c3450d4d531ebca94c69287250c4c39088aa230454b65550195ce429aa26c787120d4f261d4867123a506be20681aea6f349dc7e3529989fe5a22351c5db0d4547de386941891230684448515da3a617721b3c7370dfd06be0d783bf06cd078e0f1895696af0ea4a80434786a60d1c556436786ce0aaa4cfd2a705410d9e20881af06ce2d5c353436786ce10440d78a5523ee267c8ae865911b547de1b38a55082206bc4cf973922bb371c44191f30d0a47da1b3c367035e1044203915d268236da8aed15d2e861a3c94c825d0a96082c3d487490b2e15b49aed64322f14a667cb90a1086a4292911c64d18d31cdc911499f854216ec16683ab0036232c4cf8c690629267e02493c907271c841c94751a1765c3233ac99f289a3efa0d7d33b05561d44024867516ae06bc20895a507253e864a189ae8ea319d45ab81af06be10449bb87510599347e2ed9088933f10ccbb741af8556101c2089377268219d41b38b57133e3e840248305012601942369299054234cc2dd836f2fd6177468f85292e8611dc0d752998092024c03180652eb21cdcb7186ff26ba38ac9bc4fa18cea4d049bb8411133e2d5c1af831305425d4c6db8fa0963b2c745978a6916a636b45874fa18cfe5d541b38e6926ee1cf428686a1290219bcb3793b8933f2d5cad2835f133e01243a8c3ab2b4a0c4c15085bb0512528c1818737253119d633a840706da4ddc7d0875105553e8602483052d511d46a5a82cd00360ea4150828d0ea231a62af97390de61bb44d595008ea30c4c17d96fb11b519d6155934106da0d9c6348049060a4f24a8886750cf219ec699976926a20dbc6e987511a3e5d0c0d7cfa12daa06ba634c411080e36dc7348c690df25ce2634cdb71cd2142cba194b5054216ec2e483132c82404c17b85db0d0a31a467384f319262d545248ceb1d3a33ba673c5031e2a124a634d7f725da339c6498cd318d24f64677576f88763ed2bb4cdb71cd1536ea6d964aaea70dfc681cd0306054f9614693e4adab0114ba947cd96f62e241c68ba48f871f0c54196d517251f0e3e687c2aeab002470a976f1b515bd6b7a8b3eae1b36c4bf58e30ad53544416655bd895e12a40ac8d7e86cf0d9c1555511a6ee4d04049899f0e4256f28d8c53123612dfe0ee82c696e729dc1c68a86869b2dccb548c2f069a18ca5b8cb7f171a0e345dc46e98b765a8a124c24916e10d9e3748b5706ce1ba420886a687274d049bb899f05990d9e1c986e906ce2362844c73721113e9610281212aaa0a3c01743938dd20e4c5abc64d2e710e4e20886e92b4a101c2069377268219fcb8682a10b760e4c02483050126267c032829d08da0dbcbf58b5708ee181490c4b57a4322d5c0d743938dd219fc1af841105421034b8693770b925d5418992190c0a0e4c18182892a223e94bb9976917f15dce24b84930e7a13ccbba8476a7430a842dd9538a4334e847cb90af243242829d0d56f1f6a40d48c24b57aade4e82592cb2516ae0e34597576f8ade091c7f38843007a3e2abb5cbf9196e31d4bb4cc391b5a2b3a34ac69b0d295aceb599180ae675ccc8b1868522cd5046857956f23091fc64c382c887275d54b3f8313263e0c0c1b787f11f6a4284811941103421eb43f783928fe355bc1f08f971ffe20340d087f107255d56baa803b9f6a00ec8115755aade5d4e01f8f96ae9b427cb6b91688dd34cec37456fd8d8634cab6ac357178d5316a62898a835f3ed4850803d035d5ace88782472141503e65c8b9b0b1e32da9f2c2310a811ba620686e92e162364b3b46e988221ba233ac6750a624f9469996d506851ba600d836d068a4d0446c93772d665bf40249385060a4f24b10810f1c961c5438d87210a764bb44cf8e2b054216eca4185430ac2503c2e48d332e1a374c23b848d09c65d14ba4858f0d0a2e245d286e915ed5d266658c7d07222d02ba2cb3f19920e4463d56fd86da5acc20696fcad675ce432c96b30a755ce6b5197318b760a82b7ec36d2dfa101ca5a96050a755bf69bb8407296a5bf4b90c53725315c368c0956f21555c264de8a39096628ca9bbc01926ed5bf629d96fb892e124c2798476adeb332463d8cb31985590600d94832e020c4c17b82fb1a6615042f48586a81f5c74a075569910646029e4d3852c814a2e9cc877a9f435d0c0d788831f4242920d7d0a1229606bc8be5013a30a466c21a8fc09f4b404c7d2910f21423f9c81150138a3a15bc80950f5910643da7d2c5491f4925b61a7928b12d93e969e483de9f43220c21a8f969f3b4294ab4917a88733e847d290e908723e727d2c431086a3e927d0cfa121ca10fc87a56f189662fca8aed15d1f6210d48ac569585ee0e0ab20d3410092024c4ca83052b79541e0ea81bea35f097c8d7463f803618fa308c1ed0c212a7e00d8a9e93c3006c4f04dad83e259020fec01b03f9343623d8d0c8f6f) (ReplayFast.packedGroup 6 0x2cc4b542c195922bb41c88a6e84733464281823909a2133c160512b8d0a5bda7f6c36d22563fb45ab581595ee2e24b8c8ba0b027560c9a858118036176c4be86fea81b006c2ed940c968b3e542758b53165e275c0118b44b01f25bc1a1540d8dfe1c74a06577183423fca4e8d76b13a22c3ab37c2190aaa152c9214f95992a33b466a8023149536de87096d7242d2d5638e8f94887307e4c0385c91b6e5dc421c8b8d176a2bec4f48e9d173510e6b37843909d6220c5a98b550b1e484ab37d66f301b28c40408aceaee33254676977119a92c3e5878b51965e2d4c59d8b45119e2d427bcd0db09aa4842788cf791e723d6478882b11ee1447ea41911ea78f4f1cb6c580b997631d41c68c5ab0131c54c025807a1b6220c90857cb8b1e17f297ac58f25e944ae00a97caa1df43bc7b582452255601638d872112ad600e05e80f49c87178472153c7a78e17f246ecb2f16a6275c46e8b44a077086481d4b4f969e2d52874c55f0bb2190c3504c71a1de425487590b321d21b741b8868518e15baeb759538afe7448490591b315ce483a391c71b0e421c8c4ab52f3a5e655528e7d6ab239e11d24eeca1b07162772befc35514dd5f76b44814108f6581ab4ac6cb2d2947460dd81b523a15f4612d826721fd5eee3058874aee72bd405e89e4a88b5114bb99348af5f45948ac909d20a23ec2bd2cf5301da3f42bbec97d0df95d5606096d71b514d26a2293489bf31ea42a58df898470d44611564d93ae29142748a4a99275934baa4c45988a0d24649546f86a20d5c617520598fe30fc1a48ad8a407481490486dd24054bc64f989e5071a278a3a8d17722ea1b648b8446988d24bc2313c6270d190e4e1d28392816302c43a851fd9e8610cc7a351fb837a4ff258cc9e5139a0e444f94937926e2c64531835116691eee3dd93449f9f5df47e7843f0882480a7e7cfcf087a3f2a8f7d1fd23de10f48fd51fda3ea480c21891fc9c7738eca3757a1807201147745335a6e64cd41c1579da6e60e0c17e8387005e076c0ee8074af37351c11c5799a6e62bca80cc3032aaa40624bac4fd12e947c606380c5132947be8f8843723dd5e464ce91d0aeff59cc064577da3ea47c42218fc6aeef2dcc53c5737967631d41c58c5a97632ec453f84b3176d591eb2397370c660d646495775af025f9ab26d77506a65932bbac9bb06aa2722a6dd4db01915dce1488540ac9751dc155468d861e1a3418a554b826e1c12a6dc0a70526171a73ec04d2afa032409c898a925f03444974c6b866e0c3255ed54b041929c673e8a7115960e2c55e4b29965231aaa17c735285d0d1eb25834729b558de8b19636a33310c48cc522589265becb0b9224969f12cc5a7576f89aa477a87cc2050b863e7a12acee511063c72127c24f119a095487c5523806e548abb4d5830a815d564d989f106ae27929a4d4370a81458eadf9348a2171354772503da2163c6484e9349207a458a0a8c57b02a15c6eaaa830c867b520c19e415b82b64a82b71c03900863b42b70c55b0b555b566fa85c38b7e170c958446da96a11b2b59d3f10e3625eab52d5eb060559ee04081ef12e518ee4048685261918d631d85170c6957360f896d8aabf050caaf446da4fa5734236564fa57649f425484ab0b065732a40d4a32cf60c0a8e0caf3164e5acc2c78c6ba902315c1c78ca4831b5a940c6838098c74704b2746cf8c9a5d649f8469b8d365e043674b4398c631fc1c58b42964b31ac5928c95071e3142889c39122255ace5798b270b1e2ca2b54cc5f18f60e34664564f8abe261c32e85d90d4131ae5928391071631aa521ca43138212cc524551b8a96091c2b7951aab0b5c246328cbd257a3f9aab4d0b919d53f867f090eaaa0f474ca9c4fe79fce31da646cc8d192612cc3194fe7957e12cc63e4caf8d0a3f9a632ccaf195212cc5664b47989e2ca46328a7109662d1a632c39118c954062f185e1161952864419523242d1b3e367946a9a3f176468f5377871a319a477c89f1132202c3a483d921a6484c47791209fc3490c91b913f116241827c7d3771fc206947c7548196522cd29bbc1a70342417a9a0c2fb179d1a8637986ed16ad06be32d854082ab076ca834069882206bc023937700d21a84a96948102aa553c0a246a1a68201a40d78047019252040aa87230e320c2c3505481835e011c2069341019201a405a810b2dc253c29d6d0a320fe4de6a80909a80d31034034527780864eb289bd5eb005d440e8a89197226e0ac48cf4fc98dbe440a7cad4a112f901a699d8069035e011c0498d47037a055438c93c487270ea44658e0282ab011c0d881b7290101a60348f95035e011c0498d47035e02d4085839326ee5b840aa830d0c3e0c0c7dfc1f729550e4e0d780470126019c032839306813e5603481af008e024c0338f951196456412684d521393e5603481af008e024c033806507520d0438a8f949f3b07cc49c4f95835e011c0498d47035e5b849e240699f2a06bc023809300ca019c1b68e4b1a8e06bc023809300d252d49bb88db25ce0c1cb544f95835e011c0498f9503ee351a7cac1af008e024c6a381af008e024c031806506da0ea40f28069296a019c9bb934100365b84491818b2a6a14ec9e6930f1f2a55a48554f959f3a3e545b896b31106593a7cad71b2111363639e8d8c86ff34cc1bf82a08a7b))) (q (ReplayFast.packedGroup 6 0x37c15080c90062250c538832309aa08243d3929d106e17fc0b58f61069e3c3a2ffd0332a524172191c5ff0645250eb0d8d368bff29c40b58ee31de23bcc1588ee686474004802900b1ffa0ac480441938a1a142c2719417093200acb908223044a08fc1098009075e17241a2819325da17fc05a829f018a031c9a78d5d12fe00bc18980cb05ce4bcc17e84ad0cbe08644808323184e30bc62398371a2a2832480c7e30fba20a444384471976602c62d974f196d086610c84d51286010c4804943a0164044765900d0c161a14b7945ff85424e94496828b2cc1064e286850b282e1264015972108260da41138223044a08fc10983af0b920d140c984f31d5e1f4c14f956712be177c38e96af0a86250c1828c3116ea42245948b270bfe29c24a1c2ad09260c4caaa898306de00c44a14c3189e6138c1a28125060a11f45ba882f1a6e2f3c8698d63241d2f3e26a90b121c23bac81d9704905f2ca45938a710e62119c16f966f189e20bc41587df1112535c2fc8c37185630c44b1c68512c5257e3e982ad1cfa0b1c4c5849306260774018955506de4d242a18943912224047f08943108a213c94e87b1041642549a290e4928712dc25a816b0d0a3daa480c4d507be202442584b7096a05acb3848918f76401c80d905b29ce082a3ddc4d507be3ff43dd90088fa760c41504193ae42084c281957f0fa6064a2bfcb252111064ebc385032afe138cb9081930e3616dc3129019095a0c4c0ac8125028a58f4018857e8fa71c8415e901905420c4c251d5672c79064eabf8009075e1c9cbc384a309c207740c982c723aa00c414f8313024a15fe59284d11a6e257cb8f954926b5119e91c893313be48ac50e4321a54e4c6a01dc7d3285900ae00d8413005617642ed803b06425c54233864d08d71a841b644678bb21ce400d85db273a556c1b691c9274e2ec2190c01b0bb2176c1d5894306da0c8432c8c628643176c2ec873900364f349ce83210a221efc79b43218756250c1b6948308261bc4971857d1fda261a01dc7390036104c9e6802b0bb2176c36895c90afe581498982e124fa505c190858512023f445ba84a50946596c23584670f7e3f9428695bb032e028cb3288db00765cdc9b48891202500ae015801b0bb2176c209971504ea0c862098739282e342cc1e402b8e7217642ed85c9068a006c13a82271fa226bcc0884e309ea181413a82230426006c1d582ad279a08fc39c86d10826505c4809805005638ac4ab983f0bbe0af405a963d239e2f3c25682e7028e610c19087e31052426459d8cb7194e31d42eb8a30b08760dc61790ef18854266223909909aa610601c80431d9542662228447043213541ef880310124a7444e834f0c724262c1fc41300360eac39c82a104ea505c15e983d9202255ac1dcfa108255c3e189970f2abd60e6aaf93bcb0630a2c1029830b05f60bc0e35837985e283416f8c42b06b42848c0825f1e3960ce5b28b8d176a53344f45831aabe014c1898fa5092560be09b813d131544de1098009040a0aec112828b226d1a5668c86951bd958fe9fe80a11a8e39f4b1f8988b05b10c4778582b818a552e063802e9fa31bb437986451fa14d3e10980092a953e869a795c88aff084c00485d90bb615fc7d0567da13e3c6c01b909f22e63c6cb3e916aa2ff13548bf5829964e2bccae782dd126518ae4d7897d0c553ed67cb84d51f6925c605e8970ab2f088c13a403b807645dc8b991692b2e4522c13cadf13962b2c0118aea948b333c5228c8f00463392c12c35f29c5269e4d3982392820b1ac10d0a92dae45fac0fd0a92346097c79248918d0a40b48c08fbd22a222448b954a1a942104a454c7310b1e22a43484969989632946108dad15d917fe39896930bfd2256ba287313036607428485e121de17fc5f38b2b143e2afc63c8c2b112a03440f58968b03b31cc1c88b38b03731fc6018ad91b5a30fac0ccb992e8a1784c0a5817a4fa0b8423e9700ae4717842f18c4f2a020e4460756939126225441987ff2b9a59be2098c4f24720faca5f5623a0764372b0dc8bd21a63bac80290d90a9244ae0b59706917b220cb0d8f53236622f482547b58f6a220c890912b242d001e86990e1207642c410c8006ac37220c12f8f52a0771a148704d37a1ba220c9094757908e586c86e908321a63bac69b87572075586e3da966f27e9581693e88c92725257eb8f8883242e257c8d94d63a42e46cc6b18f52a74b24b49d254a1a3a65c5439353f5841a13543d3921322425a4c7a947bf8e2e1efa9cec4fd0e722304b02848d1c5660440ea813b0d821af49bf847692770c1449d53778f6a15543be951f1fdd4756af594a2a38f28dc50f93f713f514ce38a8532a1df5584b884fd9ac363aba7e8d371135d3eae2f193f49f371c8c25643c387863f62761d5870aa64e725a8cb8d174e27a495e8bb48c4b1bc431291d4942f3afcb918b5103da0e2c50b8c66913322644e04ebf991e2fac6289623190133e650b937719d9285eb8885e30bc2301244cca23148e28346d689fc908f3e6c26a8fd088e311c4b8f87b5294111c64eb8a17017a33e442384b5097e126404084711d7e126c76148479096211c40488990c6a43bca708faa942f2d4c59781f32e21275e51189d70716285a7f6c01b06da4d048e38fec89a32cec65b8c751972316c398922a8167) (q (ReplayFast.packedGroup 6 0x2d945da8afb13d22e342f181eb2e210d9e39c92db0d820764ac14343800e078c00d83431336167434b869d26761ce42ec8345054238ac13e83d50e4e17ac00383430d2e1ce40f1801b13360d1499d869d1c560a8413e83d50e4e0af414482bf0bbe0d9c27a8db10bb237d4302867f0da21724202850d11b611c490c43d587560f521a1c00703c64d442bb8559293a4cac00d933b0bb20d1415092a709a20db41a186a123920b349ce8e690a75134613e85770e7213f437892e32fe20f564a5983283c7001c2d081e3003626bc14f933b2ace15642d0801b12fa09ac11f87390b920d1432286c7184e1bfc71584f52c7a0c4c9de91cf0c46177c2d48589080a12a46468b4f2ac20b845aa85fb188d0b86521828105be55a20f1d33b000e168400d89af0c8a15644be87391c5616a411f85d905c21c941d3840503c6211a170c0070542168400d89af0c8a15644be87390dfe13d46d884e31c560d742d4826b047e17643688345080a2c7424c89a128f6255c25485eb116e473c01d812509a20ab427182e11e7e58349ae42e1b06e0f54170971f09aa4ddc8d943d593ae4da43328c7118a2324464783d5190131c616f8b53188f0e2c6334b1d800e168400d89af0c8a15644be87391c560d742d4823f0b92211c01d853b222a2c7444c8c31817a3ed2423c53b191a290c5a780bd108e3ed46189368969f2d3c5344c3185020b7c85c4a0d941a29b2617d17f2151309e05a80c109aa13ea5e7d7210cfa541a5b8c0a900da038a5aad09f1e36537c8444b4587565baa1a1d5a706860c1417c80531359009e013849696331914180911a95df03044a584d51b512836ae38ac68ebf1d7c0444007a676001a4f0d2df220e361477d4983a9c64e9a4afc5092695248e4c0947b117b250416148a9857a262a417c58f05ba440a3e9c26504b23bd23ddd07f1106443a3dad13509aa423a3abd62725cd1d3e5aa89568dd34b8ca06469585c21a147eb936b2425160616698151742178c5b143c384ca096477643afadea366c8e389d48647375c51d428195c2270416f8632847333d465282df14b100ae16f8c74800f0c8c003802b075e0a0405a829f04ea157cb908981059a5a8c2db855f2d5e554c9d382750c5a17241a28307061649b4085946b0d2a0db40879089047207dcb1284ff066750fca9a428185020c8e003832304ea0ccc166829f00560ebc68c93a704ea0f0c06280c721121604a6789232eb20db22c0c43916e213fc24b443982822dc21e1d3a704ea351c8448af308260ffc8ee858106d90cce003832304ea0a7c01583af2b560b0c16281dd03c2038438e83872b4a0db472589810a861c849d382752b4a0db418b834305f200bc01880c715e6422452a8d3727ea40ea191c333064600ac00385c9068a0a849d3827d07864a64c1943c3854209f49d382cd068a42247da8b1930325dcc05e8aef299a2c02191c02b2e420ccc00383af05420a2c9538289064607dc94c892d07864e9c9d2831716e21d5a1e1c305027a26b439095a506da58841a14323a74e2bcc1e183232cfd0f0e46c971f0f6a34da199c00704e90c8e7d99169086a45b2170c3c3242d0a060159738845f3464bcd420b9a325c8411e802100d601bc6a381f7269e5344b614007800e60ea06fc1c526ae3c1a003c20b000e157c31680df0426002401583af0b920d1420994171a3249f498982e10cf65c8434a848303260d7c19189e103ba075c0e1822f0472427c45e917284732ca4593823915e61c3c454422f91a660a469b88bd200a05ac775420b800e00ac37441938a164572003c0df304a037c1b69701045e0cac18b820b005617241a2841305c2045c0c982a106464d3c026898b0bbe08e469b80071106485c8b4868514a908e657991c116522c9c53887310bf2224cb49883305b659ba0c9c0df06da08bc195820b00560ebc1a2829f05120a2c0c9970f11b62c9421c420b81be609406f802b06da0ccc198822f2e02104ca0b850b0a1a593cc0b82392e4213dcbe14193853e0af4c1740df844e08fc109800900560ebca0b972101be064c34a96a3060e0c2c94397d30b5a0a34936848f03ba075cbc781c30062082c1408d37117a434a140ca71050205ac7768f611e621b5c7874281a066401c830901b06e2152c448420b89aa082c69b900521623bac2a4905284171354538820b02d63bd47788ee704330694218874e841713548008ffd201a0dc42a487ba8327037ca0b83690446089411f82ad042600ac1d785c9068a064c24b848d0fa604940a083052abe117c14f95451cfa58fc04a87a10bbe150c10c820b1a6e46cc90b90d31ea61a14306952284172ca4638820b0f4e4a74417834f050246da417d1410d0a44fa140c3710501086626a8219179e34da10cc219105e42a210cc95f1006086494e9091069e42da4afc3df07b200e4c1642199006202494e889d1c4a43ea0c9c0df00565c84a0b8223047e064c189821905420c8c181811d2ace250e0fb81c286475094a3385108433126414f8289254e071c18195552032047438d8b250afe1384c03964d04325e920c9c0df044a08fc015830503260a849a784a28327172414f8289057a60bc592857f1a6e601c5e78b452f4a28c206fd417093200acb908227047e0ab41098009075e142c0c986952d460c1c185847b250e5f4c976828d24da) (ReplayFast.packedGroup 6 0x5f0c31296252d31119e7348fbb2f861894b128b2887ab0c1415080b124d60c6c4fa83a102960f54491864287ab078c18d926b0d2a44540a096bd164e24cc44c82df05ae117c4578c4e81430c14003806906ca0d74092808f04d208fc2fd808d00ee17241a284e1016a0a7c37f82c5110a028405180c50f42309c24684e30a1a59cc619814707aa11c484443d589c649ac18d81e313ea5af439583a102ea1e143c388230ff20f5424a893d003a31321eac49909e6138c223846709aa0f52270c305000e01a41b2835d011e09a411f85fb011a006c2e48345054202c427090891f6a1eec47788dd091a13cc4468141112a5d22477d0132e863eec888856f10ea10d4305917c89c3023415085bb0bba150c182800700d209a4058836506ba0244047823f0bf6172427089232fe636dc69b95490d0a42c4477951c92470a8400d88dd111a557c0a0943503c63ccc8ec96db05ae24ca46ed76b0512602a270c2a1024a006c1a2889909524c54255871b051602a48ec80ad028e49ac18d81e313ea445427086950e560e84246846783c6138c28592ed08ce2c9cb5e82df05ae2fa4457cbef1fa62c2244cc01b05c22234876489181225bbc14588bc911b5c9caaf4321864259d2423c7151f351b5e850917b20461b5c8a5474fa30246148508caf20451bfe04888af2ddd1bc614782fd2ddd1a5e8c096d72155190e6db86851a6d004e00986c31c6115d6b7e86fe811b023400380e386d201a2046c5fb000e4f3499d80e30bbe1c842ed806904d20244046829f2d9a032434b80a30aea594cafa9697000e01a403b85c9068a580c646835d21de22646758c1101a21c1a046c5d901c617ec003808d0bd6594c0348575011e02449e6933b0bbe1c841a282a1254e14d4afa96970b92580c29d8c8d1cd243bc37c8fbb19d5023603482690036176c4c386f1011e024400d871d0e2e0a8415f828b011a190c715408d8bb6261c38e808d0bd21c5c3a789ab0dfd1d3e39085db0df2143452f89930c551a5e00d89872b561a5c45e46f18122248ca3d828b2ddd038e2fd800700364f3499d87390bb2176c03b85c9068a01a411f82690122023c07186e90de2211c14f80c92ace1b1c61382c50142028cb32874f2bea4d649dc953f0a1a32d429d88dd2112069450b48478bb2176c15092a7108e03046a68e0f086a5d52423c01b0e9e14ec73486f91f7623746188a488de34cec37486f107564452378c00700d2006c99d873904d21ba42ec85db0e9e0b861708c8c8dd319649ce46c78036559c4d24697963203222fdc407000d125658d8b2b14ca2cfc6d68b0a8227044c189446b9ffe55bc81143678a12534a172cfa104e9078e6eb968081c717642ed83a929061a843744007800e078ca9c85bb0b6e1564b5780e30e7a16a434f93c929fa0d9a071c2e5000e078ca9c85b70b76533c2ac95532c4a5c8400d81f70b92226c13580bf0542031406380e31bda4bb427f81410e2a1014a1f94d92a69038e135834506ba038c27f81410929038e15080c7018a006c0fb933b222a2d548f180e326f6101444c931503de33e464640e395de0c4c181802101c657aa191c47b2ac90b96191800703c60b9434e889b04d608fc183862d0b920d14a9c85bb24da0a841ae80b508d51346825816b1ea511ae99d8589080a1344235908889a349ac18d89f50cca12cc93585f9164e1cc4b91959c8647001c0f182e50d3a226c135801b017e54e2172c1e3000e0b942d483232dd60d9e1d282cd15dd0c8e00385a903c62d12172c2e526760a7c00381e3113609ac11f801b0ab21724a9c97212aa602fc1918367092e445498f857f1d2e0d743dd84d109aa274485443679a8e559c99d80b50b4209ac00d8589068a4ff4026963d014651e4246943708ee0d9c5aa846b964e29c4b5e85fd2e46224c2fd8775247251c46274367a7fa028ca1b826b047e0d149358499024a02d42c48405296a0c6c4fa96bd0cca0d9c23585f987aa135489e920b14124482235cb272e461cc42fc888d114a1a4436e8dd7143a277c1c58a2c86cf0d9cc0343238b92001c0f1889b05ca0a7ca9c826b003602fc23585b71a8e559cb90933b016a0d141ae831305ce3bf41818ce706de4cd424c80310a06124c22784e30ab2554c44d823f0b1217242028323263e1eec1d784d1a1423c74990914e875f13541ef943b21450c8e935831b13ea57dc3f187e11052223c268844706461cac1d78605ae8a4ec4c0e44d189aa13440b58eef1dc6282477044d189aa22442a9901088d7559cb1e847d27fa028ca1b80a11a8e02d4135823f068a0d741828c27024a138c99d8589080a1434619849908d62d54238cb27165229c4b91873121de5af4233946d189d11ae935831b2d7a0d9c1ea84d52fe50f568499083141243521b3cb272e461cc42fc84671126375c16b82df0f2e2c24af78bd886874c8478e42e5800e4e840f1d3cd000e176499d81e305ca006c2ac869d12aa11aa172c3431a8e559c14f80b5000e078c00d933b0e72176436882e50d2e16744cd8e2b06ce58f408585eb0e4d0d9e6fa86050cfe16241a288db16a20d9c45e963900623b0c8579119048a3caa1b3c35f25ed0b961a19567053e078c99d80070ab217241a29351265652748d8857706ce0b1417282cd16aa2bbc971939d08ea0f54587963d196a069470f43d5859a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82c18984bf279a1ce49b88531aace4e42116c18d05ca001c00985610a6208b22bac16b0ebd14d62728b308a6313f439c8313054212442ba828f2aa90b9600382e50a33103413a42e5800e15840c680130036089c172829f009e1462172c18d0542006c00980070ac2089411383ab0b760a2c15e83130bba150445b82e53071146625f96af058e55f40ee81d7019213fc0e144bf8e7225f471542e58dee12420c6c18d000e1584a43801305ca08b224ad5cf23722f22172c36d2c1615841f48017290e006c2ec934129065c0469989af130e10042c34233880252d20c6c0070ac2521c0c6822dae6217720f3c2df165506361ae80070ac20fa4025827500320054a43801300360c4c15093910e72084c004966d26e2268c15e93bc802718540a08012804f4a4c7de4013800e102c00386150902004c00d95a5045a375468f806900a20c1409d867f0ac2177468c85bb24da269c166956d274e2bcc8b9910d22de45dc2b797ba802708b403480070c2a1204028936d00360d141b68305062e4aec009829f2fb6351c0648027031a025405184db08160b34bed829f016a100425f81e7045e4e9c57941e7803615842e486d10f7e0b9424a8567042623040f38232897f45bc8bb9149239645aa119c535097e1464c0f85fb0c4a3184a5880f709ce1dcc6368c9d19e21fec9ea4013800e1854116836d060a01a41a282a10816158400d936d090216ec2ee82e50a621efc028827d25761724200849504264f9411982cd2abe004c04a87a1255a1ce471586ad0bd616042fd86250c0a4e8cb3e460598c225c4302462596b254048778b348bf75c242fd8a3f1456576452988cf140916062c08b95178e2f0c5d688cf16d5160e2c191a28c2b4e5c00345f9844a22a22d6c2251315160e79290a91bba462a2bfc98b047908b611684678816001a172c5330c5508b6003840d04590b0e8b5910d22de2b9c8a4422d84ea084c233830506ba0da411f800700a24db42b085c905860fa479d82e5028208b414f8d4701925f6c0518381047a02542b385831a3212a436884bf22e6427c8bb8f1b0d0a46ba25fc5350a32185431a85fb113e16b442684be8a3317e428c86850afe468c8cf9151232e01f403c874c8a6b45548d091390562466a116c0510ac20fa40a08f3b04ea084c004823f26da006c2e482a104fa16ecba385330c5612a42b3822d0a6a557c0099365012a02a4619850f1c561ab42f586150c4a45cc8d7909e8c4b17ec2d686048c2b238c79588751e4d16b603e80790b5a210c84d90af214e185c43a4605941a2b2453787e9157517ee4ee8a2a8bd717e42f591730d0a45da2f5c5190bd615fa2fccf2b0d0a3c9a2f5c4b300fa01e42d6868522aa3f048d090af2336469c0868d9111d916b68d1919f22a21d348cb457f941a1cc40b78a8d15160e2c52e45198a3212cc4ec8a250716286228cc9b913760e2c4d844e1822e4c52233c467081a001a24ac5330b0e18aa233c35d06d2001c028801b04ea0b0c79d82e521da4c54254801f27f50b961128026858709d41728073004f001c028936d003615841f4888d1cfa1efcb574007800e10440134113ae3a4222050ca6714c2298c9ec8a6a811b4844b6b90da804f001c0348365011a009cb5880a0804f0284089808d000e17ec034823f04d2024444880250b6a5a8c38b87210036569401394d90a224f140eb82c30512119a089c08d014216d4b5195a5022511c64418ffe857f428c26a91788227001c0348269011a028408982bf2d62224427f9566857f0284046800700d209a42fd8113053e1c841a296b10122006c03b95ab058653640658c8d05c2290c9e787070e6a33aa089c007011a02842da96a31a320a8403482690e4a14342f58891057e5a7c08940a1800e038c05043af8b761bc430a83028433125c285850d09e64892050c0a1000e01a4048808f04d208fc2fd808d2e42346400d835d06ca0ebc2af96a31bda5f4c18385ad0b7602fc936847108f651e424a90890f6a1b5c26a8fff2136429410c90a8892b006c24a899d1285125618d89f502960e8493581e32d7a12cc2fc8933164e0b7c16b8c4f17de2c247e98be688e3123c23890890f6a1eec36b84d526f2428a238c2a1016a49ac18d81e309661cac27f85f92d7a2c9c49982df05ae2c845848a1317cd0ebe003806906ca0d7405082690bf602341a28091011e08fcb908d190036172418982e708e255540908fa5266a3a5cb77898b239e0a8438d86ad295a25840628497016a150c24c95c109c6051c24a87bb0e9e0ebc26a9070892b49ac0f189f50bf2560439587e30fba1f844148887111e1b843428605088e1354878908b1412425a238c313047e124c238829f058a44541ea87bb0e9e13547ff90a70a3242ba238c091047e006c15086f106060094699931505925004233c2e10afd028618580a087ab460426a90aa8143049400380690122023c134823f0bf6006c04680770b920d141ae8365060a028407d81170f42262c1ea80b5053e03142339089164e29c459497230e625af48778c4f28da48e2233d26b0636078c4fa872b2d7a052c0ba87890ee6223c25985f903c62c9c49994b905be55321eac00700d2023c04880a1022e262c182801b01f61e841b2835d04d208fc04697210b920a842dd80b107aa422423394112d52606c36e982108fa) (ReplayFast.packedGroup 6 0x69a3f4c2bb28691f8639f801b29ea1cf437b86a71b9e19c42ac832f046e0b343f0841122c60d344668a7e8fc3373c39e801b0dee1a9c2ac94f50ce20cbc11b873f272e006c2ac832f059a5c8468c83d108220a841278b55037a5e648fd47dd98c60db23eacf2f06291efeb57934929011ed64cc86a90b3a4c2a059c0b309551e862428df08f13003404446f78b521a9a351c5d90dee1a8a21cc43918811b1e6a386c68cef080c7e840ad815a5d4a30ac01b0fe10ad633b861482b3056415a40bf803602fa3c2c35d00d11d96103919287a30814a3043cd879a0f4218ec39f0639098e28382628ebf16fc7ba474f840e4fe23a6c01b250d1bfe48187d48dd30e84a5346298ab2189e2d085408c4b570413d8501880a12ba23bc40500e90beea5694ce85970beca418341130e0b2a21cc357163d0ef65eb8bf287770ef485f83ba8167076c0f080b2834f455c7d89161034e1d3a105c1210c521c120d9c13d034e06947c6413f813254f43b28284827304fc09c802e830b070c0c2818b08ed04f681f91e503463f1206fd72d17122e645d0802313cd02a6398934280e3129c0f2406d8446577a024c62500920efc054806d119601c414f80c7062a050409b9397269e22f4166973480e30efc054806d1196012418a80710d1a189cb9087392c6501c615083bf03ee0a249ab82cd0ebd01b605483bf009201b414f80c7062a0c3c0348141026e4e5c9a781bd05ee22f412791f1059a4224299843880db01240fb801b062a0c3c09e82a10b7601b428086e901bd01b602480a9062a01a494c93971a32226c18a813d03ee24b41d4820b2bbe104c360807100da06cc1a083af8e2a4f12105c2a1061e0bec17b83352b360cdca62874c815301240fb801b062a04dc37f80a9279a0a84b90820b051e1a32054c2a10b760c3c18a83a905ee0bec3218d33075e3c1c054953903ca0cd413947059282261c16346ffa69e031437f8270875f0c3c09b89af1bfe168413d82730456089c38283af05411dae10980090e091d7e9b6973484175bbc10547238e2a1c8a3a7d16122663ec48b39159128e026421f803f0ed51d363468d332d6e0d02374c2f905f61ba2392d2352712093a383d0c11106477a374c5db130e5312370d76f2181190e32194912c1e525438d87210b76169c5ab46d79d9225ac423469586ae12fa315d4831321012699d80488bd302f4584420ba74209ea024c04900260c52024c6950092082c44d801300d217a4187923505ee2bcca098a5517962c0ca3f8ba28bd3226c00997211a32006c315868d0ac21774a5685bb26e617a2360c3ff08251a56105806926da0124105869486b32bcc8e08b2914e22c9c2fe83592d251a5644d80132e4218ae18792350c560bdc579941314aa4222315c11511960c0cb9a82cd052a0a242f4d3fd0541082e00980492e4234641058091011e5c0c208801b2abe004c1878115047e09cc2c0960f05ee17a4a09926b22e6422484f915722ee12045e6860b22dd17a63028b29164e5ccc16f82d703c65a2c08c458186060a5411e448d89662fb2105c013041609ea1bfca11017a24da105c5e904161c5400980492e4234642d395392aa616ec1bf840b2a0a0c3c2d3811500361014a5a858102861234a3c8f148bd3142c105437f861e1a349399425286e4ff41bf420b80260c3c08a80492e4237fc2f4851103a6075c13d97211a32172400d85a72a72541c4c6840b2aa651144c485b709be520433d8f15091a2c945878a450416601a2f4c01304f6012400d9721131a004c2d3830f1a3210142f4847d028618ac9fc82708c5754e42db97211bfe1a345e79373262917a602480132a7216ec18781150b0358f415040498e724ce400985db0bb21ce400d804900d217a434a8e2b09fa1ba420584010d861b0438d80130b92189c91a862b0b020b34b9946958bd2006c2ec85db002601240098315272e236cb9a45e9803617642ed8013009201a439c85c911961f0cb858c93290617a427e86e90816100431582cd2e6648d45ca8b6b285e2c0a2f4c01b1196176c2ec94832cd60c54b5097032cca26bc0268d330bd208c4a4940498e720c5418781150d2a0c3c18a81152e065994b1e804901aa0a84138827b0b42150417f925b28851a564608e2b03aa1c6c4c893908c875244111828b04e20d04048896e8c576044118940c8c4b4cec009461587f612a2302d239126628741c589de8bf72bac5368391158d17ae4e389b5137e26ec46789c48b0f33a45954535947627542748a34897f12fc29a8b368143609c27580a0839f1cd41dc88d10ff2073ca264467947631fc16f8cc8831b55f416393ed0191046616f96688027119c00d818d2a2a569468f8d19000e15841b4835f065e55b42ee85bb2e425d6407180130542521c027831302321244aaa94cf1a8e4cd208cc3132a2a5d64027801b08025e74181802102324744ab3450f85be5b92197c5dd1a325c8405f978b153d0b96206840b04e9082e2748f948327113c659418d88ce082c1b682e5031a004c003823307ca15842ee85bb07520c4c150832d065e474c0c9850f09225dfcbfb8f14897f139c2758c9e85cb004c0c6820b06da001c2b0801b0bb2520cb80801b080212fc27e87bf0b0d082e1058519000d082e1ae820a845b006c28797912efd082e0c682e50026006c0038561045a)) (q (ReplayFast.packedGroup 6 0x137a1c9d18306b31354856432f93ce27bc2e889f286530a44151431fac724bac77682411e050bee00982a2858710cc84342bf878657ea14fc293054d09367b4831f1ec108de21e843320d908d67b48f6108763af210cc02508c63b22105d20f098648320c6d10b1e39044e26e84da81bf558453140a9954a2b0203ad0811efd004e00d801300ea02a410c801b002601d42af85d90dda1bcc08980df0c7a2664bf840df8226004c00d818d18c601a400980750dda1bcc08983ab30260634054979f11965e7c1d586f30bb21be42af85c90cee19144d5803b0c2a572c4c0978903ba075c14f81c501be14f41f49651112902a603a8013000e044c00d820b0dda1764a3980070de6157c11a86a1290643a418380a90fba0af448f83c0846b1bb42ec94730de60db433b89ab23990636009865900e9044e00980750bb2157c00d818d022618f44cc859d2275044e0c680750026006c10c8112845f09ec139808f045b4dc411e42198bb219dc322862904e5044e03a818d2f3e004c37986ed0bb2157c00d82cd0726604c10c8821022601a446582372079086637686f30726604c034855f0e4a5e7c2ec82192906528210cc8cb213a13548ac418d802601d432680750026001c00d818d041717642af86590cee19141f48629012209d20c6c075000e004c2ec855f00360634089d4830abe196433b95f902250636003855f06da0c1c32c873b0227521cb5383e8814319046fa4075802602846f6855f2e4234641e880a900ea0a8444293fd23f653c2054d487054101d605080131bda157c2ee85b72e4234641e895532d5e01d42e4801b054202d408592b101525dec0478091266a09cc109977b0122023c03b823f061a0b9c15080b52cb219fc2038d8d25e60c0c11e80fd1312063406584e30e8e197c08983d521120afc2b691e31bd23ffc0b6909c834f2afc56a82df1379044e140983702960ca43f189010eea13540b794af1462044c863416f83de03ca089d0c9219a431424d856d26a64e6443940a98026157cb5785dd0b6e02846f697211a320f4415080b502164ac403a8113054202d4b2c8069246a02a2089c01b1b1a0cba054c069059a458c53d8a8714e629e44d98f9d1505028603a80a1030a05bc10f823f0026191c329855f0b923464b5785dd07a20a8405a933b0226120c1848143028204ecbec926d3046351c2bf92bb21da08648448b4714e22ca459380d30bc25af4054418588162232089c01300ea02840b78647091e044c97681f72b521c543128184822701d4050830d02de123c09080130abe191c68c83d105421774b57821f04260024329801b1a8e044c0d38643284a0c0a0d3c7151a8e0c3499d821f0426002411f823d2d2a0cd4312822d012243b42f5908882df01d4050821f04260024009855f003612242ee830d0a5e16ec2da84ff0a160a84ab38d4702271d3ca5187bf284608f2050c0130c8e194c03a855f0b923464b5785dd07a24cec0b782a1014211fc1f2848b081a5f640c68725059a458c53d8a73150229e454188cf14f902862af86471a320f44150933b0ca6226c2ee96af0b9202841848143028204ec936982300d20b341178359022502862af86471a320f44150933b2d5e006c186848f014207dc06382fb030a063411a95548143123c186855f0c8e34641e882a10ca6226c2ee95530b92006c126832f0e9a082cb4a81dd008e4c043928af301be3de437081a70d2a0282126c2a11a8e02d42db801b059a08bc089824d15e64f5c16145eba2c629c20b7d33b0026157c2ee85b70c8e34641e8865311365abc03a801b091213fc3d0850b09e60a8418680b51a8e05bc05f824d059a422457982c3a66a011cb1b416f8e9e205a03ac007002601d4a43973880eb004c183830b000e0d142af847f090a194c3238d192d5e1774bec83d124da0a8403a835d06ca0f940c680b51a325fec2e4801b0816103420082e5042608f400f8d47262a4bb4394821921da22a40b785eb0e12208c827416f82de1f8416194b112d22fcc68a8be28fc32a3c5458a9715222a749ec8a8c858712cc5e98c0701a6368a03ac0070026194c44d83e50616157c3238d1907a21214b5782a1031a02d418385dd24da11fcbec97fb068a172400d840d08024cec16688a905864bb40fb93812b521ca438a87192a82536411681dd00ea084c10c87e1104640823f0c70902de1f840d3977709662d9a3f0c82f29622fcc4688a9a8e135aa42f584e519b657a460f45eb98321c2464d4219ae1208642f584b30fc22892161c2cd045e4e9c57982c291533c44815918b1c52467244cc6b50d66317244ad39706192236206827a8b0b16142094847933a52ca411d67d0fe305ac78d47e1943229345288a3d27b228ca384c709284d1cfe12b826501da3e9a373c12d244d08665298a2b14b2286c51c93d9147d069e5e18b9517962eb45d193d91709012622386e7104e22e2009c0490036069c10c85d90bb61cdc00987b484331f84a9c85b70ab21674b9083d12d5e16a40d3840b0822001c39f952529e653d439e866f0ce253f410c8151059a0a845aa824f27fa2bcc05194368fc3004c35346f784b2099476541a7834e004eb2c8012834f006c0d385d90bb631a21a6c88523f5069e18a86a70b3a156400d87e10dee1cfc20594f129ea5c84b32867107a24ff419782cd069a) (q (ReplayFast.packedGroup 6 0x95c8d1473b881a3dfa100c15d086e080487f46d38206183499446378e8a20dc1f9841708a908060ae843321d608042068ef68403057421d8fa7009e080424381bd14d908060ae8201201912eeb1684a925764c5425595770e2a1c6c05180a503aa1c14a8642018402106620090f0840310ec7d395510e76441c03b85290a8615d487e84790402183431b90bc840301dcad69107118a0d1402e80350b5e0f2c25d86830c6e42f4100810325de4ba43bd877f0e8a1e8c3a1889f0ae615c420c863907e61b4c4984637ab5a441c027812108e65aac1198efd014a437406486db279a2b9225dc63708e61264be784ba8c6f42f431b81031529231635388ed15c51cee21d8fa7009e1cec20090fd21e215d6082803502d6126c945813082bb517c0ae90f5246d14b6557808282bb14b483790f702ba1204928848724aa122c92c8575006e4884108951f2fc114b687b852d0aeb10347b9452d8aa21004923816b00ba25bc3ee415d809e0fa420690f7080214942a185290a5a158c7b9924724b201744d7815d02d6453c89685752ace351c4624575806e06644b7857482bb496492a86d91d0a17248378a6d036206dc38193330f5a04dc062889d15ca057431a84b319c529b6ab38144935f26bc1a6906e935f05ac4d7816b229e44b4923805d0d46559c462c8c50fba494411f9363296a08ea4d7c199025e4ad43d6933292df095c8cb479f8f5a22743d780410c161e7c4d745a58c9a1692463c20512dd1fa60f888c68433006410c411d8e722aaa035c06b0fd102b608e80ac87df06dc27d9296879b0fbc1e6431d86ea0c72165c2070595160600f8580839f0b6c0e74725847e1c92382c01b0e0929aebe8964894cf08149f246a99f325b5c7e345a586d21692336c66d0d5122fe39e86a91b1a55623abc3a10e561994388470d81a605ec20b81ab0f1e20ac428844b0e1a22fa313cec70eae095c7d345dd8b4e189a2b0c1e903d607b44dd41b38ac2177209ec1b3027a3f2c0d0904494c308fc034464f8c9e168c3534a5f94be1cd43978cc894bf31ec3968c7e948b297c83d9031148a4194767901094bf104476f9011206229148328a5384ae1352526ccfb099a14dc22d84752af6046a522c40b147f28f42068ede947b40c483d801320fa17cc200906b10fa404250dc05d1325286612f8da08ea305cc12d87dc8d47084c0048d4700d601bc9f444df90f6431219fc1e1067e53ea0aec02f1bfa25ac0ae84de8d431d4435186a0942f10f48cc46b18a9e1ac24c5c5e713152836b638b0293a72ccc08c89d28e3334ac6cd8f3289f702d438c84fb141a1c6426a80c0941b08fc034894a8e331c640ec8511141306f4a9d93fc93bf0c2c70146b9a40647ac8f286d923d10a7673a829c84cf147428b82671abd0bbe35c82ef291d0f860d2804302664cf41f0407180e21c9a4eed5eb2d4a25a419a9672832306441c2433983ca0e1c19c872693b300f4b7b49d7882e4f2c98193c293a351945ba49af8c1618da4d5c5e118e5176e2ed85d92445269e39a839d06961994a84818e8b4b1694a0549a586be35ea10ec21d1686004c4ba9736911b193444680130d9d2236009888c843b08745918b2a843b0e4410e49a3a68e570ca6349a1b01212a24cec00d00f25d924cdc4412b41264e12b92e084bb097426a499199fa54cc2598d2690fb152c12f887c931b152c8f0958e8f7b152c12f805d0fb91d9e2668db0855f05ac157438fa56e04ba061c0990f7a1d9c440953701860e3cc00498b8d7e501a1a0d1f124f20d024bec4ad02ab006c6ae815492e31f04b77496f930e5a1239bc2bb0545169600d87370b3e1694bbe4969805e08a418142518e2a0942446c01b1119258600982aa92ab004cb5949478dea1bbc32695830b55250e37a86ef2f025da24a0c0c707d124f614694fc81e307cc0784933a18e10cc8674393872639148bd843d232924b62a88abc846f5e3411b905f086e416a2c3c5090bc2161a403c80707c1248e1398068923f00f46f09590920708fc0349234920354f4a2a980089bf12bc25587150e36137c94a48ef8bc2178c60648ed9b8e1a3cad9433986724752471d67b190923766e592a513312346bca95c4919f1db441593ca919b105c9e548c785b60d4c1dc48bd8ce21d1a45cc72d0ba25de2457c5e11c1122a6b8887fd0eea20ccadb80f69137595c4634895874a0ea4465488d93364fba143c5b1050d036e16a96cf01b520be38b9666904709bc034481784d201a23f0c11b1afd17de279845f0bee144438d96088fbb00dca7c47d39bf208223a6c74d1e4d1efe8a88f1704be426a2c3c0d3127d12fe25f85868f4340b412f8ecc8eaf3e5c75b825f1f7906ae0f580bd03551d360b5902c8ac31584003473b88f20fa2391cf131dee3dcc76d88b11f091c2600890a68dbb125c9f4896b0ead1a8e36e914d23591a868d286db234d1a5611a816b1f21190e6d882a28c7b1b0c39c86fc8c53043ca7783fe846b3b0411a42bf857e60d2312c6f90d4517ae92e8ff10886497a2ddd58d04f516de948931c8b6b080c039802e89631c8c258457f8e3252222afd021213e45a496391488a7b56e477c44db995631cc6598cb08987154c9ba43d587aa3f8c7fb843d1fe50f561ea9241087e49821eac443088248f21e8c547288101d63e980748787547c96943c1aeb2) (ReplayFast.packedGroup 6 0x3060458fa6814710bc23c83e9002e006443f409d8aa236fa045c08301463e4c2008fe9018220847fc8551013a1034045805d1d8d02762a8848709023fcc7f886d90c16448c44b88a1106e1ec422c80050ef9022e2008fe901820f240fd8d67082a1034bf28ec70a4e00dc3a8877d1f9a1e9c3d7929d0e8a1d841f992e507ee0c1428d85711f864a9c2168faf012a02743a18285020e1f2406e8257011620d2060c49909363fc424093670a525f92051c4011fd21034763805d014620643b1862702e1028e2a8808308023fa4051840d1d8e01740b580c101ae0fcc24c849b1fe211cc7e181030c4e54ba06bc4011fd215cc2068ec700ba05ac020841507da1f7411f82570f9250c49538faf08023fa42b98fad0a3a159c28d929d106e0a140078095085a10ac293853709820fa422e801500323fc411d823326c503060b5805d00820f242a88d671ad6350c1fb84990936127c9538ff11f5e11cc3ee85b11f86095c081877d2df21e9c3d780d3013a1dfca2e81eb0255028e04184011fd215446b38d6b0b92028c7fc8dbb0f4e1eb43d5929d0e8a227444080c11fe211e47f986d925a218d428f851d0c12181c34185d31f7a17bc436883301ae350c2068ec681af10549ef9447254e035c1428fae818315443cf40a3890a11fc2f5840d1c523b1a041c15d086610ec02f8fe3040215440418f93104210342008ff91d8e3fa401b805d0ea23f3405187ad113a0c147e1860d25a63f5a051c5510ef9020e20684011d8e3fa40b5805d0c4e1f7202fc083006208040ae843300be013483080a32486011c90985510efa1eac44085af2f2e1b6c3d6889d0f5e1dfc7b3816b025e059408092d30c6a067c30486070d063d9c72f8e5b0aa2460415f85ef0a5a03a49a640a382ba10cc100805f01060134023803120c23d9c2a880c120c23d9c3be87af0efe028a060c00d020646f41838394814705aca28408382ba10cc100805f0106028c2e485510546006c06080a5291647ec0cc81b5037641849b78041005e1df407e92b881470574219805f04c6490c041836f014641842448a6c81470dbc100815d0866017c1319243010615447b380370efa1ebc3bf87a70e8a4a740b59451020a48ec23d850b018216bc0649567012a028c0528169207244fc24c84cf0a1a0a14bbf82ad02be1294a86923125ca44a21b7c2010aa20574219805f1ece00dc3be8083037a41848c08f67006e1ebc0cc876104ae05ac3c4976484c70574219805f01060804131906106de3d9c1cb819926661ebc3bf8574872f03240528c24872b17b48f9436fa0c218b41ca860b0c1a48ec8de83972916390489f80951b761e9c94e828706de55543c28314872f048400d80c1036a06ec9b79381005d0e5602092752425098e0ae843300be020c10081bd2ace348c23e923b0c16098c6a38093047e101c92492310f4e126c9cc800d0c6d098e2a881bd2ace348c23e923b0c163d9c01b82bf041a1eb444e92d32425017e04195510402154402f840d1f0a098c200924f00ba4b7c3ee4263aaa205ac5048a3c80bf10341cb82010aa205742d78dbb0f562204131805f0ba5098e2a886db1eb636ec3d7877f02d62abc3ee825722e5017e0ae820101060e5c20082631b761ebc3bf81650f5a22743d387450082013c2a885c90ba217d42f786390c6a1474304860700be0e540b58f5a872b013c1ca405f8202017c1cac12f033251da02fc16b02ce12cc7b68d351a620fdc02f934c84c736ec3d588810f5a22742a88a09009e55442d791730db64b4cbcb851d0c12181c3a68dbb0f5a227431a86830d121fbc3d787610efe1e9c3a28041155e04bc0cc80c9014a0e541318d351a62131439143959cee39cc8a192a30bc622c2131c7dd010a0fdc1fa8449257a098c1cf83948aeb05ac09743998aa2353a1cbc401010628241cb840d1db50e5e100855101062824833804f02ba01741cc839708f215d21ccc0370aa216bc012902d04ae264c10680c90f5a1eac0cc87ef11024154bcb86db05be0e621cbc083258208042a88a092aa21cec0cc905526661b6c3d6889d0fde448c1cb907306de4d8ca5a944a8e77020c9348525258208042a88a0920ce013c0ae85af0e761264a5a8d6d006e083406487a7012a007c052929d0e8a407414292e5055a08f480b473b80ba08042a8815d26c615d6839860b093618dc3d380371ada0832041c15d086e0804219923d01062084931840d1efe15d40b992011b664ccc36d87ad113a0c147f791d68aeb057421b8433247a020c100843b1fe615448a7912f0802493402e87dd047e1b4c2ba925c8da7013c240811707d214942949367296a1dac6a3823a8aeb057421b8433247a020c41092630c16080401b805d093618dc3ac877b0111020e0ae8433086e48f421d8ff3009e41d42ba840d07d23dfc2b1816b0106498a2bac15d086e41d4219923d0da6498c23f840d080249747bf857524991b4e0ae843720ea10cc91e86d302d61cea369c15d086e41d4219923d081a020e0ae84370402010444f85510da6475c7bf8083001a016c02e952f225e493411f931314d5020e0ae8437040210ec7f98f7f113e10cc91e804f0ef615440208e9b1d3e16bc10680830f5e1eb43bf889d025e18e431a81990c12181c34180c9014a451449688b10bc60b5c951489f82ba10dc36d92288ef7)))) (q (q (ReplayFast.packedGroup 6 0x22442049576819f0e3c2d4954f005503360f381a703de0e3c11582df1856033403b80ed04e2084c009977b2d7631f410e8c4d29ae05e43f1816b2da103360d3814b07420b7c4b381e703de0e3c11f80e71dd2346c06787e30f1603340ba819b1e81033e1c782710426069c16f94d72ef631f2066c1ef0f1607440ba80cd019e04a4093868a81cf069c0a583a112ce079c0f7838f047e08ac1f68175024a04a40938295043a31340bc843904fa0a2c72080e706f21fac22481d086f305e41bc82e70619039e07380cd019e1a2c7cc443982f207bc639850901a61d543b6816f016a0a821f6c1a702960e840f381ef04561e0c3c387db0fce10e422e829585120a541f6445d82960e84115821d189a05e422487790196180c164870b27fd11262848c7288731c74639850901a61de40bb817929923132217ccbd05be5c221f6ce410729079e59f81e713a90f861c7822b07c20fb418a830d04f6187c2ad898905760bea216c3e500a510660fb84ff27025164aa581c687eb18fc35343ed84e20e3a1f0c38f04e208ac1c7801b044a0f84b31899729350f862f393cd04f654e41e1d34f055500ae65b802b14610eae00996ba875316b44d643a7896629921c7d33b11b108ae99d8718813b0da4115408bac223b6a025c04b01060ea2025d0ab074e4604200801323521034793804b02d60274c0f84430116013cbed819907564a041c78dba87573c9c8c6856307d211fc714919e813b10048c680a3233e0e6409691ab2aa2022a025d0ab074e46042068f27006e004c8d48401231a40b41d591a3014623ec8cf804b22a20274aa143ab874e460400991a921560e94221808b269e5f6a1d3c3a70753004c8d443a791d208fc220843d1f7a468c05388fb085640b4266919f00d244ac7934087810e40b21d2c23f00d24e9a19dc3a720aa0e9419d43a78026415c1d383a91da640141d2904b080221f482643a9874a103482543a78be640821d2d00520420e9c82a83a51da6004c82b85f31b56101c82643a7874a104476943a5a00a294c810433b8816412a115c01b0ce20cec46b95e70456194432092f8872f0b7ca15437798ea32542e88c9086e3403c7ff85f32019090e27388de80bf017c882421f8012013cbbf41df882211da0ecc7c11c820aaa085d4b52c2a3e848ee4107820e51bc553834b0c65041e6228ae281ab15442a591a8815310e40548adc812b182c082849b06e1002608580090426035404a840d081609d46ea4095812a002410983ab074a087c16640df8ac25af406f40d5812a0eac1d29114812b00246d48095048e0f8470a4095875238640858da9012a38542a583971afa090c70183071c02040c70295191b86069470995511a9902561d48e19072e35f408583a703b2077c1d28e052a82103c688816b14e2196404a94872aa215fa04ac39703be07641d48e19021655046be82431c060c1c70081031b5200246a680d5020e02544738376875336a41cb8d7d0aaa090c70183a9074a0f0c70a83e1251e1ebc3d6879f0efe227470895571c02040ca8e92e90cfe3444137836c87c3042c207894a878736a41cb8d7d0aaa01040048247041e1eb43cf889d1c2235e4aab8e00872f0f0c1cb8e188787090c4ef43979b5213ec1e18e15072e35321e1c40b0215090e1e18e1507c2090c1a2952484870f0c70a834502160e9c1d283f504860fb42078d1102e629e43268b731c090fb61e18e15068a042c004821307d90fd61e183e11c290fb6207827087c30d1408580090426103c1388894878716241a2952d001216241a2821304e622521cbc0090d0a27621cac0130549042e4b080b50215041e0838d7c821713ec085412b820604aa1b8cd812a61056e2bd815a80b7016c0b8868526be0b420cfc6db033d0dbe21e83e085a3094c942419f86e2067a142c10324ed098e0dd80a7099a33ec526845b0a6e1b72100c2dd13ad07ee36d972a833f1fb4aca416582ca06940d18fd682cb5dc4914415d85b2143a097c1ed1ac104262619586820f06847024101a9ee1f12074c88926121f6c16840b988024092000c56d19fa210c43980012b61021e04384712045021e2b18a450d0a3ffc200840d204a3774766404b8106035c02e85510096021c8398751060a47fa025c0d700ba012c2a880b9147e1d4418292068173012c060860b01720c149da90350786504a05cc0e90c161eb444e92d320a9021e23c8108809703042a880d7010620847328019009635fc04380b900ba041c09781010dcd04be08285ed060e47fa080c0d7018215444108e650096020c00c8d7f010e02e402e8101020f1d441839046820300f40d093b50f5e1dfc0b5812a81733b6c7bd8f5b020a370a043c0831cca00646bf804b1042035c060808701723b6c7bd81030c2e4ed43d3849b2a8d02e606b805d0182021c0418e65003235fc410803d0aa207ec1e4810120e6040c0b593b501725be2080c0870c2e0434041849b025a040422e84c11b62407471b9054820321043d880e9aea240b206bc0c101d2208406b8401081a3db40b590f10aa23ddc8c640e9818210040418443020203a406b924d276e10bc878924b276a182c3d6889d25a6486a074c0e9080210347b640e981d2110c041816b0802493492584cd08f243c4b558cf70206021a080c401249d03a6082816b19ee106206bc40120cd) (ReplayFast.packedGroup 6 0x213471746ab8802101472f46a98c1234e222fc5090a0a141c6548cab08be329a34dc627083e154c4a9803f0026142428284052b0e1aa44048ea91d0e218422097c10d363a7a354c41f0d3f00fc31a469b899a32aa313c41f007e5efc0098e950c4e200c3a2868b1cde101431a8e928d17557430486899d261044696468387e6017469a46519bee027c728463f8056382a31dd32d07e518d628386348c73561c31bd2d52ab918d631d95868aab15543cf441f883e004c758441f883e3742313c54f14e9107e20f8e1a8c13142428397a2883f18247338a53083d189621997b2841b095c1064609883e00dc2a8840b1d5a097c355840b1d5a14243a28d4b080239fa20fcd3d083e35cc3128e6708821822312c41f1ae6103c75684011cfe386c43387a70e8a5572310c56d0a12141c1238061041a544c1fc441f883e1034733441f808e006c1eb841f1d1a029c3638609087a3a948fd8263148a3a641cd87a7106e5ea2304c02b1c35107e28485050b5e10cc20f880f100655ca2fac5f31b550406080927e8a6718943268533227517be20584052f5e17bc2fa8fc709aa3e622fad69d0c0e03b42fa855720a25a3c8fc4607a186110486745ef8d5217bc076860721864314867805d1335181eb6b85f5a3ea47b42a88a1a8bdf3d0cb6b8ee88bdb1c74b6696248bd7325467681b319a9176e0c79655297d174e0f997668b0b161436045bb8b7617ac88a45bb9526174c2ed83450bd62fac1a48bd10ce216ec4bd8c148b7717b42c48c1113fa17ac5f58a930bb60d4c5b285d306922f4404e8bdf11d61fec44785bb0bf917b62e98a930bb617ac5f5834917a2537460a8c110e6a0d4c5b289fd013a2f7c1c688eb0d6a1fdc44385ed0c5a16ec37145ed8ba659042ed45ebacb2174a2f3c0070555174e2e985db98224cec5f589fd17f206cc60245d3a6762fac60983571525170e32b8645131116f639694ea8b7717445fc45ad8e661c7c09742ed9ad200dc17645a584ea3e8413d400980122932131c00904c512ee00484ba8673002419c4071801201c22cec00913b9166e00489428b0f00244a3457f801226822bec009134515d600487e08ae700242dd4469801211a22b8c0092ee91586004869a8a5b00242e14429801210a2293c0090b79146e004875e8a1f00244ab44fb80124ef2267c0092ac51316004950c89870024a35449f801249ba23ec0091bf911de0048fa288e700242be44718012528a233c0092ce5118e00495828237002408d44618012261222ec00926dd1126004869e887300244bf442f80124ac2204c0090e4d079600481e487c3530c22f972486cf00240d89663036e37f2102c27b00120d9c10283e10b86167c7cf43e18ab60d9c05282710faa4d3c9fe436780120f841b343f580120f862ce90f8871f002415e859a86cf156cb0e85aa8457002410296d483cf0024b298620836707cc16f85e101a622a40c74157a9963a745b0412980d60a8a070cabf01022e22066d12521be135490a402b84560334070802b02ae04a400d8c75132e1062066c02b02ae08ac066812905921c5c0d3d2ed18e903360668129071e09ac13683e0819b033411580cf02ae00ac0f381a702520e3c115801b03660aac06383a9004204dc20c8c74834f00ac0ab836718fa055c015822b071e04a450f81e718fe1c746148c4d0d6a0e7c639850914be31ec2ef823f055a0fd461586650eae21c441887e5297e069ca6b84b32c190fd61159601071d00ae1b3822b071e055c094842f0056004c00d814105460554146846126fe1774af6854086f30b9cafb4367871e0da4066429586ae5a6a094c12903cf055c0098975005504a620483f502ae297c23381e7019a0e3c1158369034e04a45058a39143e00741c8892b0fea084c13a829506cd04a60ab838f019a069c06f836908120fd40f3822b003604a421c8c7b2e8a0de41098cbd005602fc13a80911122004caf6802508c61b5a21cc157071e03340d3814b07420da452f846704560b7c63e866500265aec62681790d6a257c639440987ea055c52f846703ce03341c7822b04d602fca9c83692d76037c0d3821d081210e46268c7d18f6287c6398c2b02f21ad42c34439819a0d14aed87f506ce0b7c0948cad0f26317a1b3ca0b142a28e451b8a2f0cca0d9a204c38f019a08ac13580bf2a720fd40ab838f019a00ac092822b2d7609ac05f801b0f820aac064804f08120c4c32385dc88130c1ca2743f5819a0d741c743ed83da2afa0abc22b071e0d940ab43bb8c8a195c2a04379987624ac66343618b520fd2066c0cd071e08ac0abc8ff2e7e0d84b1a946924f60eec146815704f654e415593fd2ace5d820abce4112c1033611580cd019f0a3417d40cd84560e3c06683e10036033c1398225044e0bec1459663062a0c3430f85410cb600aa067c0cf279a006ca9c87c1011e598c2d385dd271e1f52067c0cf0b5209ca067c01b044a089c17d828b051a598c7cf8314819b08ac1d581a7071e08ac00d80cd019e5804111806d2c7602fc51989a9096628e2067c0cd043a033c1c7822b0036527c109970904e202fc1398409112251ec2ee40cd871e08ac066822302ae224413840cd834e03340678cfe825330ac16f8c3a81cf176c2d240cd819a30ec0d38c7b071e08ac00996bb043a033c663892b197a084c015827104e6)) (q (ReplayFast.packedGroup 6 0x19421a843f1d0516e64cf85b90bef142465345b9810a01942a9c4350882004c74545218a121414655837b8bee1c541bd4029805212a21f0c08500ca110421f8ea286f71c4c1f0408580ca0dec04285210a1214149e680131cc6070466b8cab0ba23362290cd8b0a1214142908b391956068c72c854389e6329a290c5090a0a14845a48b4b0026398c22185d11cb213d45a645218342391a0e0c4f7031607dc0e0408586f6021228ac57f2fea1e52278d7b91cdd12f61838d86810b13c42058401081a3ad425e840b0802019428a8521010a39dc0b5825f0a961f744ce8f6e810b182440c876300ba05ac0b880850e7e097c70b452188020b446dc4515881610042068d351a123494aae88190f62219c68944f180ca102c200840d097a068468e81a105a23922176c25f02d60bb225ecd051b1e36746bb854b143112e62008d8e86f701941bd8401080e1aac6908497801e141c1858e351b6a1a3c0b98d692faa12f21bdc00f06f6109e4108e4c86f7003c24b84b90ab6067c40c87b109e2398c2138e510b72554c1bd86ed0de6006c2318ac31fb1067e304819e89e3125c0cf84971c165d446da44b9892e397caae88190f6212e2213c813103e20643d885090a0a026c2138515259e36d225cce5f1c16219c6da44979042003a08ed55d0c1234d2032c00f00ca350408e88211aad04760328d41001e35141858d53092e356ca19811c892f12e43a28803092d12e60328d410d361824aae8d491a0235ac1369384892f53846a2447d8c2e043472b445d8a920f7a20fc54927765ea208ec4071a0101960328d57023a34042038d5b082235ac1f7c637275d0846141850b081104760328d570a0e0b446ad816b096e212c4048d3b080a35aa032c40d080234041688d5a801f003c31380651a8a04742068d00823b189c032800f081635ac12f862700ca003c2058d6b083e004c6b7854d08021a146ad8cfd253e1822032c11d001e102c20f840d08020fbc108806487df3674bda8d8e84230b440b58e771b720844bea8d6885a3141c0b585210c110846283868509710476007840b081a047420f8211089e1a0a108c401001d0476007840d081604743a2840104225f1c69a4211801e04743a282110902013c1f485430802102c20f86091cee141caae8db90d0a4cc43d7884d09690846007840d0816141c6968e932a661004737411d801e103420587a7023a34b46e08e92823b21cc3d3800f081a102c027841f09020fa4200854300ca4cc4007804f09020fa42a184010816107c6e48db90d0a0b4467e8da5047e1b4a032cd352f6a3492007c00f023a019401c88830026107c6e282111b9904763138d57083e004c731800f1cb20fbc72886d90a0a1174278819911f2047222ec41f0026398c03288650f6211f208ec41f0026398c0078e590db214242828497199e047466a40658036003c3138013083e14142a98d571cc6396469086d907de3944363819900ca13c46c588650f621b8a1f7c4372f4d01962828199036206dc278845d10ba203c41b82632f7a03ec72a406380ca018c1f745538d3e006c00780130aa63a8c69786351b32371402286a91d06029c47c81b1036e04dc2304635801e107c02184071ce218e42088e9e8aa7004c20f85531a723734022863508223aa22a9c41f0aa6194234fc41f0aa6003c31380131ade3594328c43d2f82218440483d888fb4ccc6da42118aa608421e7c43d0055084621e88072f81003e3648db5001e1a7c20f86c90422362c2838dbb0f4e1ebc407884d04c63904bd88d2084c7029c052865084230844b74869e8423107c00986c91cc6153472a97bd106e225c7488e46833f1044690400f8d92107c0098e630a9a1a7c28281bd1b16391c36d800f1caa0f3cbfe400f8d92107c34f8e47037a362c0098e630332003c6fb819f1c46031c062801b036a06ec13181211ca200bc04f86a308fa20746ef8e4d10221a6a007c6db0a1214146da804104224afc3d387af0f5a3954407877f113a1d9c09992d31ca2003c6ba46e39b7636d236ec03900863412364c6e30d3e1b9c3648d2911f6341420f80432f7e2a2469646c9883e00e436e97bf0d92364c5448d968d9323ec36446e7883e004c37380390dba1aa4bdf97c88dcf004c69c84330056344a31dc5090a0e12dc422884b0e8a202431d46e3883e104420388831b725ed46e4469f8c4e1a7c6ab46dd8a0e5f14b9e46a98c4a206c461469f8c4e35143138045002635bc20f86a91a021a7cb9e46a98c4e107c0228635082235aa34fc80d0f62084234dc5090a0e283a313c0130c4e1a7c731803f0d3639ec009841f0c6a561c754880308221d14354469f8026107c200840b081a39ec7548d390d0a37746e64627883e142428386270802102c20686830d3e1a1425a884510921d14407885f2aba108c37186dc8d3f14242838e771a6a01741f98819102a204c3d88861103e108c34f86e388865f02341c5090a0e1b8c40a86e70d0639da373c5070d0a557425a97b71cdd1b8e283883d10965ef425a86851d251b7673580a31ce11a7e34f97d71d3d1a7e0518e871ad236f2313c41f0a9a1424283869f082210143138d211c9a01741f988190f6200cc3be8db48d3f1a7c72f86278c4e110422f469f883e1a7c20f85070dba34842038e4d2aba1a1498688148dbb107c2d985070f5e) (q (ReplayFast.packedGroup 6 0xf66b5d82cc863b3c648af901f1c52456a18cc02108e105a6730801902d10bce156853f130d000e001875685e3000c4d342d180060c72158c0032699098e0018e5c83a3000c49f41a38006543a0cfc00328b904760019498822f000c435410d80061e7207dc0030f35027e00181d08127000c3aa408580061e32033c0030e210196001887080c7000c437405580061e92023c3070ae500fe01f9071214100fe02280412045003e8119027086640ba001c05500c6000c02a803f001e101469a400f808e003c0b5808480ab00fc023800f00aa05ac6848ecf1a250156023800f0086141c961845c807f101c001c003007e34940078db90822015473b403f8006011c007816b010a36e2007c047000600fc00780651c9a013c2068e611a4a11fc27840658802011c2038d2102d61aac28384b7109e1ec42d940478006011c03284b91b150196023803f00ca031401f80a5014e01340079665013e122c1848e551ca237dc71182b11c8d019603280670802003c01f804d013e3954184830b1c46024c71a409f89065a62049c065007e0134086861708fa21043ec82f30632559c2da8dde80cf019401f801b06cd01960018427001d011e001803f001e011c30e8065009a120c9b38067013e119c04984a51c91027e01f800f090618749b3801b009a019cb7496990a220d9c38a94d8812700fc00784830c3a4d9c0018509014e02941848467094a5ba47138e711bf639ac218928c80cf07dcb4c4065808e003c0338d050026367c04984e308f6019404f40938026367c02383e11b3101961ee881b0c49011e00180471b1e101c03240678006101c6c74065808e000c6c78065080a3672032c0471a0a1b746cb806500ce05cc6c34067801e34ec401883708fa0c1c6c14047808e019c0498173000603ec2028e3881f70c2c007404780ce024c0b98047001e0c2c71f4093808e000c04980fb080e39da07dc4110127011c0018d35080a3492033c067010b141c96194e080cb141c03284b680cf011c031c0631b9101962828507108a212c41b88091ae21152031c003080a36e2023c04700c6000c2038db880c7011c001840700ab3b3c7064047801e011c6968d0929c2200c41b847d0612345a023c5490a0e00e41ef8809109612dc0b992d7001e0c2c6d74003800602141f584130006019401f800f0a12141c023806701263a4c6ce8483022e006c03183f300aa221401740638006024c6e480630e8a200ca704093aaba20544258067012603ec2838daf0d1e12d207dc00f061635da049c0632aba20643d8854905e1019e031800307de372403183ef0006155ca70863b100605b43a28e3f0d36205c6f54063810a000c72f80631a420b4424b8d8a80c702140018e5f2aba204c40f803f04c6019472a801b1c82019c6c5806301f5019e04280651caa000c72f955d102a212c01f8813103e098c0338ddf1b6a152c020862080cf00fc0238507023a019c6c584b702da024c1348e348007000c0428411002634e4731860910321ec41cd8dcc80071044001409f807e364c0048d9880070214032800f0006027c72a8d2109060b446c5409f80ca153c04f843d07b2200c3a2845f0d15027e032800f013e1b741ef88030e8a1824696847b1a5d027e007848909063a3a001c00f0ab60214032803f00063954690861d00ba182440c88130ec6207c0cf8e590012394404f8df704565594b748d8b02e208fc2c3419f810a00fc3048813103e098c0328e550b92138c31f82d1086e362c72896cd001e18742ad83eb007e01349b3951709ae10bcab2801b28ae5362001c0650006068c696819f07c310f422f41a38a9e00e492b8608833f00fc6968d2f001234a208ec1170ed64ff2001c5090a0e153c21986250006203c1f988032ba50216206800f0ac6019401f882124d211fc6cb82d11a5901960328085107220440cf811d1b160b44690955d0822397a08ec08510722044205840d0239067e41c881100ca003c410955d033e397a042c0650a12141428397a908fa115c22a800d0a3a0fe440a884b001e141c25a80850346362c6c1840b1b3a1a3c25e41a3801e122c1848e22810b003c04283091042388a042c03f001e53046c540658a121414283806508ae1154002843e80cb14242838839107a204440483f107e6144c996403f834610d420f8065010a00fc28485050a0e0f8422b8455087f003428b925707e50f860428435083e019401f85090a0e20e441e8811101239e41f841a3886a107c00781a307c2143421f85b9010a365c16883ef0d1110d600781a307c2143421f85b9010a01942848407002610d46cb8d2d1d2a05ac2208acc886b0f8400985b9010a019428484351b3e11042a18626886b004c203808500ca5eacbdc84411a71107e00781a307c2143421f85b900ca021401f8d8f086a39bc20f8e76887f133422d8574886b02142dc8d8f00ca10440098d251cf65ee4220845f1cdd0f86284850700260f8465385211951096e12d958e8347019421a843f03465eb4407880312b602120d1c435087e16e404280650a0a3a0c6c981a309de218440044358aa613cc31a8065010a10d42fb46358aa613cc04280650a12004c7458441194d154e03280850aa6189a2dcc99f001e16e4244843f0a12141c31a837b195118d64cf800f0b72122421f86278a121414655443f810a) (ReplayFast.packedGroup 6 0xff400980290912144438987170cb6191c0a1955f0a82536c14f4029877e0074203801b08020fec1bd801301d6187423d84a50a221c4c38b865b061a00e445b9555028e00a44658123008d03ae00e801b07f60dec00980eb0e361c84339810f026702bc091c65b061a1504b9485c6821f007407584a70e421c6c211850b077e101c2028127021e048c13d82fd24fa3c24579410f821e11c4186410f83ca0e1ca648b7081d7108c285801d00360fec25680eb03b6043c30d86cb035d043e2048385070e187c2df81ae81d7191c213830c81533124054865b0c8e0642055d16d22d210cc8ba4029914602bc2158fe50156079200ec10f0036196c2bf82a903b652d4b169577003a5214181401d821e006c32d857f0052121427f82a903b6007401580eb267600c610e967e803b0dec00e92a726220e52002c00507be5d2a00ec10f0036196c2bf84a90e421c6c0148489090a5fd415a82a9296a55dc31680130b8e0e4c2c484112dc208fc254871b00261c842e3827d0cbe00a428584ff09c65fd40ed801b024e1264b1a80eb051a0a4c262896b006210b405a830d068a007414c853d026605ac21f4133863629c42af401d89aa08243d387af106e1dfc2ff974b265e04cc1a181e324d61cac4598691115622b441487ff088e00740c14393882601a414996ee8533439c87190b315ce42120c8ca11119624dc1bf8e5328122624a6583a6821f11ec28887132eda07e4241847f0552076c00d94b52c5a049c1bd80130386043c0c8841305320d1446585dd008e5c6a14cc147060e0db41c2823f05564c4429582370726181459382df097d06460e181d8821f120c23d82a903b6070cbb681f908fe113ca5a812706f600ac4a782f109b65bd40c888e1016a043c23b821d047e0a640464191805611ec28887292eda12640fc812709060aa40ed81c305e20dec22794b5129e0a6c2ba96f509b6178406f847f082602cc2c4819111aa011c50f8c7f18f230ac069889902f60742154c4ab095e11ec96e40478d9650dc1c28297008d064600d86470cb615fc2ee84830165043e1bd93110036191c32d8127002606440ed9485021e117c2bf4191a6fe12bc2a0871b0e424c92087d4b50ca6253c00d865b05e200ac1bd94850afe113c241847b053614443899273070a390418391628073108c23f801b0a221c5c38981f90c8e196c178837b0026101c1fe83fb0166150411f810f043a00e49889324807312647598f8f00720f6c404884b096e05ac0b983d3060e10b40c8410f80565d32059c01b016613fc97695a90e2a12bc1fe84188167049c329933b05e202cc32d810f056a593c2d583a4816700ac5c48ba314f602cc5d2410fa676194cb85802b024e0dec227847b053614448b187170e26006c32986470cb60dec009830706da043ca5a8f7d14ce2324ab882a8884700a4200848e876700ac55f8ad907662b4a14dcabf15b232cc5694299897e394c29a41479f9e4c448f74127918207549bf801b09fa1ce400986590df64e0c28095ec81670d5c09787f7110e1ff43f987970e6607a424c8391084a05ec27496c5123a06b49ee83c72976113c316862f024a049c20a80b50926116441d881f08461fd43f387fd003610041f183e5095615fc0599315028e09f414d82991bb2506c5ed442587220d5c09787fb111e1ff441987750e6607a41bd8499198632ac2f097110c0228d42c58e5326464f2ca5f80b72a624a6c2124575833231f4665974928561ff43fb87970fe6221c66284e9035a5b1448e86b3024e182c98c88a686f713cc1bd457381a6024a2a9c7330e5e33d22a1d34f132e0b2225ecedd034a3e02231c46308e6104a25cc4bd097114fe02780c88a47004c3e040c98192004c3b44521af0a4f8ca6287052c62527228bc6a31a7d144e15685a48a131f5c6c4437d82f2027c3f5837c8a0f09643e94505ad7629c2278ca8729d22a0a277c0d101f24f04a2344dd8aa2247a26bd52f0f5e00347ef43d380264124801855109ae410420683d289af135c009904889af153c26b8ed12dc6354440687b12006083480f44d789ae104482344d78b9216242039043081a41048249047200617d480f43d39da2100420590431432411a193c3d32ffd085610a927f0e1e0c9a045c6f70115133615587c1018e263a25ec97706ae308a25ccb5d18ad12d62bd85590e9d11f69d58a8706ae2e5a1dec6ef0dea10221d3c3bd1d1225e2086d47d02190bc625a82f1074e2cf2178ca6505e211f425a42f180562cacab084b50e6629941ab83b90ff6223c3fe883313aa2ce406984991226245459f84b90bc25de49ef92bd297e174c2d7858b0b1a0faca99809b296a204c4088b1b103e148c35b82f0896b299499d8b2b096a0d4c4ea80810973275459f87350056246c59c44b5968212d41b48af6896b2d0457b85a92a9e2cea24bc5e1251111f61df836515ee275459f967b1671094e8c18e4522f5016e129805a81b31a14020928f10861eb428e889d01b1117e23d81f888bb4c3c26e4457809e102c73086a688ab1ccc2e94237846e440426a824d07f246ea21fc4d52c5d0b0e16196e6886b05ac3ee44319f12403c21d9008884f4aec80c441f9266430a1fcc16b267d0fce0b6941c87df4a9c15143e1806e5b7a029c0c700a50f7602681150ed65b4a08cc1192d59092e12b824b1ff5))))) (q (q (q (ReplayFast.packedGroup 6 0xa46103896884db23442044267804a16020e7c1f1039d092e273870c846b156c2cd420d85aa3eaa0d6c24b260d064600d8fb881833fdc06083d480474cec52a8ba3035a27c45ca8191178e2f2c2e88023175906b60c88b95150a07c45e38bcb0ba21cd48e28bad115e5de446588931ba60ba45e14191802625d45db4131a3ee5c4a059c5e310b101fe03f8345077e00ac1068ad904da0bc455f942b0fee221c3fa9309072226f40d6807f068a2b5439680b3032218b409886e515a61ad411a40b38056083456c826d05e22afca1587f7110e1ff4419877507225e0c4de81ad00fe2b5439688f311ee08fc56680b30bc2008c99194bf185a02ec2e78d270ada4d843ad86870cd21b92016d309005906b613381ad1379099e015820d15b209b417884e3159e07e455f942b0fea13a4569837b15a201fc56a872d15ae253c3318dd31562099c0d141ad8056083456c826d05e2138c56781f9157e50ac3fe883309d22b4c03f834515aa23d439e864f2eda1ed456681d30a5e4f2c20a930080ff09b4178820d15b201fc33f89bd05220a4c56984e903590a4e03f8acf0ca600ac1068ad904da0bc41488abf28561ff441989bd15aa13ccbb681d3159a4af49e58589082a0f020d6c02b041a2b6455f942b0fee221c3fe879707222b543968ad305360ecc35983c7035a4c6405d8eaa846b2ac456a8e972afe08d2148d65900ff2b5c567826d05e2083456c8ad511e623dc01589bd2f062b342f080d305222afc0fc84e309e62b4c359817b1222107420d95dd14f625cc9e1807f1126222c44787f31066221c00184c7089a18c455183eb296a2b4422883cc8523034c2f0872d073a50ac48d92bd2e3224342e987fd0fea16342c585cb017620cc2268d270eb21d6c3d186690cc20152136cad501e229ec99d8abf159e53cc56b970b137a5d8c56642678bc22b3212dc345032103c607888ff157d03c64de820d00260eb456c8ad511ea00ac15582a3016a09f412d838d15625aecacf8329151e17740689337299a1f1c1a2877504f601dc078425b816a02ca126c18905ee4aba11ac27d266e2a3a10cd6a12cd65c5c33c86fe841b004c4ba8ace83fb102c2068203005607f4410973304f648d45d141fd881a07f2101c40d08161a9c41081fd805609ec91a916314f5079e2e885bc837f004c0ec40db81a207cc39a975701b61fd42c493090daa09da0d7c1f303de2b1a0cbd4b52b090646b85945b0491061e4f18b7905be2e0a0c1c04d12c1051e19882bb03c9050e1488382827300ac78c413183e60b7c098413383ce11d208dd617023504c639783b72c2504a61b487468247110c1784111805645ca087c53f055503ae34795f2815f071c75982f0815317f43bb980280e34c5c249406f8aa247d202fc9c115c218cc95e8ada805f017c01792ab0629017e2ad92ab005e01bc0f081d503b6017c0af9785099e262430f830c80bf4aac037805f1b4e00bc186405f866a00bc955830c805f4aac037811100be02bc017804d00260a940389677054a00ac038d2a7037100be101811100de00bc02f93e3051602a42ac8071054902a69f18203015102be9f182030aba0144054c02f0516148202fc05f022201bc038c203009a148c017405f84da4aac11f80130bdd00e617982c680530d5c570401da61e07dcbfb9311037d00163298029000a0074241833a803b0014014801d09120cea00ec4230616004c00e84010072049c01492bb03f2108c2888715095a078402f91ef00560c24175405f929e0504054403980520074200812706f65d7c0578fe508b601c40f287410a16057c252842302820c2c38380a9129d001600e837b024a0014baf80af1fca116c03881e50a1612942114005803a101c20080130072043c002805f02d605b48fe83f280bf001401c810f003a1004203804700261014324837b093212dc422884f109620dc3d8880910f20f7c02f847b028e440412d824c80bf001401c810f003a100420380470026101432484990efa107c02f90e71dda099caf140058072043c00e84070802011c00984050c92126407581f908f60c1c0918005096d048e023864902d6048c7768f631e6254a415f8d588247220c29e40eb8072043c00e84010052101c009840500360fec32d86470a8214ac23d92bb01d5043e05a801d080e00a4015933b0fe202ce55f8ad5137a394c5664039803a101c09280290802004c1fe84050c5a049c1bd842d021e4cec01c80b303fa3bac178816b076502ce0928039003a00a420080b30e0d00e600e933b129e5c2c95d97dd08f600e2059c01d080e4cec216802908020ff4316812706f60d140fe80b305e208fc1d984d509a1043e02381250c9212647d482350d2a12dc42787b1041a19d2014d33b0051042e0229840808f010c02095ae800b213c4258781101200140984029808e00a400e8405080e006c1fd80130cb6191c2a080eb86da42d42d24047803a0ff400d92bb090610641bd804703ba006c33d821900260a8c3e09729032e27440854047a57611ec28881f902be00742028407024e004c0f282a316e201ac1d294252b2e2bca014c01d07fa006c1fd80130052057cb1492bb2bbe120c23d85110e261c5c20c804702520792023c37b002604ca014c01d00360ff401484ff25da1c5496c81db030e062425681392e3500a600d801d07f6) (ReplayFast.packedGroup 6 0x291c0f7829507720e341c4911486eb1c540e0815d00360dd42668c4286eb1fd498487fd0fe61fe43ef8713148e034c016839d279a33b40f7814b2bee535c04f82e7042625146338375120a3f6c67285bb09ee4f8493d90ba85a74f3401681f5192233b43978a4703de034416980750ba60ee405a87fd271a20cc672944919a107d63a081f4821b05e41be93e7021900ee01d8c4687135aec63341c183822d4c523835305b207cc9e68ced0e5e0ee43fe8775071107060168a47017a07021c4ca4719a20b640f98081264507061a98a4705b207cc1c487730ff650ac1d8812f19da0e2c67581c118cd0e2652382d9010203d2198c0bd0661074e1e2838903a6319a1e2d79f19210e269e68b5307160e243fa87e700260a8c13e93eb124233921c4cae1052a269467541d3abfa076c10d8ceb03a60bdc3618ae109661ce40098cdf0a221bf433d8d0d09590de6aee8c9086d7291c168c0d319a1080e0bc817b18ce33946e997eb06f2310a08eca47047e006c33f836b0406324488a8ced03e60474168872f18ce0ee41c687f523ce43046aa854b0f521d242c9856b0ad2068a168c11d0036080c676867f047e0e245a9839105a10e2600d8189290a2372168d1e72182355497e87a8823b291c2dd80d1075a44540f9801b068a01d40148b53040633b41c8942b292e1fd4338809d18ce1ad40bc811c840714cca054029805233aa0bbc1f30d6a23ac08e87f481bb006c1a2835306ae05746759601292258ec14689a880eb0d149aa8c910036525c570835306ae0574675867100261332036c075303d00b606e8c75005a0d140158a3103e610241b48cb91ac21fe43ef87f50ffa1ccc1ae8c3900fe0e7403640dd88120d94016c3bf00fe31d40f8839d081200ac65b8735005a30e41a483b90ff21ff43fa87df00da080c11f83c480db4c24419814b081232dc11f8cb909661994afb94d7194e178402a86ad00da5834a5f8a3080db0b9c01580dd259a376413e82d102ee0e2462d402d83e2102401588bd197214ec1ab8d6100da577c3fa8ca7005a16ea204c41b08122e6c03f965918ea28c41a9802b285232da20dd80d17351026a078cb7173600ac03f933b18ea245c2f08ca687f7094c97f8ec4833f066c0cf43f38aa205ac26b96dc87db298cbef8a5a84a714e450b825282bb05745da41c18d86004c9f8415d87da27bc5d083fb03f22e4c0ae8b01279a53cc9768bc90f860b1c38981c11756130420b889b16d230a43e58b83071a487a0aec3fb03f22e4c1ce89ef150607bc5d083f3017a0f040938bc1177a2eac0bd814d01a6067c086815d05990fee27f84fd07e62c020aec19913de00ec0ae43f3a6760fec5e084f317924cec1fd83f317810fee4f78ba117262f241c8817b0caa1e3c428890f17550fce5d0933b17260e444f783f3170655fc166917087e702f439781eb14250fb60b78ba087070e0ca1543e186ae320216bca4913820d5c51140db85ae03440f5942b07221ff406d87752949046608c89d2873735541cd94ff20c1046608c89da87b706c41554031805600c2158c1790d6a0ac21e6c08300550e4e88483cd072648221e6c40d248a16448d64393881a4914411839324cd0e5600382aa87273b3c8d643638d4e008a0e4c4eb1bc904ce1b188bc8237046c09941a983d602f40f3416f82de4f34aea816f0352138c5c689e929e2591c5da81b3174d06a627181f9035213940b784e329e6008c0e08b9114f20decae841c1a9e607045e0837b2b450706a7980230e5607240a081f7295607041c989ed06f6470a1c9c1c903662ea4106c1412fed07064d98a8111a613c4bbb8a77150607cc0e083b90d6a02d43fa9711041a542c3f385df0c0629ca0e4d4f300461f0c2e881410026072453c80690d8907261ab97f7150106a60b789f329e6008ca5e8b9708fa06745e4416f87260724271816f160a13940d48afe82df0e4c0e484eb09ce05bc5e2439383922bec2758bb882df138c0b781a983f22bd452d81a907260d241b38af08727273458081b315f106a626081a9072905be99d81c909d627cc05e816e833b06cc5d7416f972e27cc260839309c62a1c0ce83cd02de05e45c383d5a7ae4a9c74b43cd93e6034c5d741a98966008a0b7c14d073a07ac049876d0f1e06a40b5816e833b07ac579819d2afe5fac6e98b6d05ce2ddc1a3892e8393072427383c115022ecc0f4965f024e2f045c88bbb13da0b7c1ce814d175202f40698e53033a067a1e0c0131241072657d81c90046296cb2f8b0115ea27341dbcaf907670d5c0d941c99216192c0e443af86f62e721cacafd06f62bfa1c9cbc506f62efa1c2c3970707575c9ee43678ce2194c1af94f4866313acaed839128e90b96898826504b23be20dbc421223d06c6003804d0191001e9a781b106ca06c417281bd000e06dc28887170e2a53c4062801b06620d9c2a190ec86634f341a2830b02821a8419841b1836206f4a7841b1837a07e406281b70362006c0de804d06da0c14b31849f075e603a1b3c01b009a0d9ca6c4331997617ac5254303804a1382031c88700c5072627e81c8839f0d4c0e742eb8876137216ac73125e9050e3658142858f1cd42a9416988fe05a215ac04507c10aa60f483ec852b07c414a429b8e6a1fa214cc5d9131506b60b581ac840f081c2ce42938a9237ca03dc07b1339)) (q (ReplayFast.packedGroup 6 0x16c00990de80b7517c20580ed0a8a1724027840121aa016c86d812324d2398408890e12c461c0c21b86d919de435c22b97db02ee0072091d0db01da15142e4840d1dd6048c410848121c2588c38190d90db20c9c008849b047e3c04b278cc082471034775833b0246438423f8e2921b1048e076840d1dd60cec01a816b1bb6025613295e480b703b42b6840d1dd65544870805b090e11e419d809521b1016eaa8962321c203b42068eeb24d214941a6833b062a00d40b5805b156a4d8484190b1047e145a088c3e3005903b6009922d02ca0c842068f5b02ca02d4009922d02462084917854d0222035c02e90dd22e603b44c94123802648b40e38123067610347ad81650802486c05182fb244e48bc242812d0059048e19d8165016a004c916812324510bee009922d0146489c1cc90dc82cb05948f38fd705f605dc69b801d2fb50bee009922d038f020c088416585f634da091c165038e048a17dc2fb081a3d6c200921b00ba0c6419d968d21b90c8e0b986b086330c64191961886330c8c1a2965d1a6e208418c43218642484a191c40d1a6d0c8622081108633504c1b142fb802648b2172c3ed2be22832030c06111690b4e05e947085a315b42b7912682ef029c0bb42b38b8619dc39b4295931a0cea141c49311b509b6b438ca4848b174403f4237a1e658348464235a15a46b48d480d9205d0796852825f1e41009617294e4803f0a0c159842b1fca116c0f2801f004a09b2110cf2902d640ba098c5d1026108462a287b91259080e13d802283eb151ca908d5483bf1d14ada40398d2619041c7833f0071070619583191a7d06de04c948d2b15065e0c1876482ef001c9fe4167802625c209ec2b50ef904e63038f98817f071c03f80af05e205cc09e40b182d60f4a03ad05925ca4052017d33b005e1a740cb8013081602c405f879500ea142c17083fa80eb1a742ad802f017e1e5432e80b127b6102c0cb8075002615c4293832105c20fec05585032fd22c9205fc7390162102c0cb869d0026156c32280bf027210842c383fa8273006c009835d02ee177205fc6450e72004c058855b0d3a4f6c00d90ed05e618540eb8511216a08d2058c55b0d3a01d406f8405005e0c1c0cb801b00260d142c494b501620db432289210e721774b0194570a1a02fc08dd0b5222902fe00d80b10c8a580ca2b84e3216a580c32f862d023612ac0ed921d1d7e04e401440b1aaca1452017c30705f6156c34e93db1046065c00d8013016200bc185836d2dc252740db85792b4e0b340ef83e504a611ec3dd825502ce09149d6402f80ea004cb25855b0d3a4f6c0cb82fb0162070411f8823003601d4009818307ca191c32c85dd017e43b4002850d005e08da0e0c23f1046065c03a801303be005c1f281f504a64ff423d81c083eb0f9421684891d89077e03a81d38026592a0e0c40502cd065e20281970cb200b20cbc01b0d3a156c0cb95650a2a14ea0cbc07505e200ac34e83450ab616240e081d32fc6120c0fc81df032e0db20efc23f2e9a30bc0d2846a83a70704185840b091d0706242869d091201d4178807f03d20d142c484f30a1a001465e8c652e12178495e80d303823f9c65f8cc5199605ec359872d0dd20d6c61e41c18ab61a74191830703821a7401580130ab610442d5823f04d6059e01f8166838301fc2d08cbd228e3194b3d970882cf4eb426a918320460fcc78e413991aa23bc2d6950080eb258409c93cd0ab61a740e08323080a102c1b2801b0616004c1a2858909fe5fdc285801d0ae214542ef853b05c24f340078c8d058e01d446a860102ce07cc44989cb138a0ba44df41c1827209ac18593ed2b52077c00d81f7287e60aa0bbc51b054504e6205830b0d3a156c2d581f7279a5fdcb0e84ff000a0cca08ec0d30bc24c149ef4047808e401a017c02b03c613ac08c400980263d3c09c840b1e865a7421e84331d723d2c7a396cd0422004c09c84051e8a102cb4e8eb91e9e3d0c21e8f4b08663d1c0048f49093600bcb6680a709a610bc30c867d062e047419b85091e590476009813908165a7475c8f4f1e8610cc7a396cd087a3d2c05384d3085e1864017867d062e15dc2028f4500123d2424d8eff044208fcb70402f802604e42058f432d3a3ae47a7843d1e9610cc7a380091e925b3405384d3080a3d142ad95bd0e2a15dc71d84ab03b607540f0802f1dfe2b9c19c8f2c801311ec00440e787ce3d22037c55700dd0376bca8150813f19c4950409d8c662acc1c58a6880771744016402995c200a40ae81c126763242014c379007600a41a283ad00ea2d4c5238ae1292e0b4433880dd013a5b04633838b02f205dc4aa8cec8077027c6758369013e33ac00d80e700ea027c675803b19be2d4c00d8ced2bb61fe43ef85a91b1a237408e8c4329da02fa04fcae1217200ee523807516a607ac570812f19d600ec3fc87df013e080c198802c813f04bc675803b0ff21f7c3fe8ae1073a33b40e98a4700ea2d4c0f5820306ba027a0e9cae1148e01d45a981eb0406074c04fcc4302960dac04f412f8cde04a201dc733075a291c03a8b5303d604bcaed83b5222a00ec676407595c2004c0fa8c910382057400d807519d60da42d488dd216a047203ac075005a004c0fa8c91279a33b466882950ffa0dd43f982d32d7e16ec67296bb120a319a14acc910e5e) (q (ReplayFast.packedGroup 6 0x1994080821718ea0dec0ba8c790eda1acc07b80f903a2025c01980c30e95000e63d8003024e00b2001c2f101c204bc00140658cde04a4070400398fa05f4615866514be31fc04c8be70bc6038411f83a10d66000c0328773010a31ca04ccc2b021a1cf463e873918fe1ca4070814f18f60ab424c8c7302fa1784332823f0742287c3598003022e019441887df010a52fc178960d29ae03c2042ca1f01a60e844b2896700560aa40bd932301ee02141318033016e054c04c410d821a05f663c837b0059043601581a705e2287c0a782a918e6034c07b8013016a30ac1d084c1005a049c63f84bf0d6646d403f8c4d043a052c086414f8eda038461583a1143e053c07881ef029605f463980d3012606041d58c4c82fb053c63d876d1056287c63c8909082a4f2c639414f829e31e403f82f1055231ec3b6930918560e8450f814b18e6034c04981790605053e17882a90eda30ac1d08a1f02f601fc0a5814e82eb0dec63c8c7b18560e84a7993cd18fa31fc52f86650d6626ac02a40e19856287c5c4802d06f601fc070824903de052c0ba817f042a2f9c17787710eda1f7c0ee8c7902fa0bc20eed4f325da1bac63e871703ba5e4ca6a42ef80fe287c143c0e103de00ac9918c72842b00ac06880f90ee21db43ef9309042905fe016837b01c2287c03f81ef016a05fc3b68c2b049205d40a58c79074231cc069809302f606041788c4d03ee13fca55417f943e00ac07a417d82f630ac1d0814f143d05d60a583a1143e07bc09281750f060dec63c814105e205ec0a7c09301a631ca061c17d02fe313463c86cd2af102660a784d8811316c404c8033011213643ac875d253a1e8c06182ef050d0c0e62686cd032a287cabf838728422f9a12dc25b0ca65c2a121c0d304850b9e0698e428223139c08842d383d60b4a004c02f00110b6e00c830285b3158cbf142cf80722952166c3931f0d0856167821485970b2c19e42c98366175a070c0e1143d0b162a7836e856b156c2c3428d8ba22b1a141c685099107867cb90ab21421704851419780b6434a0c8c7c1032d05668578fc1235a5cec01e90510f4e1ebc3d491850e8a1d843a48401081a46444c88f2a81bb38cca4281ec80db5c049504049a6760b3201cc0392cb20b3201cc039002601b41ca815901ba5964024803906be0c4caaa828282b303740368c29064e5d6206ed65900260f6401c802f00da4f34024801306be038c155830b16b6190432983070826031c15182f324fa0a342618561059226b40f093ed02b211bcbfc406d80da0374b2c803911a6038c08ac33b02d6027a06ec03900265aec1af806d2cb20124c14864d27e20c4c15a939080db012401c8013030651dc2f3404980720d7c20596590072004c36784952d7601a42008049004a2584027938b0db61b7c4f08e6500d9012600986cf092a0aac0c386b502ba1cb4469806907ae004c1a280b500560f6c0b785d1124a01242239551071a20941898b6f0fbe0b9caaa94a92fea2e3c16f89ea807300e4ae180dd0e7a363449e834081bb4d1c01cc03901ba045418481830026258416c8151878651da06ec0dd07ea0c5206ec03901ba156c34c864105e6260415184b502a1037639e8dcf0d4a0374162403983220c442ad8641007208ac4c04191acb2060c187855b0c8200e40c8813b11b50b6635289ac85770aec51282db149d0aee16c82dd192d0ad6a8888da842305bc5c441d584be35a4a1e821082870aec4c4410b80264f340ec93cd021619646a3873929820c1c326802f08261b042c284730dde07e428881d50c5209d41b6410ba79a050a023c10b056a011a0a1c0130546050c6a3864d0c8a195c0178013014a231c1ad86ef0dea0ef4198867b051a0f3c99d836c86b702947208143060e19343228657005e0f84a1c933b06b609d44ae43e180261ce4380435b94ce0acc1b641438cb20c1c322865726ca341c0a181db06b63f741c543cf83b21f04151829d04e905a60b48a4281ab017406a8434878b13541a143bb8802428a1a1cf1d221e0d0c8a743b5aeba3ca21d8d185087a469a00dc01b108d0c0e00d83028717006c1dd40a1803602821c4c01b0a850e0e00d982a86fb006c2664379803610621bac01b0bb90dae00d84ba86c7006c36b435b803612c21a0c01b11b90cf600d833c867f006c315433980364c52199c01b1d910cc600d850e864f006caba432180363e7a18ec01b1be90c6600d899885f7006c4c74295803611820fac01b087107b600d8540812b027c04a80ec838f334c1f08ada838717546774177ad062fc20b4cc8d005206cc6668ada82cb004c29d83bf05c205942068401104205a418e4165ae5e45948ac849d087a4c4497f916109ea1e520adc09f01da103400992b32429027e0b281c301da15140ad8f53013e3aec78d85f31dd6096443387a90e92100443d8f54813f070c0768eeb1e36096404f81771eb2004c7ae81c301da3c6c2f98eeb04b214fcaa881bd1ebe0cec34280410a0e14740fa417780263d740e180ed1e3617cc7758259038e3d4c015843702de3d5c13d840102ee0a547aa41c79e36004c1e78f5c8387102c7a9815b91063baa04fc4d51ea500e604f857b0071027e04f815a82cb004c7ae412383ee062c27b812303860504a5b4123838a070ca1f876b068104460f683c707060e4421d8e6c80b7) (ReplayFast.packedGroup 6 0x28ec6648cb101022e942d48133082648141f585da81b3004403f8a3b03fa02041b48ba481af05ac57240cf802653cc99d8067279a033c0948ae502da03b2067c73d2d7e07dc288801f00264cec03393cd019e004406ac675037a003a067c08500fe28ec52f8cc91962073c48d8ba502664812053c2a3279a09c415583c3040a0c52033d33b00ce4f340f18495014e02660fb84ff2d124bb4a2c80c70131029e9e680a680cb1cf41b48065062a033c19040a780520b7c5254067a79a019c27f8c9480cf00ac9e681e3278a1c4c39e82391852053c64a839f0e524f345168c8b01a6328c2f08acb03de07dc0538c9f119a105c35d8181105a20c403381d110a6198c61b84cb28c63262053c71324f6062c9f0811324e24a9c1c182a08147004c025c5d1025100f618e8340804f1be427a86428023004400cc0130251004600c80a708160304008804b1f2e0304013803d081a3ada01ec25f006e1004af98fb680230064053840b0182012c2a2843b01aa00f4008825f1ad21e9c3d787ad0f521d143b0889d0e92264406b80a3080246248c886850c1616642e883d081af10048c340118876029c00880d7081a028c7904011802210342008f1e80230064053840b0182012c2a285c90022056206bc40d1e45035621d840b0032029c060804b01aa42bc38483ba81ab028c8524019814e590c410840b0182012c00c8fff1f163b3421d8d69204e1e9c20080a30e8a4094bff90288033029c73280192c86102c060804b0a8a035c06c80d50876041409380a31e4601740b5825f0fb9049e21d81271e42017421a4105a14e35fc85240d9814e102c06080d908023eda06cc0a71cca006421d8401231235fc8c340d7814e590c20580c100961514082840101ae428c7db8dc322d5035e08280d5025a3b946e1809e81ab3adc1768f9681835544043404b8096102c05380d71f7a020c051919f1042590c816812d1e4d012e2058fbd2156012cb9d87a7106e029c06b80830146467c0be91ab073240b4aa1830522a1029e20580c1010e20842e48401081a029c793902d2156012c06a918c814f0304043804f081a1004730847f1042151405390a31e3e40948c4825f02d604d2053c0c1010e013c2068e6108fe20840538ee51ffe38a485340a78b920304043804f081a398423f80a7076a02d406c95e10f7a21f4b3c843703de233ca3840a7814e1174bed40c18b9205d47cb80c108023edc0bf88211f1610341768eb682ff05d42008fb70b9203042068eb7004e15b48d78f9682eb110c85491a30802462c06c81750d0a10342c140d9904210347928d950f79021e0be853f0026039c20097f7010e4bb427f87152b5212442579316810f05f499d804f0a7e4f3400980e708021034094834507d2021c06c80ed805a00a466a83770366292a06cc129021a03b406c8f2b05da464206cc6db012a0362076d1ab0db603b20bec40d0d4e5ccc91a820282eb3f0422191a682b346ac0ac840d13c1054e0098974822713e42328112829f316450e82df18dd04be1468aca825304a48c1812f081a3ca2097c14f025e20848d68153215a46a434284011bba463a0a9c40b025d053e856814f1106460a0a7c175029e42b420591a91e521ef40a94175829e08820a9c401231d053e817806902a646a40a78403231e15b40be916502ea42b20bec17d00d2054c11f8307046905f681790ad0082205c88b806902a646a40a78403231e08fc8a9820f2be623940ef87a6829f053c8c1415384de103c8b290ad230609740a9417580821a3c2504153882246a20a7c069047e0d62097d1830253220c8564127809610ec0f24117864a0872086d0ad213e1b6c85741018586020c12f82471e0a10cc78140f987120c52073c00701c30134a3b40c38bf24ea44c440bf8ffa1fd4419930928064b949df40b7847e1a5a057c06900150146005841100a1026638b83a880a301440059159218647cc12c801323ea17cc5af91f3080e379c8f64051881a002e0618ee9017e3d0c205923501323d342a880bf1e86014478680af1d72013c05b88211cc20f4c200847f2b1e3d147a4898d0f4e0f242b6849b0be217cc94e87451bc60fdc97283f10c26183c00583a32b1102de04c8f4d1ea21a9c3428202815f026405b8f4c813302fc2058f4280a302fc7a1809f01f23ae404c801900a20f4c0d082eb1e8e36c426080af1e96038405180e681c335fc0e58f48815f138c22180ae81333ae40708eb9017e3d0c7328f4b0886026207cc589017e3d0c027827b1e3207f401c816f00463d2c3428e651ea102de05b80bf1e8603847328f4b088607f2070c0bf1e8610047a2973b0f521d242a88e2d1ea102de05b80bf1e8601441e98401131a3d12061c0131e9d02fe1eb8ee911063d0a05bc5f31e31026641080be810b01fc001c003013202147f3409985e2287c63980d3000631dc0a68097171202040f7802b00d2343c04c80b70ee21db43c38093120e066c04f40b7943e025c1434099812e096c0164097812e000c7f340978b524a0c329802c810b53cc01640658b3e19b2001c02d00064aec22794b507d631cc03282f1143e0dec0938c7918fe5b1442b8831297e31ea032c02d000613fc0fb80050466587a001c96512ce287c0158c2b01c202645f380d1000606649e680f118fe07bc0a58c7314be17940328c7d129e)))) (q (q (ReplayFast.packedGroup 6 0x4fc03188d3158e2b042c7811c827f00a4511967b190104e6b5c8aca81ff04fc53c80ff172212cc09c40ff810a03fc53c81f70422005c5cb8013027e05742e884b3171a2e3c27f800517160a0c93240ff802e2e5c0ae89e515ea2e240d4815716f255fc5c886b304862e2a072c6b30485024e072809302c603fc7f5413f804604fc4468b96827f004c167815d00962e2209ccb8f06f62e3208fc11f117104de0f581e900c504d60f782e6825b072444988bb27a1049ebbc811f85d2224a074c01715d9018e00b89cb267601fc4e38063138a047c4d889bb07224fcc4df4063938e005c4e58063136a047c4d880e913760e4409340e9938e5964aee89c92fda26cc16a80e9136d049e12293f680c7018c00b89ca80c7018c1bd89c080c7018c27989c080c7270c4e089c700fe174408f89b109d626fc2f080131d4207e44dd80df07225c4c469806313925db40eb836906c1018e08f89b1072201fc27589c70e5a198cabf89b90d6a018c710411f802e272c99d89c10282271c03f85d1137607dc27f97f7295627144dc93d9137d046e0aa81f709fe0de41fe8c52822f0624a64871d255e0bf4144941f3046031ca0240d985a61ddc9e140558d020152044ce9d00fd01e606985e10e6a0b7c0f9839d0ffa1fd43fd87751066223c991844d2ef201e42b685cf0b9637bc2cb86af10e601543a2866707ed017614796ec8067063c3fe8833279616bc01992bd0bb615b402e854501a61fd43f381b7027e25b404481490c220b2204ec043001501be2f08b98804f004433a40178026009c00b8153069a0aaa013c02701b2005c03780270026143439c93cd062618f4b2289612ace087c196847080df4cec00981530e724f3418986fd00de236c4b096070a6101be9e68153002e13d4009863d04a21ce4016896103b211a4055800f00de0952013c027062901be0b5809c804f005c9e686f9021e054c013864d077e059408381530c9a009c0b28117077e0c349e68153005a193417b8029038e0b5c0b68c8d169e027405e8e52804f045c1df801709ea054c39c93cd005a009cbf7864d020d009e37780270df2010c0dc84630016351cab3838b02d60a648e7841f257601bc8a78883045a447208bd3cd02a6005c1df811706760f4c013864d0df213d408d811f081a5544218830d1faa5aac0c288cb25762ec208fc64d07a6005c19d811b279a054c1df81170dde009c37c84f51f22351cab391cf020e4aec0ec873908c61b0208dc3bf279a087410c894e822f0cec1e98645004e193437c840b056a0dd408d8117129d046e08d800e822700e400840178e72004ca29870112421c0c0898153024e0a9c6d89439002e398408f802c824f1ce400987010d7e514cbad81138026044c0a98739279a1c0c38086bf0cae0e2c093812d2ace128c186939104620b2a096c2a7024f1c0c32b87390e02515c4178113279a0aac14586bd2ace4ff4186939114ce524a089c0130e06042c15540d982162582067d4cb010902be0578c57194228ac63e80cf166a06a41e08ca4819f28ac56481ef19424f346528c7d019e2fcc0c584f703ee0714a1f97f7018e4d3c2f689ac819f24e405a938c815f065436680af299249aa057cca1015e329463e81950d9a28acabf8bf30bc60344740888926120adc13e8386815f0654afa92a726b10146a0496b5247d010e03b8051110602bc11f807700a2033c1e980430026433c2a783df100a1d2484e8411219a101c2f984de815f01dc05740cf80d201dc028823f09aa08fc03b8051019e004c2038411218a43342b6810501b20a4a082c3d70272107c21e88fb219503662f9909c819f01dc0288013019e433a06bca6d026e0e0a06ac01100fd033e2e68068814f02d4828844103c101f6008825280cf00440098ec4800701f40678067279a035c00182c703e2029c52c8cf519963374991891b0eda0d141a4882b189623340918cf28007035c0338013025201f400140a781ae03549e6801300fa12cc0538a5081af019c9e6801300fa033c99d8aeb1596272c576873503e62b7c4b9895112362a1c2c4834506962ab4aff837d078631aa06ac07d019e4cec03393cd01aa2bac56589cb15da2b7c39a8e4f12360fac1a594b51559035603393cd002604a403e80cf00060b1c06a8a5919ea3374727891b07d60d24a5a8c4a80074cec03393cd194628b40018c8b03de0044991876d105623349e58c9f09ee391206ac067279a004c094807d03e20d5c0538a571476290447e8067002207dc9e68685149613fc00283b0814f4f3406782c700ce07c41ab83b90ffa1dd448d80f5196202d40088ec509fe335203ec0cf2676019c9e68199014e004400981291996021403f8a3b199207c41ab808108a601f465887f90fea034c2ed88fd0fbe4c2422a858d12024b342598cc12c1a08cca6b8c3e814f01dc067933b00ce4f340538ccb010a01fc51d8cc903e20d5c65885db2a4e23f2053c01300ce029c27f83ef04a5029e0098067025201dc99d93cd01ae03540539163068a03b2053d33b279a2bac56589cb15be06cc1a280a708f90356033812926764f34076933b279a0d1406a847c81af019c03b80cf26764f3452c8cf5194a2bb466e80810366008c1a2916301ab0f0c13840cfa676019c0fb93cd29e61cf400985112d7e007c06780d701b2035403b808500fe) (q (ReplayFast.packedGroup 6 0x3c454b80b1156e1744272838d283102260038063015e005c0cc8088800f001c00b8c03000e005c50380af01ca30841d98c0e800f07c40578735073a020407982df000e03dc1cb8e9d072213a40bd8385078e1ff43fa89490796026c05d8775126a024c06c40f78b7602bc07982df03e2039407b8b1509fe5a2460080b505ce303207bc0070b7602bc07984530fee221c07b84ff02823efc08d80b1071a1edc07c40f7815e0bc41d98b0c800f16ec07980f7000e03ec1bd820d09662c4207dc0af17fa0ecc60440f7815e03cc74e8bfd0b760dec07980af1d3a03dc07cc4b317f503de0728c00800f02bc07982df03e203941d6808100962c5460d81f7031613dcbfb938d287e03149a7800718020a5413b81230ba216241d393c681e716ec0728a0506ae02bc07b95cd0fee221c07980f9139e04444fd40f9815e07dc27f820d028228044fd94ab09ca17444ac80b081ef03945028357075a07c4057802b0ba203dc08c81f709fe08340a08a01295613943599691016103de057802b0ba20394502835709d6444c35980f3896603ca03cc079185903ce4ff837b14010396040804b02661cf42d48369268e08ba064c079092d02be0578017183d02be54c80af162616eca798c1d0282046c07940af815e2a640648bd50692576c3fa814b140607cc1ce808100960da460e85bb01ca03ce2598c1681cb280c1bd8c19181605ec2b940af953203245ea8349072216ec040809d002602bc370848709161ae2064c081009603240998c1c81932a642dd83570966305c1bd815f0cf612b40c98c1881634cec0588be315162f844fb8bd917b60ecc5ee40b1acb2005c5f280b1160e53cc2dd40b197b22f844fb8e9d17b5020611f933b000a005c07280c901620204044ca9d01122972040c049002e004c09480e50192001405881f300960a6c04087fd0eea4c8c5fb85d130062c5a072c0c9000a02c40f9804b0092000c00981290ba201fc14d80810ffa1dd406cd32317ed032600b8005016207cc025804917fe307c00980110e5e04a40348a9906a602041dc8f1d0ffa1104b1540b18092280c4fd80130252174400b8a068097005c5b6804902ba004c0258b62814b25840c180c9002602848d8814112c206f49e697e726aa019c35c80028143004c050818301621a940528537270e0a8c1558ea701f251da052c013014a0aaa058c0130161028618a80f30141029618e80f30026060c06c80e505460294a3b83c3132903ce00982a30a5a0c5206cc31d0026036411582a281cb168c009866b0ce21a4c18c80d986521a32058c0a10a5a0a8a057c173016102a60318aa105be2aa203ec34504fe088c13c407185122c9a033d647028200143e18c9305be5c2c00984ff003a01f2013c32f0251007e39685d109d604b200cc5e913f10016042801f03ee001400c8017002603fc0138a291946321c64d81af158e1f0c2728417010202741b6806900ce012415587cb1de23dc41518241036a051c7824067882e328c514932309de1db45f88851049a241462a4027800a006400b80ff00ce009c03880fb159501c600b8019000a019c01380ff0ba25f2c449807114420ba45134071802e00640028067004e03fc03888e3158901c600b8019000a019c01380ff003e080456084b3190632040a0811a804f32941368c9d19121cb4093401f800a006400b80ff097e007c033802700e2329464e8a2b01ca3222038c58f015e1744be5889311161e5c3ba87f31052221c03880bd01b207ac05480f7088e321404081cd0d665b140d586312e0d01c6510890f144d019e07f82cf092a0b742c78a210992289a00fc4bf14522ccc6518c871936328405e81eb0e56034c487817b082e215442b885b114a1dcc41388310f320b4c07984450896195413082650e1e1b6c3484005807200440338135003e351c002873d01fe01c408084110afa0e92080c0ff000a04d400f8017002600e4033807100324c44094807d093a04bc28184892b7d01c66a38013037e00bc209941702023c2a033c005026a007c00c8039022601c498881390026019a038c0170239019e6a3956706ce01c4441816127fa019c880413981fe04d400f811300324c446a38017002600e439e807d0a0601a4434831f06ce08ea033c50d08cd009e5998b37165a047c598401f8032019c286873d0072004c00f802680cf00e4033411d94462cbc05e811c826b004c01c873d003207dca78801f004e53cc00b8039016a04760148a23192a320409a8632800b004c01c873d003219bc21480270cde006439e8429002e004c01c80ff00d204a4008807d025e143408e8503000a5f3470e8869080a039c12a846d03590476094801729e60dda07dcca3145a59ec6454019823a00641bd801701f60b3c0098377025103ee07f813f00c6234c5638a6301b22b02057ca2d01b2322a00cc11d015e00e400c8b330052005c6518a2909e6321c169876f0f2223c41ea8c54803302bc01c811d01be005c07f8139029228b459b8c9901020534c01876d0ee620ac00c837709e6322c51680d3279610549eb8c59073e05e407d4019807200620a4c0af0072028a09cc039002e004c0978128815f005c057801301fe052409c85d102520aec25988d282932b1c2598c9682030ffc9c9852f25fe040208ec4f701fe53c4b5f80af0e521c4c9f08415041a) (ReplayFast.packedGroup 6 0x4c2db813d0f5e202c11f82a32d76538418f857b2b260af40e093890e261122019c00b0062009c11f8001074a4c4c2094027847e000491a824f0af6009c00987c105560a8c019838f2dc100ce9fe83148063006401e8307002616dc005803304d60d941ae8369060a0004b5d90b52aaa124c1ba8031078a188c00b8b2512fa0b8201ec033001600041388227007a187c2ad8013216a07b201ec315001600041388225007900ce00c800b000209d4113827b060e004c2b28045060a565caaa84930c9204f43d78863044a0d942f387c105464a9c92d8143060213ec1c180150a1600ca022c2ff03da0bcc14b8b7f286d00fe09091cf2afe5552005c00b0026000418383050b6e00fc024804500da220c1a1404b8656007a022c00111060afc00c403f8016004c18385b7060a000411f835d06ca00fc13583c50f820a8c2d085a7008a544488a403f8002540a018c001008e027c19d83f30199005600b8b248017002c00a80278002007400c8315004e093a00ac00b002a0004138802780260f0a00ac00104f60c54009855b04e215ec0058053002a009c05682a2802b0cdc19a82fb067e031414f400b8016004c07089608017002c00e831480174cec000803f04f609c42bd861f0ab607b4009800b047a099c00a802106520a42005c00105ee00fc1848013047e0a8c7188031002e1354005831b14e202aa01fc00104f609c42bd803f047a00540e94045815a0374681403f862a00041388229007b004c0c840338a565b5c0469217242a082c2764027847a03740109760803b000400c824f246a156c050938880174c9c005816d1da90006000801d0047004c1ed401d8002004c5308019082209cc1e181d880031034000400fa79a021c060830705b256a400d40018002298400c836504d2038c0098411011e101c0118961037e06641c1801d06f203f400782e1093213541cd87a70e8a1924a8c80748047298400c839b0f4e1ecc3a28269068a00ac042807f2dae00f405b8033004e573401184b3017d003e3248a612a32003a01ec26914c200acb6b80b722f20184887403394c25b5c134803f016e546c8874027adae45e471e910e80031034530841107361ebc40580130c920efc03b809d0032023c4918033007a101c000804507bd000600c80130c92005c0258027093252d462480510ba24904919868f0001009e00b82e121da5aec04c9601004d012e01f917901d6460201ec02b00fe5b5c0b690228067019445f402781be0dfc02889370972079c624402385a237a200fc3a500334cec00c815d000a07c40118039004e00cc00f805527a61fec44780390cfe0574493892901922e6200fc033003e008c39e8039000a005c0ae838d2d7e00f43e68b81023e2df201ec023003e004c002802702ba062408b959f290a001c01e82a3068a5b2a019c003003f009c0118039003200140f8801702ba00cc9e987fd003e2c140258ba4803f001400c81f1004600e4013803300aa0bc433f81f100aa249c0ae806f003d01560ae816f026100ce01980230072006400281f1002e05745798289011201541c882f115e20d244578af880ab008c00b8af300660a240448027000a05745d28347033900ce0138023007205740028735002e001c068803315e601545828ba5017a174ca1383470eda4c240404055807200140ae839101460bc2019c027000e008c01c8019000a07c400b815d27a61ff43fd888f00660574740804b160900ce00b8ba500660bc2025c16f1bc900ce0118007004e0574002801903e200e49e987f526124cdc0ff85e30cfe007e0ae801f125207c49e980791731009e0118013002e00e4013402380aa00cc009804b002e27cc00c800500460d5c0f896bb13ce0cbc978818702de505202ac04b0066005c4f98019000a008c1ab81f102ba5b643fb888713ce0cbc0b789590756278a025c033002e0124025403380320014011815d08a61ff43fa8775261202bc02a809709fe024c00c8023002e0ab41d58032812f057400c80050046015422987f526121ff43ba8017278a1c4c05782ad1852025c019c00502ba114c3fd888f0fee221c3fe88330eea1fd41ab81f1006605bc1d985d112b22df2019c7e702ba001416f87351252249c5cc87cd16f6034c2f093cb2646125cbbc8e530346026c2d7858d006619849f58752815f004c0028007266e4f9ca1340558032005c002802302ba015404bcba507662eba02ac019000a008c04b815d08a61fec44782df0e6a3a740168b990bc2125c02a8b9f09660eba04bc15d076e0bc2049c017177101563fb88870fea0e74359805512390206040808985ee086c0ed8380810309f41449337000d012e009802680334cec00988d3002e13c409440078102012caee85bb000e27e4040804b012e02240498b09003213cc5f7824b17d1006600380130102012c04b801717ea024c58484eb003205dc0448ff520ee1f042e24093800e02040258097002e05dc0448bf509fe05041068bef09ca004c83b40898b76001c5f8801717ea0204025808917e6024c0578bed06f62fbc5f48963012d02be0038a8d01125bc2049c007151a02245f9848d000e005c5fa8bf10102012c1bd8bef17d2132404b4089824a020402583690ca60c52003c007015e0eb4040804b002e16ec031831b153a07cc0448a5d03ee13fc0a0820d2956))) (q (ReplayFast.packedGroup 6 0x27c00480a91649001e0018313008a0d7418980130f82003c00585650502027c01480bd000e02ec170816b06c6005c048803300b1002e009800f0a320aac027805b06260a8c0188703013e02a405881f71649000e0098003060e258400795ed0c8e0a8c016800b003a023c021400b80261f0415186472bda003c1f28e6508fe14fc9f695a900360084b7782750016024c1b580b4805b00641b68049015e0e92001c003002657b415187c1062624eca8880452dde0076209800b84ea144c060400387ca2584009947700b6003c0018055010a007434280970131000e00184ff0015007603482cf11a61a1400e400f80de00d40078013006e1b449e687c1007a060c185969904a20ccc016403d92c2042c01e808c806f02340078013006e0c2c03680c30d0a33ba01bc013006a1924040807b006e06640208307050a01d2020c0c3000500de03d8035010202340078013025200f4183807500e6040c162807900e62c94bf58036807b004c094807b010201b40fd8072806b00d49e6853f12c100d60078013025200d418389610f2a0b642b1803d0f8201cc027836300f21b7c0e14035810e2582007c15300de008c0098129011a151403d803500d2023c04888170f0a08fc031856f008201b4183896100ea0a8c3e08103001e020493b81992915003e007853e80870de40df404180261a1443a860b0c1a012c03a8fa5054500d60098129011a15140388035011a05ac06a808107be0abc9be880d033200343b1817100820252013c09d008601bc03f8089129a09ec013403f855a011a003c03f000d01f603e80068003000408240998132001a061c0010219012615680488183050c003405b8002016a05fc001046d02f685a8006817700041b840b9800223b205bc2ad053902d615690ec816344dc00340af94ce001a056c00124a502aeb00800681535aec00340a3855a27d204fc2ad2229026e156831a812f0ab493540939312001a046c0012155022e00090c281130004866408580024412041c0012181020600090a080ff0004867407b80023ffa03cc001215101d6000909a80e7000484f407180023b92037c001213901b600090ae80cb00047cb4063800241fa030c00121a1017600090a280b3000477c40578002403202ac0012211013600090a48097000485340478086001c00b8c49142224dc02880db019d01062fd858f058100b600b81c2804b05a4016401d800256b2008c3690031002e00086db1f9100260008197067642c408a939a8003004c0008011003a011c000c041068a002c00083db0096095c012800906250096020802b0002096401283ef0105010609485510096002c00083db05560c4c01787bf009a0104081877d0f5e1dfc4058055057e5d0412a4055a59614fa026c0010f41012e0088018808f002c1874037802e140a008c013002200dc155800104e200ee0268150806f0044005830c802308fc26a803b00220d741b28013047e002c0008f69237e00dc10487af0efe25840739063242a0c4c017810b04ea33840b5812b0332141201dc047036200ea023c5cd00aa00ec11f80010022011cb6e87a90e921e9c3e7855106ba004c0058ed51e62040c02b802f1ece027c0258f651e3a09d42f986a305464a9c7b085af125a16542b3851d047a0bd4156838d05c5012e008823f0002015476a809f00163cc42a8804a80ab08fc26a805480af002c189405580160154017831280ab015411f80110aa2002c0b58057237a040ca97405780aa05ac031803b016a08fc0008011008e5b743d487490f5e1d842a8835d06d20d94009817100ae016403d813704ea017467085f301524bec077883f2d76075455c83a10cca15a4158405da2d2381c0cf4055807608fc0008011008e5b743d487490f4e1f3c2a883650026002c8198313067600bc8308a1920b209d481185a500e617cc41f82ad05660a8c03881d50a3a0b8c1c1838d01fa0bd201dc5e70023004c1ed840b002608fc0058001002201547c18f3d1dba152c6aa87ad113a258401d955102b612f4ab54055847e1544008840b000209d4009800b12c200f404f806100aa3ce476c853f033255aa008c40b002608fc005801100ba476c1fc907880bb004c008823f006e08243d487490f5e1d843bf87a70e8a152c4c8805d02d62abc0b8401192c208fc205800104ea004c0058011007a01941e6806180c20a8a032c00b205a0fe48a8401192c2013c01b840b000209d41b483650026002c189803d0ac600442f982a30f82075436882d90a7e53049f680c30b4a0ce487640618626158c02797db27665c349f680c280bb10048344011806e08fc10487a70e8a1ea43a487af0ec215444c8801100fe05ac05c4055847e49243d588810016000436f92a91dae3cd4025c1a52ad500f6aa88a09062500ee0058001059a3e0c6bc8f3c80170004005840b007600f401d800b081600040098305060e012c00c89e112c2021c024825704b2022cb5d8dbb2aaa15547bd404580960db201ed235003100ee005840b000209ec4b0804f00260c1413a832b006200ec29f894127da14a47df81f7040d00ee005840b000209d413d8013065625840188307060a1244aaa8fbf0a7d00c615187c1009e043c35181bb006244dc14e4033805200ec076403185fa0172013c5f302b9002e019800b0062009c18383050002) (q (ReplayFast.packedGroup 5 0x10440098003000e02844b080090ab61c9400c82710076001c00180a10012156c392801904e2168400080130546102c18680050c3e04a4038808100f630d42a79037009a003421983228013000c0038315001209c40524009800e0c3c00987c1062a25842e283dc8003000c003801305460284205807f011601bc000855b0e4a00641388009000b0c34056861f0009000604597a1010601fc03083150db60004964851f02110026000802a800f4cec001841100260f6c001802f0816002c00987c10546014c2db83450626001c11f85a90b42169c1ae96c90926002404f80bd06c60092005c003005e102c0038013054616dc2d385a1047e0d7418996c90926002404f82810152005408a4009831a01ec040912b0095001e001802f0816004c003867f007201ec040806d01864e7a003c003005e0d142c480192dfe001c02f88db035a01c2003c36d000600bc18982f9081646c4acc96fa80074cec00180130012003c0c1800b000e553c9ca80d70555003e007800700260a8c004800312061f0418a830d16b60064320977b02ce023c37880c105f202da007c0090006002e00880e306be0da44c140098012000caa7801308ae0aaa004c00300260da41558039010e194ca60400581360302001c003068a002400580050136025c1a880b901460c2496280b4800b000c046800b0d1e00241a280070426001413d8077002608fc0c183c3001e5a64b69804b00ea005c18b92c51b12290c64687d10e9202cc2cc4017868a00fa007c003068a001c00580090426001400b827a8017000c0048345000e084c002827b00ee002c04d809702da1a3c02b400b868a001c109808d00f61a3c0b68ac915d202cc4e440058032001403382e500921f0c649835306aa03a42f180d105720e5a004c003068a004c0048183000e003c00580ab00fa0f0c5088c4905be101c00d814505b6323200dc00b002f04ec0b3400f80060d140038009002604a4046890301520f0c00c868f015601f450884b9126e01dc206840701020174053952b00ca03d4439887711f21db494e8881009a1f9c1b9834f283500260018009001602ac0838003068a001c004800b00260c54af6864701820a8a005c019000a0d4c469400980060d144818009003202ac0834009802604a40018345000e0234481807b015257b400c80ab062a284462484b90c8e19642f8816d0d1e024c06080511592032c152838d1231000e0098003004d001e139801e8007008c00b8013001e000c003830712c20a8ca6088db047e19243e08009018e002c40b8407013e005c1708499006602fa005c1f704ea505c9ca806b03e90026009800f03b2) (ReplayFast.packedGroup 0 0x133b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37115 : (runProg 6 (evenMask 217) (s37115,get4 s37115 0) p37115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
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
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h112
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u100 Z2061 100) 104) 112)
  have u120 := (R u112 (R u104 (R u100 Z2073 100) 104) 112)
  have u72 := (R u112 (R u104 (R u100 Z2074 100) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s37115 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R Z7040 u82 82),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4808 u72 72),Z7682,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5479 u102 102),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2884 u40 40),(R Z6350 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z158,Z3813,(R Z7176 u82 82),Z158⟩,⟨(R Z1044 u22 22),(R Z4932 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2171,(R (R Z5725 u42 42) u103 103),Z2171,Z2171⟩,⟨Z3073,Z6607,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z411 1),(R Z4100 u76 76),(R Z7288 u82 82),(R u1 Z411 1)⟩,⟨(R u90 Z1271 90),(R Z5070 u120 120),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u112 Z2390 112),Z5955,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3227 u94 94),(R Z6768 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4600 u102 102),(R Z7528 u88 88),(R u15 Z634 15)⟩,⟨(R Z1494 u94 94),Z5253,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2634 113),Z6118,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,Z6879,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3668,(R (R Z7084 u88 88) u94 94),(R u65 Z25 65)⟩,⟨Z941,(R (R Z4851 u72 72) u103 103),(R Z7709 u94 94),Z941⟩,⟨Z1893,Z5508,Z1893,Z1893⟩,⟨(R u113 Z2952 113),Z6410,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3849,(R (R Z7205 u82 82) u88 88),(R u65 Z221 65)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R Z4980 u76 76),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2215,(R Z5750 u120 120),Z2215,Z2215⟩,⟨(R Z3118 u108 108),Z6693,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4180 u120 120),(R Z7343 u94 94),(R u65 Z452 65)⟩,⟨Z1362,Z5127,Z1362,Z1362⟩,⟨(R u49 Z2522 49),Z5991,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3257 127),(R Z6798 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z688,(R Z4684 u120 120),(R Z7556 u88 88),Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5282 u102 102) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2683 100),Z6166,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3464,(R Z6909 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,Z7108,(R u1 Z43 1)⟩,⟨Z971,(R (R Z4882 u72 72) u103 103),Z7766,Z971⟩,⟨Z1943,(R Z5630 u103 103),Z1943,Z1943⟩,⟨(R u90 Z2995 90),Z6486,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z270 u22 22),Z3881,(R (R Z7227 u82 82) u94 94),(R Z270 u22 22)⟩,⟨Z1174,(R (R Z5004 u76 76) u103 103),Z1174,Z1174⟩,⟨Z2295,(R Z5806 u102 102),Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z6723,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4352,Z7452,(R u90 Z504 90)⟩,⟨Z1392,(R Z5163 u102 102),Z1392,Z1392⟩,⟨(R u113 Z2540 113),Z6031,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z6818 u94 94),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z719,(R (R (R Z4744 u42 42) u72 72) u76 76),Z7596,Z719⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5304 u120 120),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2743 113),(R Z6211 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,(R Z6958 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,Z7134,(R u1 Z104 1)⟩,⟨Z987,(R Z4909 u76 76),Z7849,Z987⟩,⟨Z2112,(R Z5678 u102 102),Z2112,Z2112⟩,⟨(R u63 Z3019 63),Z6562,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4040 u72 72) u120 120),(R (R Z7247 u82 82) u94 94),(R u79 Z343 79)⟩,⟨(R Z1203 u22 22),(R (R (R Z5039 u42 42) u76 76) u120 120),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2347 u111 111),(R Z5841 u42 42),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3198,(R Z6748 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R Z562 u76 76),Z4508,(R Z7508 u88 88),(R Z562 u76 76)⟩,⟨Z1425,Z5211,Z1425,Z1425⟩,⟨(R u113 Z2573 113),Z6078,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3357,Z6840,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z751 79),(R Z4769 u72 72),(R Z7635 u94 94),(R u79 Z751 79)⟩,⟨(R Z1737 u42 42),(R Z5451 u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u63 Z2814 63),Z6258,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3577,Z6997,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R Z7045 u82 82),(R u1 Z7 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4827 u72 72),Z7687,(R (R Z885 u22 22) u26 26)⟩,⟨(R u100 Z1854 100),(R Z5483 u103 103),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2917 49),(R Z6362 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3826,(R Z7184 u82 82),(R Z165 u36 36)⟩,⟨(R u86 Z1051 86),(R Z4953 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2181,(R Z5730 u103 103),Z2181,Z2181⟩,⟨(R u44 Z3087 44),Z6622,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4120 u76 76),(R Z7292 u82 82),(R u1 Z421 1)⟩,⟨(R u90 Z1324 90),Z5091,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5963 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),Z6776,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4620 u102 102),(R Z7533 u88 88),(R u79 Z647 79)⟩,⟨Z1499,(R Z5259 u102 102),Z1499,Z1499⟩,⟨Z2647,Z6130,Z2647,Z2647⟩,⟨Z3436,(R Z6884 u82 82),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R Z7089 u88 88),(R u65 Z30 65)⟩,⟨Z951,(R (R Z4856 u72 72) u120 120),(R Z7727 u94 94),Z951⟩,⟨(R (R Z1918 u102 102) u103 103),Z5596,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u113 Z2958 113),Z6418,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R (R Z7211 u82 82) u88 88),(R u65 Z232 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z4988 u76 76) u120 120),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z5790 u102 102) u103 103),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R Z3122 u108 108),Z6703,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z470,(R Z4219 u102 102),Z7359,Z470⟩,⟨Z1367,Z5136,Z1367,Z1367⟩,⟨(R u113 Z2527 113),Z5999,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,(R Z6804 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z692,Z4704,(R Z7564 u88 88),Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5287 u103 103),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2693 100),(R (R Z6178 u82 82) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3489,(R Z6915 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3727,Z7116,(R u65 Z63 65)⟩,⟨Z975,(R (R Z4887 u42 42) u72 72),Z7774,Z975⟩,⟨Z1989,(R Z5650 u120 120),Z1989,Z1989⟩,⟨Z3002,(R Z6499 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3885,(R Z7232 u82 82),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1180 u88 88),(R Z5010 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2319,(R (R Z5815 u102 102) u120 120),Z2319,Z2319⟩,⟨(R u127 Z3164 127),Z6729,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4364,(R (R Z7490 u88 88) u94 94),(R u15 Z513 15)⟩,⟨Z1400,(R Z5167 u103 103),Z1400,Z1400⟩,⟨(R u49 Z2544 49),Z6039,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,Z6823,Z3320,Z3320⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4749 u72 72) u76 76),Z7602,(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5311 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,(R Z6223 u82 82),Z2753,Z2753⟩,⟨Z3543,Z6974,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7143,(R u65 Z118 65)⟩,⟨Z1004,(R (R Z4914 u42 42) u76 76),Z1004,Z1004⟩,⟨Z2122,(R Z5691 u42 42),Z2122,Z2122⟩,⟨(R u63 Z3037 63),Z6570,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z359,(R Z4052 u76 76),(R Z7253 u82 82),Z359⟩,⟨Z1247,(R (R Z5054 u76 76) u120 120),Z1247,Z1247⟩,⟨Z2358,(R Z5846 u42 42),Z2358,Z2358⟩,⟨Z3202,(R Z6752 u82 82),Z3202,Z3202⟩⟩,⟨⟨Z579,(R Z4520 u102 102),(R (R Z7512 u88 88) u94 94),Z579⟩,⟨(R u90 Z1435 90),(R Z5219 u120 120),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2595 49),Z6090,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3378,Z6846,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4777 u42 42) u72 72),(R Z7641 u94 94),(R u15 Z759 15)⟩,⟨(R Z1763 u102 102),(R Z5456 u103 103),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 Z2850 127),Z6282,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3591,Z7006,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R Z7052 u82 82),(R u1 Z15 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4836 u72 72),(R Z7693 u94 94),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5491 u42 42) u120 120),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2927 49),(R Z6378 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3830,(R Z7189 u82 82),(R u100 Z183 100)⟩,⟨(R u86 Z1058 86),(R (R Z4958 u76 76) u103 103),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2185 u108 108),(R (R Z5735 u42 42) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3093,Z6662,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z434 65),Z4148,(R Z7312 u88 88),(R u65 Z434 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5096,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z5974 u88 88),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u63 Z3247 63),Z6789,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4644 u103 103),(R Z7538 u88 88),(R u79 Z658 79)⟩,⟨Z1516,Z5263,Z1516,Z1516⟩,⟨(R Z2668 u36 36),Z6138,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3452,Z6893,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R Z7094 u88 88),Z35⟩,⟨Z961,(R (R (R Z4869 u42 42) u72 72) u102 102),Z7738,Z961⟩,⟨Z1929,Z5603,Z1929,Z1929⟩,⟨Z2976,Z6446,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R (R Z7216 u82 82) u94 94),(R u65 Z239 65)⟩,⟨Z1132,(R (R Z4993 u76 76) u102 102),Z1132,Z1132⟩,⟨(R Z2241 u111 111),(R (R Z5795 u102 102) u103 103),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3126 63),Z6711,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4326,Z7395,(R (R Z483 u26 26) u42 42)⟩,⟨Z1375,Z5143,Z1375,Z1375⟩,⟨(R u113 Z2531 113),Z6017,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),Z6808,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z702,(R (R Z4733 u72 72) u76 76),Z7568,Z702⟩,⟨Z1627,(R Z5292 u42 42),Z1627,Z1627⟩,⟨(R u49 Z2707 49),(R (R Z6190 u82 82) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,(R Z6947 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R Z7122 u94 94),(R u65 Z70 65)⟩,⟨Z979,(R Z4893 u72 72),Z7805,Z979⟩,⟨Z2095,(R Z5656 u42 42),Z2095,Z2095⟩,⟨(R u90 Z3006 90),Z6539,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3990 u72 72),(R Z7237 u82 82),(R u15 Z308 15)⟩,⟨Z1189,(R (R Z5023 u76 76) u102 102),Z1189,Z1189⟩,⟨Z2328,(R (R (R Z5820 u42 42) u103 103) u120 120),Z2328,Z2328⟩,⟨Z3177,Z6736,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z525 15),(R Z4436 u102 102),(R Z7498 u88 88),(R u15 Z525 15)⟩,⟨Z1404,(R Z5173 u42 42),Z1404,Z1404⟩,⟨(R u49 Z2548 49),Z6054,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3325,Z6828,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),(R Z4756 u72 72),Z7619,(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5436 u42 42),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2767,(R Z6231 u82 82),Z2767,Z2767⟩,⟨Z3555,(R Z6982 u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,Z7150,(R u65 Z129 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4920 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2131,Z5707,Z2131,Z2131⟩,⟨(R u127 Z3051 127),Z6587,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z374,(R Z4080 u76 76),(R Z7262 u82 82),Z374⟩,⟨(R Z1256 u26 26),Z5060,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R Z2371 u42 42) u48 48),(R Z5866 u120 120),(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,⟨Z3211,(R Z6756 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u44 Z583 44),Z4532,(R (R Z7518 u88 88) u94 94),(R u44 Z583 44)⟩,⟨Z1452,(R Z5238 u102 102),Z1452,Z1452⟩,⟨(R u49 Z2606 49),Z6098,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3394,Z6859,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z764 15),(R Z4782 u72 72),Z7648,(R u15 Z764 15)⟩,⟨(R Z1786 u36 36),(R Z5461 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2870,Z6298,Z2870,Z2870⟩,⟨Z3604,Z7024,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,Z7069,(R u65 Z21 65)⟩,⟨Z935,(R Z4843 u72 72),(R Z7697 u94 94),Z935⟩,⟨Z1875,(R Z5500 u120 120),Z1875,Z1875⟩,⟨(R u113 Z2940 113),(R Z6398 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3843,(R Z7201 u82 82),(R u1 Z200 1)⟩,⟨Z1065,(R (R Z4963 u76 76) u120 120),Z1065,Z1065⟩,⟨Z2189,Z5742,Z2189,Z2189⟩,⟨Z3108,Z6671,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z446 65),(R Z4160 u103 103),(R Z7319 u88 88),(R u65 Z446 65)⟩,⟨Z1343,Z5116,Z1343,Z1343⟩,⟨(R u49 Z2512 49),Z5982,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3252 127),(R Z6794 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z671,(R (R Z4664 u42 42) u120 120),(R Z7544 u88 88),Z671⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5277 u102 102) u103 103),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2672 u36 36),Z6155,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3458,(R Z6905 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3699,Z7101,(R u1 Z39 1)⟩,⟨Z966,(R (R Z4874 u72 72) u102 102),Z7746,Z966⟩,⟨Z1933,(R (R Z5618 u42 42) u102 102),Z1933,Z1933⟩,⟨(R (R Z2990 u26 26) u42 42),Z6459,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z251,Z3877,(R Z7221 u82 82),Z251⟩,⟨Z1154,(R (R Z4999 u76 76) u120 120),Z1154,Z1154⟩,⟨(R (R u44 (R Z2265 u42 42) 44) u48 48),(R (R Z5800 u42 42) u102 102),(R (R u44 (R Z2265 u42 42) 44) u48 48),(R (R u44 (R Z2265 u42 42) 44) u48 48)⟩,⟨(R u63 Z3137 63),Z6719,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z492,(R Z4336 u102 102),(R Z7410 u88 88),Z492⟩,⟨Z1383,(R (R Z5157 u102 102) u103 103),Z1383,Z1383⟩,⟨(R u113 Z2535 113),Z6023,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6814,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z710,(R (R Z4739 u72 72) u76 76),Z7591,Z710⟩,⟨Z1631,(R Z5297 u42 42),Z1631,Z1631⟩,⟨(R u113 Z2732 113),(R Z6199 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3506,(R Z6951 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3739,Z7128,(R u1 Z90 1)⟩,⟨Z983,(R Z4903 u72 72),Z7816,Z983⟩,⟨(R Z2107 u42 42),Z5662,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u90 Z3010 90),Z6555,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4016 u72 72) u102 102),(R (R Z7242 u82 82) u94 94),(R u15 Z317 15)⟩,⟨Z1199,(R (R Z5028 u76 76) u102 102),Z1199,Z1199⟩,⟨(R Z2342 u111 111),(R Z5831 u103 103),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3194,Z6744,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),Z4468,(R Z7502 u88 88),(R u79 Z551 79)⟩,⟨Z1414,(R Z5190 u120 120),Z1414,Z1414⟩,⟨(R u113 Z2568 113),Z6066,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3351,(R Z6835 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z745 79),(R Z4762 u72 72),Z7629,(R u79 Z745 79)⟩,⟨(R (R Z1733 u36 36) u42 42),Z5443,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u86 Z2788 86),Z6246,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3561,(R Z6991 u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z146,Z3797,Z7170,Z146⟩,⟨(R Z1021 u88 88),(R Z4926 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2167,(R Z5720 u102 102),Z2167,Z2167⟩,⟨(R u127 Z3062 127),Z6594,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4088 u76 76) u102 102),(R Z7270 u82 82),(R Z378 u40 40)⟩,⟨(R u90 Z1264 90),(R Z5065 u103 103),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2381,(R Z5887 u82 82),Z2381,Z2381⟩,⟨Z3220,(R Z6762 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z621 15),Z4551,(R Z7522 u88 88),(R u15 Z621 15)⟩,⟨Z1468,Z5247,Z1468,Z1468⟩,⟨(R u113 Z2623 113),Z6106,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3403,Z6870,Z3403,Z3403⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4802 u72 72),Z7658,(R u112 (R u79 Z794 79) 112)⟩,⟨Z1791,(R (R Z5474 u42 42) u102 102),Z1791,Z1791⟩,⟨(R Z2880 u40 40),Z6314,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3616,Z7035,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R Z7041 u82 82),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4810 u72 72) u120 120),Z7683,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1848 100),(R Z5480 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2885 u40 40),(R Z6354 u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z162,Z3814,(R (R Z7177 u82 82) u94 94),Z162⟩,⟨(R Z1045 u22 22),(R (R Z4934 u76 76) u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2172,(R Z5726 u103 103),Z2172,Z2172⟩,⟨(R u44 Z3083 44),Z6615,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4104 u76 76),(R Z7289 u82 82),(R u1 Z414 1)⟩,⟨Z1287,Z5071,Z1287,Z1287⟩,⟨(R Z2399 u102 102),Z5958,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3228 u94 94),Z6769,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z643,(R Z4604 u102 102),(R Z7529 u88 88),Z643⟩,⟨(R Z1495 u94 94),(R Z5255 u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2635 113),Z6119,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3432,Z6881,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,(R Z7085 u88 88),(R u65 Z27 65)⟩,⟨Z948,(R (R Z4852 u42 42) u72 72),(R Z7710 u94 94),Z948⟩,⟨Z1894,Z5587,Z1894,Z1894⟩,⟨(R u113 Z2953 113),Z6411,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3854,(R (R Z7206 u82 82) u88 88),(R u65 Z225 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R Z4982 u76 76) u102 102),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2229,(R Z5751 u120 120),Z2229,Z2229⟩,⟨Z3119,Z6695,Z3119,Z3119⟩⟩,⟨⟨Z455,Z4184,(R Z7350 u94 94),Z455⟩,⟨Z1363,(R Z5129 u102 102),Z1363,Z1363⟩,⟨(R u49 Z2524 49),Z5994,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),(R Z6800 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z689,Z4688,(R Z7561 u88 88),Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5283 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2687 100),(R Z6170 u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3465,(R Z6911 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,Z7109,(R u1 Z44 1)⟩,⟨Z972,(R (R Z4883 u42 42) u72 72),Z7767,Z972⟩,⟨Z1944,(R (R Z5635 u42 42) u120 120),Z1944,Z1944⟩,⟨Z2997,Z6490,Z2997,Z2997⟩⟩,⟨⟨(R Z272 u22 22),Z3882,(R Z7228 u82 82),(R Z272 u22 22)⟩,⟨(R Z1176 u88 88),(R (R Z5005 u42 42) u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2300,(R (R Z5808 u102 102) u120 120),Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z6725,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4358 u120 120),Z7458,(R u90 Z505 90)⟩,⟨Z1393,(R Z5164 u102 102),Z1393,Z1393⟩,⟨Z2541,(R Z6034 u82 82),Z2541,Z2541⟩,⟨Z3317,Z6819,Z3317,Z3317⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4745 u72 72) u76 76),Z7597,(R Z720 u94 94)⟩,⟨(R Z1657 u88 88),Z5305,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2744 113),(R Z6218 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3536,Z6968,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3747,Z7135,(R u65 Z115 65)⟩,⟨Z988,(R Z4910 u76 76),Z7850,Z988⟩,⟨Z2113,(R Z5679 u102 102),Z2113,Z2113⟩,⟨(R u63 Z3024 63),Z6563,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4044 u72 72),(R Z7248 u82 82),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1204 u22 22),(R (R Z5040 u42 42) u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2348,(R Z5842 u42 42),Z2348,Z2348⟩,⟨Z3199,(R Z6749 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z567,Z4512,(R Z7509 u88 88),Z567⟩,⟨Z1429,(R Z5213 u102 102),Z1429,Z1429⟩,⟨(R u113 Z2575 113),Z6086,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3359,Z6842,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z752 79),(R Z4772 u72 72),(R Z7637 u94 94),(R u79 Z752 79)⟩,⟨(R u100 Z1752 100),Z5452,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u63 Z2815 63),Z6262,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3578,Z6998,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R Z7047 u82 82),(R u1 Z8 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z4829 u72 72) u102 102),(R Z7688 u94 94),(R (R Z886 u22 22) u26 26)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5485 u103 103) u120 120),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u49 Z2920 49),(R Z6363 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z166 u36 36),Z3827,(R Z7185 u82 82),(R Z166 u36 36)⟩,⟨(R u86 Z1052 86),(R Z4954 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2182,(R Z5731 u103 103),Z2182,Z2182⟩,⟨(R u44 Z3088 44),Z6623,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u1 Z423 1),Z4122,(R Z7308 u88 88),(R u1 Z423 1)⟩,⟨(R u90 Z1330 90),(R Z5093 u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u112 (R u104 Z2494 104) 112),Z5966,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨(R u63 Z3237 63),Z6777,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4624 u42 42) u103 103),(R Z7535 u88 88),(R u79 Z648 79)⟩,⟨Z1503,(R Z5260 u103 103),Z1503,Z1503⟩,⟨Z2652,Z6131,Z2652,Z2652⟩,⟨Z3437,(R Z6887 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,(R Z7091 u88 88),(R u65 Z31 65)⟩,⟨Z952,(R Z4857 u72 72),(R Z7728 u94 94),Z952⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5599 u102 102),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2961,Z6426,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R (R Z7212 u82 82) u88 88),(R u65 Z233 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R Z4989 u76 76),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z5791 u102 102) u103 103),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R Z3123 u108 108),Z6706,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4228 u42 42),Z7361,(R Z480 u26 26)⟩,⟨Z1369,(R Z5139 u102 102),Z1369,Z1369⟩,⟨(R u113 Z2528 113),Z6006,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),(R Z6805 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z693,Z4708,(R Z7565 u88 88),Z693⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5289 u103 103) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2695 u120 120),(R Z6182 u82 82),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3491,(R Z6916 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R Z7118 u94 94),(R u65 Z65 65)⟩,⟨Z976,(R (R Z4888 u42 42) u72 72),Z7784,Z976⟩,⟨(R Z2001 u40 40),Z5652,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3003,Z6534,Z3003,Z3003⟩⟩,⟨⟨Z300,Z3886,(R Z7234 u82 82),Z300⟩,⟨Z1181,(R Z5011 u76 76),Z1181,Z1181⟩,⟨Z2321,(R Z5816 u102 102),Z2321,Z2321⟩,⟨(R u127 Z3165 127),(R Z6731 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4366,(R Z7491 u88 88),(R u15 Z518 15)⟩,⟨Z1401,(R (R Z5169 u103 103) u120 120),Z1401,Z1401⟩,⟨(R u49 Z2545 49),Z6042,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3321,Z6825,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4750 u72 72) u76 76),Z7604,(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5312,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2755,(R Z6226 u82 82),Z2755,Z2755⟩,⟨Z3546,Z6978,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,Z7144,(R u65 Z126 65)⟩,⟨Z1005,(R Z4916 u76 76),Z1005,Z1005⟩,⟨Z2125,(R Z5692 u42 42),Z2125,Z2125⟩,⟨(R u127 Z3045 127),Z6571,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z364,(R Z4062 u76 76),(R Z7254 u82 82),Z364⟩,⟨Z1248,(R (R Z5055 u76 76) u120 120),Z1248,Z1248⟩,⟨Z2368,(R (R Z5850 u42 42) u120 120),Z2368,Z2368⟩,⟨Z3203,(R (R Z6753 u82 82) u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u44 Z580 44),(R Z4524 u103 103),(R (R Z7513 u88 88) u94 94),(R u44 Z580 44)⟩,⟨Z1438,Z5220,Z1438,Z1438⟩,⟨(R u49 Z2596 49),Z6091,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3380,Z6847,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z760 15),(R Z4778 u72 72),(R Z7642 u94 94),(R u15 Z760 15)⟩,⟨Z1765,(R Z5457 u42 42),Z1765,Z1765⟩,⟨(R (R Z2855 u103 103) u120 120),Z6283,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3595,Z7010,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R Z7054 u88 88),(R u1 Z18 1)⟩,⟨Z917,(R Z4838 u72 72),(R Z7694 u94 94),Z917⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5492 u42 42),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u49 Z2929 49),(R Z6386 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3831,(R (R Z7191 u82 82) u94 94),(R (R Z188 u72 72) u76 76)⟩,⟨(R u86 Z1059 86),(R (R Z4959 u42 42) u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2186 u108 108),(R Z5736 u42 42),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3099,Z6663,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z437 65),(R Z4153 u102 102),(R Z7316 u88 88),(R u65 Z437 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z5099 u120 120),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u49 Z2509 49),(R Z5975 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),Z6790,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4648 u103 103),(R Z7540 u88 88),(R u79 Z659 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5265 u120 120),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2669,Z6139,Z2669,Z2669⟩,⟨Z3454,Z6898,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,Z7097,(R u1 Z36 1)⟩,⟨Z963,(R (R Z4870 u72 72) u102 102),Z7739,Z963⟩,⟨Z1930,(R Z5605 u120 120),Z1930,Z1930⟩,⟨(R Z2986 u42 42),Z6454,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z244,Z3873,(R Z7217 u82 82),Z244⟩,⟨Z1141,(R (R Z4995 u42 42) u76 76),Z1141,Z1141⟩,⟨(R u44 Z2252 44),(R (R Z5796 u42 42) u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3127 63),Z6713,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4328,(R Z7399 u88 88),(R (R Z484 u26 26) u42 42)⟩,⟨Z1376,(R Z5145 u120 120),Z1376,Z1376⟩,⟨(R u113 Z2532 113),Z6018,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),Z6809,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z704,(R (R Z4734 u72 72) u76 76),(R Z7578 u94 94),Z704⟩,⟨Z1628,(R Z5293 u42 42),Z1628,Z1628⟩,⟨(R u49 Z2719 49),(R Z6194 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,(R (R Z6948 u88 88) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3735,(R Z7124 u94 94),(R Z87 u82 82)⟩,⟨Z980,(R Z4896 u72 72),Z7806,Z980⟩,⟨Z2096,Z5658,Z2096,Z2096⟩,⟨(R u90 Z3007 90),Z6546,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3992 u72 72),(R (R Z7238 u82 82) u94 94),(R u15 Z309 15)⟩,⟨Z1190,(R (R Z5024 u76 76) u102 102),Z1190,Z1190⟩,⟨Z2329,(R (R Z5821 u42 42) u103 103),Z2329,Z2329⟩,⟨Z3182,(R Z6737 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z529 15),(R Z4444 u42 42),(R Z7499 u88 88),(R u15 Z529 15)⟩,⟨Z1411,(R (R Z5175 u42 42) u120 120),Z1411,Z1411⟩,⟨(R u49 Z2549 49),Z6055,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,(R Z6829 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),(R Z4757 u72 72),Z7620,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5437,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2775 u22 22),Z6234,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3557,(R Z6983 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,Z7160,(R u65 Z130 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4922 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2133,(R (R Z5717 u102 102) u103 103),Z2133,Z2133⟩,⟨(R u127 Z3056 127),Z6589,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4085 u76 76) u102 102),(R Z7263 u82 82),(R Z375 u40 40)⟩,⟨(R Z1259 u26 26),Z5061,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u112 Z2375 112),Z5868,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3214,(R Z6758 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u44 Z585 44),Z4536,(R (R Z7519 u88 88) u94 94),(R u44 Z585 44)⟩,⟨Z1454,(R Z5240 u42 42),Z1454,Z1454⟩,⟨(R u49 Z2610 49),Z6099,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,Z6860,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z766 15),(R Z4783 u72 72),Z7649,(R u15 Z766 15)⟩,⟨(R Z1787 u36 36),Z5462,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2872,Z6302,Z2872,Z2872⟩,⟨Z3613,Z7031,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,Z7072,(R u65 Z22 65)⟩,⟨Z938,(R Z4847 u72 72),(R Z7702 u94 94),Z938⟩,⟨Z1885,Z5501,Z1885,Z1885⟩,⟨(R u113 Z2943 113),(R Z6399 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3845,(R (R Z7202 u82 82) u88 88),(R u1 Z201 1)⟩,⟨Z1069,(R Z4964 u76 76),Z1069,Z1069⟩,⟨(R u44 Z2191 44),(R Z5744 u120 120),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3110,Z6689,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z447 65),(R Z4164 u42 42),Z7322,(R u65 Z447 65)⟩,⟨Z1345,(R Z5118 u102 102),Z1345,Z1345⟩,⟨(R u49 Z2514 49),Z5983,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),(R (R Z6795 u88 88) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z677,(R Z4668 u42 42),(R Z7545 u88 88),Z677⟩,⟨Z1553,(R (R Z5278 u42 42) u102 102),Z1553,Z1553⟩,⟨(R Z2673 u36 36),Z6158,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3460,(R (R Z6906 u82 82) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3701,Z7103,(R u1 Z40 1)⟩,⟨Z967,(R (R Z4875 u72 72) u102 102),Z7756,Z967⟩,⟨Z1934,(R (R Z5622 u102 102) u120 120),Z1934,Z1934⟩,⟨(R (R Z2991 u26 26) u42 42),Z6470,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z258,Z3878,(R Z7223 u82 82),Z258⟩,⟨Z1167,(R Z5000 u76 76),Z1167,Z1167⟩,⟨(R u44 (R (R Z2266 u36 36) u42 42) 44),(R (R Z5801 u42 42) u102 102),(R u44 (R (R Z2266 u36 36) u42 42) 44),(R u44 (R (R Z2266 u36 36) u42 42) 44)⟩,⟨(R u63 Z3140 63),(R Z6720 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4340 u103 103),Z7413,(R u90 Z495 90)⟩,⟨Z1388,(R (R Z5158 u42 42) u102 102),Z1388,Z1388⟩,⟨(R u113 Z2536 113),Z6026,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3294 127),Z6815,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z712,(R (R Z4740 u72 72) u76 76),Z7593,Z712⟩,⟨(R (R Z1653 u88 88) u94 94),Z5298,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2733 113),(R Z6202 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3517,(R Z6955 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,Z7129,(R u1 Z91 1)⟩,⟨Z984,(R Z4904 u76 76),Z7817,Z984⟩,⟨(R Z2108 u42 42),(R (R Z5673 u42 42) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u90 Z3011 90),Z6557,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4020 u72 72) u103 103),(R (R Z7244 u82 82) u94 94),(R u15 Z318 15)⟩,⟨Z1200,(R (R (R Z5029 u42 42) u76 76) u103 103),Z1200,Z1200⟩,⟨(R Z2343 u111 111),(R (R Z5836 u103 103) u120 120),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3195,Z6745,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z555 79),Z4472,(R Z7503 u88 88),(R u79 Z555 79)⟩,⟨(R u90 Z1421 90),(R Z5191 u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2569 113),Z6067,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3352,(R Z6836 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4765 u72 72) u120 120),Z7630,(R u79 Z747 79)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5445 u102 102),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u86 Z2797 86),(R Z6250 u94 94),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3572,Z6992,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z147,Z3799,Z7171,Z147⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4928 u76 76) u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2168,(R (R Z5722 u102 102) u120 120),Z2168,Z2168⟩,⟨(R u127 Z3063 127),Z6595,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4092 u76 76) u103 103),(R Z7271 u82 82),(R Z379 u40 40)⟩,⟨(R u90 Z1265 90),(R Z5066 u42 42),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2384,Z5891,Z2384,Z2384⟩,⟨Z3224,(R Z6763 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z622 15),Z4552,(R Z7523 u88 88),(R u15 Z622 15)⟩,⟨Z1470,(R Z5249 u102 102),Z1470,Z1470⟩,⟨(R u113 Z2624 113),Z6110,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3412,Z6871,Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4804 u72 72) u102 102),Z7663,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1799 100),(R Z5475 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2881,Z6315,Z2881,Z2881⟩,⟨Z3617,(R Z7037 u82 82),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R (R Z7042 u82 82) u94 94),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4811 u72 72),Z7684,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5481 u42 42) u103 103),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2912,(R (R Z6358 u88 88) u94 94),Z2912,Z2912⟩⟩,⟨⟨(R Z163 u36 36),Z3817,(R Z7178 u82 82),(R Z163 u36 36)⟩,⟨(R Z1046 u22 22),(R Z4935 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2179,(R Z5727 u103 103),Z2179,Z2179⟩,⟨(R u44 Z3085 44),Z6618,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4112 u76 76) u120 120),(R Z7290 u82 82),(R u1 Z415 1)⟩,⟨(R u90 Z1317 90),Z5072,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5959,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3229 u94 94),Z6771,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4612 u102 102) u120 120),(R Z7530 u88 88),(R u79 Z645 79)⟩,⟨(R Z1496 u94 94),Z5256,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2636 113),Z6122,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3433,Z6882,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3674,(R Z7086 u88 88),(R u65 Z28 65)⟩,⟨Z949,(R Z4853 u72 72),(R Z7711 u94 94),Z949⟩,⟨Z1896,(R Z5589 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2955 113),Z6414,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3860,(R (R Z7207 u82 82) u88 88),(R u65 Z226 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z4983 u76 76) u103 103),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2230,Z5752,Z2230,Z2230⟩,⟨(R Z3120 u108 108),Z6699,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z459,Z4188,(R Z7351 u94 94),Z459⟩,⟨Z1364,(R Z5131 u42 42),Z1364,Z1364⟩,⟨(R u113 Z2525 113),Z5995,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),(R Z6802 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z690,Z4692,(R Z7562 u88 88),Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5284 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2688,(R Z6171 u82 82),Z2688,Z2688⟩,⟨Z3467,(R Z6913 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3725,Z7114,(R u1 Z45 1)⟩,⟨Z973,(R (R Z4884 u42 42) u72 72),Z7768,Z973⟩,⟨(R Z1948 u40 40),(R Z5636 u42 42),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u90 Z2998 90),(R Z6494 u94 94),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u86 Z281 86),Z3883,(R Z7229 u82 82),(R u86 Z281 86)⟩,⟨(R Z1177 u88 88),(R Z5007 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2317,(R Z5809 u102 102),Z2317,Z2317⟩,⟨(R u127 Z3162 127),Z6727,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4360 u120 120),Z7483,(R Z507 u76 76)⟩,⟨Z1394,(R (R Z5165 u42 42) u103 103),Z1394,Z1394⟩,⟨(R u49 Z2542 49),(R Z6035 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,Z6820,Z3318,Z3318⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4746 u72 72) u76 76),Z7599,(R Z721 u94 94)⟩,⟨Z1659,Z5306,Z1659,Z1659⟩,⟨(R u113 Z2745 113),(R Z6219 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3539,(R Z6971 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3749,Z7136,(R u65 Z116 65)⟩,⟨Z989,(R (R Z4912 u76 76) u102 102),Z7851,Z989⟩,⟨Z2116,(R Z5686 u103 103),Z2116,Z2116⟩,⟨(R u63 Z3025 63),Z6566,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z354,(R Z4048 u72 72),(R Z7249 u82 82),Z354⟩,⟨(R Z1208 u22 22),(R (R Z5041 u42 42) u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2356,(R (R Z5844 u42 42) u120 120),Z2356,Z2356⟩,⟨Z3200,(R (R Z6750 u82 82) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u44 Z569 44),(R Z4517 u102 102),(R Z7510 u88 88),(R u44 Z569 44)⟩,⟨(R u90 Z1431 90),(R Z5215 u42 42),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2593 u82 82),Z6087,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3372,Z6844,Z3372,Z3372⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4773 u72 72),(R Z7639 u94 94),(R (R u79 Z757 79) u111 111)⟩,⟨(R u100 Z1753 100),Z5453,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u63 Z2826 63),Z6270,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3579,Z6999,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R Z7050 u82 82),(R u1 Z9 1)⟩,⟨(R Z887 u22 22),(R (R Z4831 u42 42) u72 72),(R Z7689 u94 94),(R Z887 u22 22)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5486 u103 103),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u49 Z2921 49),(R Z6367 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3828,(R Z7186 u82 82),(R Z167 u36 36)⟩,⟨(R u86 Z1053 86),(R Z4955 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2183 u108 108),(R Z5732 u42 42),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3089,Z6627,Z3089,Z3089⟩⟩,⟨⟨(R u1 Z426 1),Z4130,(R (R Z7309 u88 88) u94 94),(R u1 Z426 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5094 u103 103),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u112 (R u104 Z2495 104) 112),Z5970,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨(R u63 Z3238 63),Z6781,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4628 u103 103),(R Z7536 u88 88),(R u79 Z656 79)⟩,⟨Z1504,(R Z5261 u42 42),Z1504,Z1504⟩,⟨Z2658,Z6134,Z2658,Z2658⟩,⟨Z3446,Z6889,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R Z7092 u88 88),(R u65 Z32 65)⟩,⟨Z953,(R Z4858 u72 72),(R Z7730 u94 94),Z953⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5600 u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2965,Z6438,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z237 65),Z3864,(R (R Z7213 u82 82) u88 88),(R u65 Z237 65)⟩,⟨Z1129,(R Z4990 u76 76),Z1129,Z1129⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R (R Z5793 u102 102) u103 103) u120 120),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3124,Z6707,Z3124,Z3124⟩⟩,⟨⟨(R Z481 u42 42),Z4318,Z7374,(R Z481 u42 42)⟩,⟨Z1370,(R Z5140 u103 103),Z1370,Z1370⟩,⟨(R u113 Z2529 113),Z6007,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),Z6806,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z694,(R Z4724 u120 120),(R Z7566 u88 88),Z694⟩,⟨Z1606,(R Z5290 u103 103),Z1606,Z1606⟩,⟨Z2700,(R Z6186 u82 82),Z2700,Z2700⟩,⟨Z3493,Z6929,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3730,(R Z7119 u94 94),(R u65 Z66 65)⟩,⟨Z977,(R Z4889 u72 72),Z7791,Z977⟩,⟨(R Z2002 u40 40),(R Z5654 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u90 Z3004 90),Z6535,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z3976 u72 72) u76 76),(R Z7235 u82 82),(R u15 Z302 15)⟩,⟨Z1187,(R (R (R Z5021 u76 76) u102 102) u103 103),Z1187,Z1187⟩,⟨Z2326,(R (R Z5817 u42 42) u103 103),Z2326,Z2326⟩,⟨(R u127 Z3166 127),(R Z6734 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4368,(R Z7493 u88 88),(R u15 Z519 15)⟩,⟨Z1402,(R Z5171 u103 103),Z1402,Z1402⟩,⟨(R u49 Z2546 49),(R Z6046 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3323,Z6826,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z732 15),(R Z4751 u72 72),Z7609,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5431,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2761,(R Z6227 u82 82),Z2761,Z2761⟩,⟨Z3547,Z6979,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,Z7148,(R u65 Z127 65)⟩,⟨Z1006,(R (R Z4918 u76 76) u120 120),Z1006,Z1006⟩,⟨Z2128,Z5700,Z2128,Z2128⟩,⟨(R u127 Z3049 127),Z6578,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z365,(R Z4072 u76 76),(R Z7255 u82 82),Z365⟩,⟨Z1251,(R Z5056 u76 76),Z1251,Z1251⟩,⟨(R (R Z2369 u42 42) u48 48),(R (R Z5851 u42 42) u120 120),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨Z3208,(R Z6754 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u44 Z581 44),(R Z4527 u42 42),(R (R Z7514 u88 88) u94 94),(R u44 Z581 44)⟩,⟨(R Z1445 u76 76),Z5221,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2597 49),Z6094,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3392,Z6853,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z761 15),(R Z4779 u72 72),Z7643,(R u15 Z761 15)⟩,⟨Z1782,Z5458,Z1782,Z1782⟩,⟨Z2860,Z6286,Z2860,Z2860⟩,⟨Z3598,Z7012,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,Z7058,(R u65 Z19 65)⟩,⟨Z922,(R (R Z4840 u72 72) u102 102),(R Z7695 u94 94),Z922⟩,⟨Z1871,(R Z5493 u42 42),Z1871,Z1871⟩,⟨(R u49 Z2930 49),(R Z6390 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z194,Z3832,(R Z7192 u82 82),Z194⟩,⟨Z1063,(R Z4960 u76 76),Z1063,Z1063⟩,⟨Z2187,(R Z5737 u42 42),Z2187,Z2187⟩,⟨Z3101,Z6667,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z440 65),(R Z4155 u102 102),(R Z7317 u88 88),(R u65 Z440 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5100,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u49 Z2510 49),Z5978,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),Z6792,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4652 u42 42),(R Z7542 u88 88),(R u79 Z660 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5266,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2670 u36 36),Z6146,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3455,Z6899,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,Z7098,(R u1 Z37 1)⟩,⟨Z964,(R (R Z4871 u72 72) u102 102),Z7744,Z964⟩,⟨Z1931,Z5606,Z1931,Z1931⟩,⟨(R (R Z2988 u26 26) u42 42),Z6455,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z247,Z3874,(R Z7218 u82 82),Z247⟩,⟨Z1142,(R Z4996 u76 76),Z1142,Z1142⟩,⟨(R (R u44 (R (R Z2263 u36 36) u42 42) 44) u48 48),(R (R Z5797 u42 42) u102 102),(R (R u44 (R (R Z2263 u36 36) u42 42) 44) u48 48),(R (R u44 (R (R Z2263 u36 36) u42 42) 44) u48 48)⟩,⟨(R u63 Z3128 63),(R Z6714 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4333 u102 102),(R Z7401 u88 88),(R (R Z485 u26 26) u42 42)⟩,⟨Z1381,Z5146,Z1381,Z1381⟩,⟨(R u113 Z2533 113),Z6019,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),Z6810,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z706,(R (R Z4736 u72 72) u76 76),Z7588,Z706⟩,⟨Z1629,(R (R Z5295 u42 42) u120 120),Z1629,Z1629⟩,⟨(R u113 Z2727 113),(R Z6195 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3500,(R Z6949 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3737,(R Z7125 u94 94),Z88⟩,⟨Z981,(R (R Z4901 u72 72) u120 120),Z7812,Z981⟩,⟨(R Z2104 u42 42),(R Z5660 u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3008,Z6547,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z314 15),(R Z4000 u72 72),(R (R Z7239 u82 82) u94 94),(R u15 Z314 15)⟩,⟨Z1191,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1191,Z1191⟩,⟨Z2330,(R (R Z5822 u42 42) u103 103),Z2330,Z2330⟩,⟨Z3186,Z6738,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z531 15),(R Z4460 u120 120),(R Z7500 u88 88),(R u15 Z531 15)⟩,⟨Z1412,(R Z5176 u42 42),Z1412,Z1412⟩,⟨(R u49 Z2550 49),Z6062,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3327,(R Z6830 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4759 u72 72) u102 102),Z7622,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5440 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2776 u22 22),(R Z6238 u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3559,(R Z6986 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z139,Z3794,Z7167,Z139⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4924 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2134,(R (R Z5718 u42 42) u102 102),Z2134,Z2134⟩,⟨(R u127 Z3057 127),Z6590,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4086 u76 76) u102 102),(R Z7268 u82 82),(R Z376 u40 40)⟩,⟨(R Z1260 u26 26),Z5062,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u112 Z2377 112),(R Z5872 u120 120),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3215,(R Z6760 u82 82),Z3215,Z3215⟩⟩,⟨⟨Z586,(R Z4544 u120 120),(R (R Z7520 u88 88) u94 94),Z586⟩,⟨Z1464,Z5245,Z1464,Z1464⟩,⟨(R u113 Z2621 113),(R Z6102 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,Z6861,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z787 79),(R Z4800 u72 72),Z7650,(R u79 Z787 79)⟩,⟨(R Z1788 u36 36),Z5463,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2874,Z6310,Z2874,Z2874⟩,⟨Z3614,Z7032,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,Z7079,(R u65 Z23 65)⟩,⟨Z939,(R Z4848 u72 72),(R Z7706 u94 94),Z939⟩,⟨Z1886,(R Z5506 u120 120),Z1886,Z1886⟩,⟨(R u113 Z2946 113),Z6402,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3847,(R (R Z7203 u82 82) u88 88),(R u1 Z211 1)⟩,⟨Z1075,(R Z4965 u76 76),Z1075,Z1075⟩,⟨(R u44 Z2192 44),Z5745,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3112,Z6690,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z449 65),Z4168,Z7333,(R u65 Z449 65)⟩,⟨Z1355,(R Z5120 u42 42),Z1355,Z1355⟩,⟨(R u49 Z2515 49),(R Z5987 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),(R Z6796 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z681,(R Z4672 u42 42),(R Z7553 u88 88),Z681⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5279 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2681 100),Z6159,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3462,(R Z6907 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,Z7104,(R u1 Z41 1)⟩,⟨Z969,(R (R Z4877 u72 72) u103 103),Z7763,Z969⟩,⟨Z1941,(R Z5623 u102 102),Z1941,Z1941⟩,⟨Z2992,Z6482,Z2992,Z2992⟩⟩,⟨⟨Z262,Z3879,(R Z7224 u82 82),Z262⟩,⟨Z1168,(R Z5001 u76 76),Z1168,Z1168⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R Z5804 u102 102) u120 120),(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨(R u127 Z3151 127),Z6721,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4342 u42 42),(R Z7434 u94 94),(R u90 Z502 90)⟩,⟨Z1389,(R Z5159 u102 102),Z1389,Z1389⟩,⟨(R u113 Z2537 113),Z6027,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6816,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z715,(R (R (R Z4742 u72 72) u76 76) u102 102),Z7594,Z715⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5300 u120 120),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2738 113),(R Z6203 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,(R Z6956 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3742,Z7131,(R u1 Z92 1)⟩,⟨Z985,(R Z4906 u76 76),Z7837,Z985⟩,⟨Z2109,(R Z5675 u102 102),Z2109,Z2109⟩,⟨Z3012,Z6558,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4024 u42 42) u72 72),(R (R Z7245 u82 82) u94 94),(R u15 Z320 15)⟩,⟨Z1201,(R (R Z5034 u76 76) u103 103),Z1201,Z1201⟩,⟨(R Z2344 u111 111),(R Z5837 u103 103),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3196,Z6746,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z556 79),(R Z4488 u42 42),(R Z7504 u88 88),(R u79 Z556 79)⟩,⟨(R u90 Z1422 90),Z5192,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2570 113),Z6069,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3353,(R Z6837 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z748 79),(R Z4766 u72 72),Z7631,(R u79 Z748 79)⟩,⟨(R Z1735 u36 36),(R Z5446 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6254,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3574,Z6993,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z152,Z3800,Z7172,Z152⟩,⟨Z1023,(R (R Z4929 u76 76) u103 103),Z1023,Z1023⟩,⟨Z2169,(R Z5723 u102 102),Z2169,Z2169⟩,⟨Z3068,Z6598,Z3068,Z3068⟩⟩,⟨⟨Z406,(R (R Z4096 u42 42) u76 76),(R Z7280 u82 82),Z406⟩,⟨(R u90 Z1267 90),Z5067,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u112 Z2386 112),Z5915,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3225 u94 94),(R Z6765 u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4592 u102 102) u103 103),(R Z7525 u88 88),(R u15 Z630 15)⟩,⟨Z1471,(R Z5250 u103 103),Z1471,Z1471⟩,⟨(R u113 Z2632 113),(R Z6114 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,Z6873,Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4806 u42 42) u72 72),Z7665,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1800 100),(R Z5476 u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2882 u40 40),Z6318,(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3618,(R Z7038 u82 82),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,(R Z7043 u82 82),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4812 u72 72),Z7686,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5482 u103 103),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2914 49),(R Z6361 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3823,(R Z7180 u82 82),(R Z164 u36 36)⟩,⟨(R Z1048 u22 22),(R Z4936 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2180,(R (R Z5729 u103 103) u120 120),Z2180,Z2180⟩,⟨Z3086,Z6619,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z420 1),(R Z4116 u76 76),(R Z7291 u82 82),(R u1 Z420 1)⟩,⟨(R u90 Z1318 90),Z5090,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5962 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),Z6775,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4616 u102 102),(R Z7531 u88 88),(R u79 Z646 79)⟩,⟨(R Z1497 u94 94),Z5257,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2645,Z6123,Z2645,Z2645⟩,⟨Z3434,Z6883,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R Z7087 u88 88),(R u65 Z29 65)⟩,⟨Z950,(R Z4854 u72 72),(R Z7720 u94 94),Z950⟩,⟨Z1897,(R Z5591 u42 42),Z1897,Z1897⟩,⟨(R u113 Z2956 113),Z6415,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R (R Z7209 u82 82) u88 88),(R u65 Z227 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R Z4984 u42 42) u76 76),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2235,(R (R (R Z5789 u42 42) u102 102) u103 103),Z2235,Z2235⟩,⟨(R Z3121 u108 108),Z6702,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z460,(R Z4217 u102 102),Z7353,Z460⟩,⟨Z1366,(R Z5135 u120 120),Z1366,Z1366⟩,⟨(R u113 Z2526 113),Z5998,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6803 u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z691,(R Z4700 u120 120),(R Z7563 u88 88),Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5285 u42 42) u103 103),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2689 100),(R Z6174 u82 82),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3488,(R Z6914 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3726,Z7115,(R u65 Z62 65)⟩,⟨Z974,(R (R (R Z4886 u42 42) u72 72) u120 120),Z7773,Z974⟩,⟨(R Z1950 u40 40),(R Z5637 u42 42),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u90 Z3001 90),(R Z6495 u94 94),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u86 Z290 86),Z3884,(R Z7230 u82 82),(R u86 Z290 86)⟩,⟨(R Z1179 u88 88),(R (R Z5009 u76 76) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2318,(R (R Z5814 u102 102) u120 120),Z2318,Z2318⟩,⟨(R u127 Z3163 127),Z6728,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z512,Z4362,(R Z7489 u88 88),Z512⟩,⟨Z1399,(R Z5166 u103 103),Z1399,Z1399⟩,⟨(R u49 Z2543 49),Z6038,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3319,Z6821,Z3319,Z3319⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4748 u72 72) u76 76) u120 120),Z7601,(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5310 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,(R Z6222 u82 82),Z2750,Z2750⟩,⟨Z3542,Z6972,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,Z7142,(R u65 Z117 65)⟩,⟨Z990,(R (R Z4913 u76 76) u103 103),Z7852,Z990⟩,⟨Z2121,(R (R Z5690 u42 42) u120 120),Z2121,Z2121⟩,⟨(R u63 Z3030 63),Z6567,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z356,(R Z4051 u76 76),(R Z7251 u82 82),Z356⟩,⟨Z1235,(R Z5045 u76 76),Z1235,Z1235⟩,⟨Z2357,(R Z5845 u42 42),Z2357,Z2357⟩,⟨Z3201,(R Z6751 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u44 Z578 44),(R Z4519 u102 102),(R Z7511 u88 88),(R u44 Z578 44)⟩,⟨(R u90 Z1433 90),Z5216,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2594,Z6089,Z2594,Z2594⟩,⟨Z3375,Z6845,Z3375,Z3375⟩⟩,⟨⟨Z758,(R (R Z4775 u72 72) u102 102),(R Z7640 u94 94),Z758⟩,⟨(R u100 Z1754 100),(R Z5455 u102 102),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u127 Z2847 127),Z6278,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3589,Z7001,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R Z7051 u82 82),(R u1 Z12 1)⟩,⟨(R Z888 u26 26),(R (R Z4835 u72 72) u120 120),(R Z7691 u94 94),(R Z888 u26 26)⟩,⟨(R u100 Z1860 100),(R Z5487 u103 103),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2926 49),(R Z6370 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3829,(R (R Z7188 u82 82) u88 88),(R u100 Z177 100)⟩,⟨(R u86 Z1057 86),(R (R Z4957 u76 76) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2184 u108 108),(R Z5733 u42 42),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u44 Z3091 44),Z6659,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z429,Z4140,(R Z7310 u88 88),Z429⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5095 u42 42),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u112 (R u104 Z2500 104) 112),(R Z5973 u88 88),(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨(R u63 Z3241 63),Z6783,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4640 u103 103) u120 120),(R Z7537 u88 88),(R u79 Z657 79)⟩,⟨Z1510,Z5262,Z1510,Z1510⟩,⟨Z2665,Z6135,Z2665,Z2665⟩,⟨Z3451,Z6891,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R Z7093 u88 88),(R u65 Z34 65)⟩,⟨Z960,(R (R (R Z4868 u72 72) u102 102) u103 103),(R Z7731 u94 94),Z960⟩,⟨(R Z1922 u102 102),(R Z5601 u42 42),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2966,Z6442,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z238 65),Z3866,(R (R Z7214 u82 82) u88 88),(R u65 Z238 65)⟩,⟨Z1130,(R Z4991 u76 76),Z1130,Z1130⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z5794 u102 102) u103 103),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3125 63),Z6710,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4322,Z7392,(R (R Z482 u26 26) u42 42)⟩,⟨Z1371,(R Z5141 u42 42),Z1371,Z1371⟩,⟨(R u113 Z2530 113),Z6015,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R Z6807 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z695,Z4732,(R Z7567 u94 94),Z695⟩,⟨Z1617,(R Z5291 u103 103),Z1617,Z1617⟩,⟨(R u49 Z2706 49),(R Z6187 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,Z6943,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3732,(R Z7120 u94 94),(R u65 Z68 65)⟩,⟨Z978,(R (R Z4891 u72 72) u120 120),Z7795,Z978⟩,⟨Z2083,(R Z5655 u103 103),Z2083,Z2083⟩,⟨Z3005,Z6538,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z305 15),(R Z3980 u72 72),(R Z7236 u82 82),(R u15 Z305 15)⟩,⟨Z1188,(R (R (R Z5022 u42 42) u76 76) u102 102),Z1188,Z1188⟩,⟨Z2327,(R (R Z5818 u42 42) u103 103),Z2327,Z2327⟩,⟨Z3175,Z6735,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z524 15),Z4428,(R Z7495 u88 88),(R u15 Z524 15)⟩,⟨Z1403,(R Z5172 u42 42),Z1403,Z1403⟩,⟨(R u49 Z2547 49),Z6050,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,Z6827,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z735 15),(R Z4753 u72 72),Z7611,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5432,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2764,(R Z6230 u82 82),Z2764,Z2764⟩,⟨Z3553,Z6980,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,Z7149,(R u65 Z128 65)⟩,⟨Z1016,(R Z4919 u76 76),Z1016,Z1016⟩,⟨Z2130,(R Z5706 u120 120),Z2130,Z2130⟩,⟨(R u127 Z3050 127),Z6579,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z370,(R Z4076 u76 76),(R Z7256 u82 82),Z370⟩,⟨Z1254,Z5058,Z1254,Z1254⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z5852 u42 42),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3209,(R Z6755 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z582,(R Z4528 u42 42),(R (R Z7516 u88 88) u94 94),Z582⟩,⟨Z1447,Z5236,Z1447,Z1447⟩,⟨(R u49 Z2598 49),Z6095,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3393,Z6855,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4781 u72 72) u120 120),Z7644,(R u15 Z763 15)⟩,⟨Z1783,Z5459,Z1783,Z1783⟩,⟨Z2863,Z6290,Z2863,Z2863⟩,⟨Z3602,Z7014,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z7065,(R u65 Z20 65)⟩,⟨Z934,(R (R Z4842 u42 42) u72 72),(R Z7696 u94 94),Z934⟩,⟨Z1873,(R Z5496 u120 120),Z1873,Z1873⟩,⟨(R u49 Z2932 49),(R Z6391 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3842,(R Z7199 u82 82),(R u1 Z199 1)⟩,⟨Z1064,(R Z4961 u76 76),Z1064,Z1064⟩,⟨(R Z2188 u108 108),(R Z5740 u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3106,Z6670,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z441 65),(R Z4156 u102 102),(R Z7318 u88 88),(R u65 Z441 65)⟩,⟨Z1341,Z5101,Z1341,Z1341⟩,⟨(R u49 Z2511 49),Z5979,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),(R Z6793 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,(R Z4656 u42 42),(R Z7543 u88 88),Z669⟩,⟨(R (R Z1525 u22 22) u26 26),Z5267,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2671 u36 36),Z6147,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3456,(R (R Z6903 u82 82) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3697,Z7099,(R u1 Z38 1)⟩,⟨Z965,(R (R (R Z4873 u72 72) u102 102) u120 120),Z7745,Z965⟩,⟨Z1932,Z5607,Z1932,Z1932⟩,⟨(R (R Z2989 u26 26) u42 42),Z6458,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z249,Z3875,(R Z7219 u82 82),Z249⟩,⟨Z1153,(R Z4997 u76 76),Z1153,Z1153⟩,⟨(R (R u44 (R (R Z2264 u36 36) u42 42) 44) u48 48),(R (R (R Z5799 u42 42) u102 102) u120 120),(R (R u44 (R (R Z2264 u36 36) u42 42) 44) u48 48),(R (R u44 (R (R Z2264 u36 36) u42 42) 44) u48 48)⟩,⟨(R u63 Z3136 63),(R Z6717 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4334 u102 102),(R Z7408 u88 88),(R u90 Z491 90)⟩,⟨Z1382,Z5147,Z1382,Z1382⟩,⟨(R u113 Z2534 113),Z6022,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),Z6812,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z708,(R (R Z4738 u72 72) u76 76),Z7589,Z708⟩,⟨Z1630,(R Z5296 u42 42),Z1630,Z1630⟩,⟨(R u113 Z2731 113),(R Z6198 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3505,(R Z6950 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3738,(R Z7126 u94 94),(R u1 Z89 1)⟩,⟨Z982,(R (R Z4902 u72 72) u120 120),Z7813,Z982⟩,⟨(R Z2105 u42 42),Z5661,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u90 Z3009 90),Z6554,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4008 u72 72),(R (R Z7240 u82 82) u94 94),(R u15 Z315 15)⟩,⟨Z1192,(R (R Z5027 u76 76) u102 102),Z1192,Z1192⟩,⟨Z2338,(R (R Z5829 u103 103) u120 120),Z2338,Z2338⟩,⟨Z3192,Z6740,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z550 79),Z4464,(R (R Z7501 u88 88) u94 94),(R u79 Z550 79)⟩,⟨Z1413,(R Z5177 u42 42),Z1413,Z1413⟩,⟨(R u49 Z2551 49),Z6063,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3328,(R Z6831 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4761 u42 42) u72 72),Z7627,(R u79 Z744 79)⟩,⟨Z1712,Z5441,Z1712,Z1712⟩,⟨(R Z2778 u22 22),Z6242,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3560,(R Z6989 u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z141,Z3795,Z7168,Z141⟩,⟨(R Z1020 u82 82),(R Z4925 u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2135,(R Z5719 u102 102),Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z6591,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4087 u76 76) u102 102),(R Z7269 u82 82),(R Z377 u40 40)⟩,⟨(R u90 Z1262 90),(R Z5064 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u112 Z2378 112),Z5879,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3217,(R Z6761 u82 82),Z3217,Z3217⟩⟩,⟨⟨Z618,Z4548,(R (R Z7521 u88 88) u94 94),Z618⟩,⟨Z1465,Z5246,Z1465,Z1465⟩,⟨(R u113 Z2622 113),(R Z6103 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3399,Z6862,Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4801 u72 72),Z7651,(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1789 u36 36),(R (R Z5473 u102 102) u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2877,Z6311,Z2877,Z2877⟩,⟨Z3615,Z7034,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R Z7083 u88 88),(R u65 Z24 65)⟩,⟨Z940,(R (R Z4850 u72 72) u102 102),(R Z7708 u94 94),Z940⟩,⟨Z1892,(R Z5507 u120 120),Z1892,Z1892⟩,⟨(R u113 Z2947 113),Z6409,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3848,(R (R (R Z7204 u82 82) u88 88) u94 94),(R u1 Z213 1)⟩,⟨(R u86 Z1112 86),(R Z4979 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2198 44),Z5746,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3115,Z6691,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z450 65),Z4172,Z7340,(R u65 Z450 65)⟩,⟨Z1356,Z5125,Z1356,Z1356⟩,⟨(R u49 Z2518 49),Z5990,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),(R Z6797 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z683,Z4676,(R Z7554 u88 88),Z683⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5280 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2682,Z6163,Z2682,Z2682⟩,⟨Z3463,(R Z6908 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,(R Z7107 u94 94),(R u1 Z42 1)⟩,⟨Z970,(R (R Z4881 u72 72) u103 103),Z7764,Z970⟩,⟨Z1942,(R Z5624 u102 102),Z1942,Z1942⟩,⟨Z2994,Z6483,Z2994,Z2994⟩⟩,⟨⟨(R Z268 u22 22),Z3880,(R Z7226 u82 82),(R Z268 u22 22)⟩,⟨Z1171,(R (R Z5003 u76 76) u102 102),Z1171,Z1171⟩,⟨(R (R u44 (R (R Z2268 u36 36) u42 42) 44) u48 48),(R Z5805 u102 102),(R (R u44 (R (R Z2268 u36 36) u42 42) 44) u48 48),(R (R u44 (R (R Z2268 u36 36) u42 42) 44) u48 48)⟩,⟨(R u127 Z3152 127),Z6722,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z503,Z4350,Z7450,Z503⟩,⟨Z1390,(R (R Z5162 u102 102) u120 120),Z1390,Z1390⟩,⟨(R u113 Z2538 113),Z6030,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3297 127),Z6817,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R Z4743 u72 72) u76 76) u103 103),Z7595,(R Z718 u94 94)⟩,⟨(R Z1655 u94 94),Z5302,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2739 113),(R Z6210 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3522,(R Z6957 u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3745,Z7133,(R u1 Z101 1)⟩,⟨Z986,(R Z4908 u76 76),Z7840,Z986⟩,⟨Z2110,(R (R Z5677 u102 102) u120 120),Z2110,Z2110⟩,⟨Z3018,Z6559,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),(R Z4032 u72 72),(R (R Z7246 u82 82) u94 94),(R u79 Z340 79)⟩,⟨Z1202,(R (R Z5035 u76 76) u103 103),Z1202,Z1202⟩,⟨(R Z2345 u111 111),(R (R Z5840 u42 42) u120 120),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3197,Z6747,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),Z4492,(R Z7506 u88 88),(R u79 Z557 79)⟩,⟨(R u90 Z1424 90),Z5210,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2572 113),Z6070,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3355,(R Z6838 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z749 79),(R Z4767 u72 72),(R Z7633 u94 94),(R u79 Z749 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5447 u42 42),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2806,Z6255,Z2806,Z2806⟩,⟨Z3575,Z6995,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z153,Z3810,(R (R Z7174 u82 82) u88 88),Z153⟩,⟨Z1037,(R (R Z4930 u42 42) u76 76),Z1037,Z1037⟩,⟨Z2170,(R Z5724 u102 102),Z2170,Z2170⟩,⟨Z3071,Z6599,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z408 1),(R Z4098 u76 76),(R Z7287 u82 82),(R u1 Z408 1)⟩,⟨(R u90 Z1268 90),Z5068,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u112 Z2387 112),Z5954,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3226 u94 94),Z6767,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4596 u42 42) u102 102),(R Z7527 u88 88),(R u15 Z631 15)⟩,⟨Z1490,(R Z5251 u42 42),Z1490,Z1490⟩,⟨(R u113 Z2633 113),Z6117,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,Z6878,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4807 u72 72),Z7675,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1817 u103 103),(R (R Z5478 u102 102) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2883 u40 40),Z6346,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3619,(R (R Z7039 u82 82) u88 88),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37115 ok37115)
