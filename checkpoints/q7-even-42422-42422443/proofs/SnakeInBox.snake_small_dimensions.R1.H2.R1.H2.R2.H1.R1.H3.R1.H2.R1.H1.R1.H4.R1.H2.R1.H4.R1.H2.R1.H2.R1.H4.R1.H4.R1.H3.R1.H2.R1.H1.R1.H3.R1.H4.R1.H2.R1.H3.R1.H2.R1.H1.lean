import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s37210 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522863) (lf 9002857859474782650376) (lf 90117)) (node (lf 56628540203047) (lf 1080977173353726030) (lf 9002920932959310135346) (lf 56628540203047)) (node (lf 1053962173196812426) (lf 864786790799114286) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925227) (lf 1099000914557960212) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3342685) (lf 9002920912068589207564) (lf 9597722763)) (node (lf 12617859212) (lf 981880382318559248) (lf 9003056051943247773766) (lf 12617859212)) (node (lf 63228026200147) (lf 1116994970222919738) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315731) (lf 105014769418282) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243039678521843716) (lf 107214866432016) (lf 9002947938064399990804) (lf 1243039678521843716)) (node (lf 855784546461073558) (lf 9297915703657241051164) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510733373595) (lf 981901273442500692) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 909835989198389318) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230797) (lf 1116988376039227438) (lf 9002812839971183280166) (lf 121506572230797)) (node (lf 516155) (lf 837761894499958824) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 1004384090159480844) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 7453115184498247565320) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1335435) (lf 3506491) (lf 9002956938666584981512) (lf 1335435)) (node (lf 8486322024707362447522) (lf 1117010368419266646) (lf 1098987168514752568) (lf 8486322024707362447522)) (node (lf 61028197556295) (lf 927837187193028654) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211047) (lf 111063492804644) (lf 7584211047) (lf 7584211047))) (node (node (lf 85771370446980) (lf 3211625) (lf 891794094777729044) (lf 85771370446980)) (node (lf 1071961176664227982) (lf 102259413696528) (lf 1098989367538319434) (lf 1071961176664227982)) (node (lf 8929206034056095482002) (lf 1135012667535720512) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576213) (lf 115461539381296) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5838921751) (lf 138551552344080) (lf 111055640854564) (lf 5838921751)) (node (lf 32439015923739) (lf 9150404801462079504412) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869909) (lf 1135043453861691488) (lf 6241869909) (lf 6241869909)) (node (lf 70926889558125) (lf 936859779543466058) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 270351) (lf 1080971125167358006) (lf 93465736577066) (lf 270351)) (node (lf 1153027620231151776) (lf 9298023796645367906344) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852630117) (lf 891789698409218060) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 9002677715489687502856) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 936825693676011532) (lf 10000375941)) (node (lf 26940786647049) (lf 756690501989793808) (lf 134148204101688) (lf 26940786647049)) (node (lf 8781650092566125265038) (lf 9298276001523035996206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 14966161444) (lf 1974385) (lf 1974385))) (node (node (lf 44533509398537) (lf 3375481) (lf 1098959680723877908) (lf 44533509398537)) (node (lf 11289920813158002606098) (lf 117653516124176) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510330785941) (lf 9150666030031676768320) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147447) (lf 945860937054306354) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220745) (lf 878297596123529256) (lf 134148203675684) (lf 1220745)) (node (lf 9224227824150619963546) (lf 1116978477548503068) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766869) (lf 860278797419986952) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153060609606975708) (lf 1044949475577888848) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1826971) (lf 105564055601216) (lf 134148203675696) (lf 1826971)) (node (lf 12027736546106405347334) (lf 9298113868637915480104) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16577798375) (lf 1098983321835044876) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 7674593206973476683784) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 936825693676175372) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 92363808899088) (lf 9003056046445689634876) (lf 32438747488267)) (node (lf 7584096337) (lf 1116992771199664182) (lf 7584096337) (lf 7584096337)) (node (lf 140753663541480) (lf 936853736994242598) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10134659219) (lf 3408255) (lf 8560136008302017871892) (lf 10134659219)) (node (lf 134153036513428) (lf 136347495694352) (lf 134153036513428) (lf 134153036513428)) (node (lf 16577650839) (lf 1135026961187029064) (lf 16577650839) (lf 16577650839)) (node (lf 66528306077753) (lf 120959097602104) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111115) (lf 819750800632234030) (lf 1098989367538040868) (lf 14698111115)) (node (lf 16980091067) (lf 783718698971414568) (lf 16980091067) (lf 16980091067)) (node (lf 1827031) (lf 936853734980976648) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 120959097733212) (lf 2105595) (lf 2105595))) (node (node (lf 303139) (lf 116561319460936) (lf 1044949469739221040) (lf 303139)) (node (lf 7047094345) (lf 7600878309163263246382) (lf 7047094345) (lf 7047094345)) (node (lf 108807751488355205487820840) (lf 1004411578487455764) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195173) (lf 846751500763332616) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3195187) (lf 891787500258377736) (lf 155659)) (node (lf 88859811084653856798556166) (lf 981901280086278228) (lf 9002956961756329164850) (lf 88859811084653856798556166)) (node (lf 761931) (lf 8043645202929371578414) (lf 761931) (lf 761931)) (node (lf 16040943819) (lf 12818186276) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 3440993) (lf 936825695555420172) (lf 11476787339)) (node (lf 26941189349415) (lf 1135002771930857488) (lf 8560226109981379395658) (lf 26941189349415)) (node (lf 12470512451469814947858) (lf 9298113878533520130106) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 2007157) (lf 1044940128319766570) (lf 2007157) (lf 2007157))) (node (node (lf 10537312403) (lf 113260637044752) (lf 990873289130475540) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 783712101901647900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855771) (lf 1135023662652194900) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599019) (lf 945864786217418822) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506840682637) (lf 1135014320159031342) (lf 1044926379994841126) (lf 121506840682637)) (node (lf 1564859) (lf 837761896110571560) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 860278797688422412) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 8559919828922833928200) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 1044909887589253128) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1080983770423492698) (lf 945870276460675128) (lf 1384489)) (node (lf 114912858300615) (lf 8855392014166615818286) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449927759) (lf 114355585286180) (lf 7449927759) (lf 7449927759))) (node (node (lf 3154255887) (lf 3285391) (lf 81371108507668) (lf 3154255887)) (node (lf 62125695688745) (lf 1135009369000722448) (lf 8560280156475442823248) (lf 62125695688745)) (node (lf 51132995624981) (lf 9298086860234290741312) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980582645) (lf 127556167467056) (lf 16980582645) (lf 16980582645))) (node (node (lf 1499287) (lf 878301993364799516) (lf 127550328537124) (lf 1499287)) (node (lf 94905178124558541550665754) (lf 864776895194464284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 105014769737770) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 1004423676739420234) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778267) (lf 107214866546746) (lf 8560199070791429079082) (lf 778267)) (node (lf 1663171) (lf 981877083783888936) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 936825694683004940) (lf 7852564517) (lf 7852564517)) (node (lf 3260675) (lf 74770549080072) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 7674593209172499939340) (lf 4764803079)) (node (lf 57727112224777) (lf 864776894657298448) (lf 8560181066288524214332) (lf 57727112224777)) (node (lf 6510223439) (lf 9297996782744185028662) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695761) (lf 860280998456541222) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82209907429036952849072140) (lf 3506553) (lf 846758097833099284) (lf 82209907429036952849072140)) (node (lf 16308953267) (lf 136347495497744) (lf 16308953267) (lf 16308953267)) (node (lf 16443416725) (lf 113256140750920) (lf 16443416725) (lf 16443416725)) (node (lf 16712130791) (lf 1044940128856637490) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378259) (lf 864783498371137576) (lf 909835981346619428) (lf 1946378259)) (node (lf 68723839311931) (lf 9150539909450900865052) (lf 68723839311931) (lf 68723839311931)) (node (lf 138553297944788) (lf 105012487651336) (lf 138553297944788) (lf 138553297944788)) (node (lf 1139548161054572732) (lf 1099000918584492112) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1564815) (lf 954870336271843392) (lf 936857579513495600) (lf 1564815)) (node (lf 118211393151111) (lf 8855419032465845207080) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911015) (lf 122605478903828) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 74770549178376) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541129293829) (lf 3277139) (lf 7674692288364302270476) (lf 22541129293829)) (node (lf 12550791339) (lf 981877083783626768) (lf 7748569368537659473990) (lf 12550791339)) (node (lf 53331750363153) (lf 9150539923744552026166) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753663492304) (lf 1004418176765280294) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 12013723795) (lf 3539327) (lf 8117459186528457113620) (lf 12013723795)) (node (lf 1499191) (lf 1135043453861691408) (lf 1499191) (lf 1499191)) (node (lf 16711868629) (lf 1117024657037197384) (lf 16711868629) (lf 16711868629)) (node (lf 13872496543863466164280) (lf 12818677816) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537050976269) (lf 864786796906020910) (lf 114356457701412) (lf 33537050976269)) (node (lf 1581245) (lf 783718700582027304) (lf 1581245) (lf 1581245)) (node (lf 12987084341976450695200) (lf 945830694914506760) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 1098999263142862940) (lf 2105535) (lf 2105535))) (node (node (lf 1368227) (lf 10939531336) (lf 115455969345584) (lf 1368227)) (node (lf 12101532530700077023240) (lf 819750796135940142) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 132506789404841) (lf 1004417076045676564) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326245) (lf 945830694041878536) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 909801898767892488) (lf 1204357)) (node (lf 127005338443943) (lf 1080980471888609364) (lf 1098976173398786098) (lf 127005338443943)) (node (lf 761937) (lf 9298023799943902789678) (lf 761937) (lf 761937)) (node (lf 15772246187) (lf 12818251812) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 3539297) (lf 8560280119092047478796) (lf 13624500363)) (node (lf 91276186993368266130636814) (lf 927841584031383568) (lf 8560235117180634153034) (lf 91276186993368266130636814)) (node (lf 120410819158163) (lf 9298276008120105762874) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867093) (lf 12818251824) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220741) (lf 119859854393360) (lf 91262686642212) (lf 1220741)) (node (lf 66524816023593) (lf 783712103512260636) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675162) (lf 981902372954128470) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 990900776048754758) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730837) (lf 107214598111286) (lf 7674737338654227218470) (lf 121508719730837)) (node (lf 35738222010417) (lf 864783492264230952) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990851) (lf 105012756086796) (lf 1990851) (lf 1990851)) (node (lf 8657838145) (lf 666607515399782408) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 73733) (lf 3473729) (lf 7305577262904345001996) (lf 73733)) (node (lf 57727112241189) (lf 131954482479200) (lf 990907372917112888) (lf 57727112241189)) (node (lf 114912858267791) (lf 9298122879135705120814) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194319) (lf 122609640030244) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 3482023) (lf 6936741465019331723284) (lf 13892706443)) (node (lf 35737416572945) (lf 963875879145439248) (lf 1098992666073202768) (lf 35737416572945)) (node (lf 7852499029) (lf 9150539929242110165056) (lf 7852499029) (lf 7852499029)) (node (lf 16980549861) (lf 14966161456) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159239) (lf 927848736091652124) (lf 1098976173398310948) (lf 12282159239)) (node (lf 103916399648923) (lf 864776896805077020) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389402717) (lf 860264503768612872) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672121417788) (lf 111063493083210) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319067) (lf 981891933633462330) (lf 103358120001584) (lf 1319067)) (node (lf 696325) (lf 1134999473396187176) (lf 696325) (lf 696325)) (node (lf 1892455) (lf 990896930777956364) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 936823494652755976) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134560903) (lf 3457353) (lf 936825693676109836) (lf 10134560903)) (node (lf 57728185999369) (lf 85768349646864) (lf 909830486070214716) (lf 57728185999369)) (node (lf 62127843434569) (lf 7896071254737473241142) (lf 62127843434569) (lf 62127843434569)) (node (lf 111225898279995991999184976) (lf 105014500982822) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1812111379) (lf 3375485) (lf 945837291111645204) (lf 1812111379)) (node (lf 133603213598867) (lf 116554675683344) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104422856248672326) (lf 981901273039798344) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880247) (lf 1099000916571226162) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 954870334661230632) (lf 1044943972181000228) (lf 6107389979)) (node (lf 1423205656064114716) (lf 9298140883638609985564) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1135028616763703452) (lf 105012487716872) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056863) (lf 1044950569250971730) (lf 1056863) (lf 1056863))) (node (node (lf 4362346525) (lf 105564055797824) (lf 108858899480624) (lf 4362346525)) (node (lf 1035941177349128326) (lf 1116985074618466344) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 860280997248581652) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 945830694041813000) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760605864921497911300) (lf 3408215) (lf 8117459182130410602508) (lf 79791760605864921497911300)) (node (lf 15772115115) (lf 1134999473395925008) (lf 9002947965552190685254) (lf 15772115115)) (node (lf 1712334) (lf 1116992771199860790) (lf 1712334) (lf 1712334)) (node (lf 8255332435) (lf 1044940128051331110) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161436819) (lf 116561319460899) (lf 8117477200926966628372) (lf 14161436819)) (node (lf 30239992635415) (lf 7084306414808068325404) (lf 30239992635415) (lf 30239992635415)) (node (lf 16644751572) (lf 8855392031758801862734) (lf 16644751572) (lf 16644751572)) (node (lf 16712130805) (lf 891817742196850748) (lf 16712130805) (lf 16712130805))) (node (node (lf 85837127537679366701088780) (lf 954870335063883822) (lf 120953527566372) (lf 85837127537679366701088780)) (node (lf 16980123837) (lf 6863008542915004121128) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 1044940126038065160) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 1099005865245966440) (lf 2023663) (lf 2023663))) (node (node (lf 1315106069458231330) (lf 136352529055816) (lf 134148204101680) (lf 1315106069458231330)) (node (lf 7181393995) (lf 7084387489496965791790) (lf 7181393995) (lf 7181393995)) (node (lf 136904835899561) (lf 990896931314827284) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309863) (lf 1098953083654176776) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 936823496532164616) (lf 1204359)) (node (lf 100617059360903) (lf 117658683703382) (lf 945864778902454328) (lf 100617059360903)) (node (lf 761869) (lf 1080959575597318190) (lf 761869) (lf 761869)) (node (lf 68727060930661) (lf 122608163455012) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 15944059559941) (lf 3260771) (lf 1098955282677858316) (lf 15944059559941)) (node (lf 131403384971431) (lf 1080963973643681808) (lf 990902975944425546) (lf 131403384971431)) (node (lf 8929206034056162730178) (lf 981890277923422272) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724918087124272316500) (lf 122608834625584) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14295474325) (lf 131954482479120) (lf 891806189405683748) (lf 14295474325)) (node (lf 1405189058732695592) (lf 6863008536317934354460) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 53332555817045) (lf 1117012562409160794) (lf 53332555817045) (lf 53332555817045)) (node (lf 9298289549712696230074) (lf 108864469827654) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414157133615939732) (lf 981891933365026870) (lf 1098969576329019430) (lf 8117414157133615939732)) (node (lf 96718788228421268288241696) (lf 8043645199630836695080) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315726437) (lf 76972189745164) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 7674512142180183867400) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 172037) (lf 3178821) (lf 9002677717688710758412) (lf 172037)) (node (lf 31338833174537) (lf 1117024659922944112) (lf 1044956066809086008) (lf 31338833174537)) (node (lf 131405532717199) (lf 1116988373153349678) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 127556167467044) (lf 16040911055) (lf 16040911055))) (node (node (lf 927837190347636870) (lf 3277173) (lf 936830091722620948) (lf 927837190347636870)) (node (lf 11216124835161333678120) (lf 1116998268757737488) (lf 1098999263142969436) (lf 11216124835161333678120)) (node (lf 14832804051) (lf 981890278326222912) (lf 14832804051) (lf 14832804051)) (node (lf 2023543) (lf 891817741525762098) (lf 2023543) (lf 2023543))) (node (node (lf 1237141) (lf 107212853477404) (lf 115454224302116) (lf 1237141)) (node (lf 138001260109995) (lf 954848888547246108) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820701) (lf 666607518017028104) (lf 6241820701) (lf 6241820701)) (node (lf 141304224719069) (lf 1099000918181838922) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826977) (lf 1080971125435793466) (lf 115454224302128) (lf 1826977)) (node (lf 56630151028807) (lf 8043735271623384268840) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274535) (lf 1044957718492545036) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 74774038741000) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 7674647252368028483596) (lf 13355835527)) (node (lf 127554691580040) (lf 783718697226534928) (lf 8560235109484052758588) (lf 127554691580040)) (node (lf 62127843434513) (lf 927841584031531062) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279994892218925104) (lf 891817740720455718) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5570224147) (lf 3506557) (lf 1098959680723943444) (lf 5570224147)) (node (lf 16443138197) (lf 117654187327504) (lf 16443138197) (lf 16443138197)) (node (lf 16577650899) (lf 1135023662652096584) (lf 16577650899) (lf 16577650899)) (node (lf 9150697582724241866934) (lf 114355585286200) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698127515) (lf 1080971124227833896) (lf 945866977925742628) (lf 14698127515)) (node (lf 106115557187741) (lf 9298275991627431346204) (lf 106115557187741) (lf 106115557187741)) (node (lf 778331) (lf 1004411577682149384) (lf 778331) (lf 778331)) (node (lf 974959) (lf 1098993765584724050) (lf 974959) (lf 974959))) (node (node (lf 6510092321) (lf 1116999922857476160) (lf 111057922768944) (lf 6510092321)) (node (lf 7047028807) (lf 9298275998224501112872) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642313) (lf 105013293023252) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 7748434226463977652232) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92368171745412) (lf 3359067) (lf 7748542315054057996300) (lf 92368171745412)) (node (lf 12684976269) (lf 95662343831568) (lf 8560280150977884684358) (lf 12684976269)) (node (lf 1966289) (lf 864793389479493690) (lf 1966289) (lf 1966289)) (node (lf 16443662547) (lf 1098983323579875366) (lf 16443662547) (lf 16443662547))) (node (node (lf 1243008891726479364) (lf 107214061027344) (lf 7748569341049868779540) (lf 1243008891726479364)) (node (lf 93696104730989123407757334) (lf 8043537106642709839900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 1117005965339394126) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712114409) (lf 990896933999181884) (lf 16712114409) (lf 16712114409))) (node (node (lf 86322065875085) (lf 95668451147822) (lf 91263223595046) (lf 86322065875085)) (node (lf 16980091037) (lf 819747497601056808) (lf 16980091037) (lf 16980091037)) (node (lf 13060808272824844976162) (lf 122604674187272) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 1958079) (lf 5460866824533992112136) (lf 1958079) (lf 1958079))) (node (node (lf 1368103) (lf 981897981551394894) (lf 891810590002561074) (lf 1368103)) (node (lf 120410416439435) (lf 837765194645454894) (lf 120410416439435) (lf 120410416439435)) (node (lf 1080992019110461608) (lf 105013293449236) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326251) (lf 7748479262460251439112) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 7674737322161552801800) (lf 155653)) (node (lf 56628003266567) (lf 1117005970372755534) (lf 936846586276347954) (lf 56628003266567)) (node (lf 8634058124478159274122) (lf 7600923345159537033262) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 105014500835364) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403029131) (lf 3318163) (lf 7748569336651822268428) (lf 10403029131)) (node (lf 12617859212) (lf 95663954444304) (lf 1098987168515063878) (lf 12617859212)) (node (lf 63228026216531) (lf 1135009369000837178) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 891817740988891178) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312403) (lf 105564055535632) (lf 8117513229723985657876) (lf 10537312403)) (node (lf 1107989974220161190) (lf 6715398554930970476572) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 138003542139035) (lf 8855419056655101018196) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615675) (lf 909835982755938374) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730843) (lf 1116999921649516590) (lf 891803990382542886) (lf 121508719730843)) (node (lf 516151) (lf 7600896320263237877800) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 105012755988492) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 7674476113383164837896) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597579) (lf 3522875) (lf 8560280116893024223240) (lf 1597579)) (node (lf 8486285992611741450374) (lf 1135024766928781398) (lf 990902974870536248) (lf 8486285992611741450374)) (node (lf 100948774286038799349235726) (lf 9150512897748741242926) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211023) (lf 111057050353700) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 3309929) (lf 909808493555646484) (lf 1171471)) (node (lf 8781505959233624260750) (lf 102261024309264) (lf 8117513262709334491216) (lf 8781505959233624260750)) (node (lf 1744981) (lf 7822347334334842257472) (lf 1744981) (lf 1744981)) (node (lf 16980549875) (lf 115455096930352) (lf 16980549875) (lf 16980549875))) (node (node (lf 10256777044238822162438) (lf 878294296783290396) (lf 114354578391076) (lf 10256777044238822162438)) (node (lf 67623924949035) (lf 837755297430192156) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294557) (lf 9298276037806919712880) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 945866985240674378) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778273) (lf 1116999922186387510) (lf 7674692304856976687146) (lf 778273)) (node (lf 1153027620231151776) (lf 927833887450136616) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 893029) (lf 1004411577950584844) (lf 893029) (lf 893029)) (node (lf 3187075) (lf 747672307484622856) (lf 3187075) (lf 3187075)))) (node (node (node (lf 81373256810629) (lf 3162439) (lf 990868890009763852) (lf 81373256810629)) (node (lf 57727649128485) (lf 783712100156669968) (lf 7674737350748855124028) (lf 57727649128485)) (node (lf 8781650092016033906830) (lf 7084387493895012302902) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 134153237332004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82208726765350394861289480) (lf 3408249) (lf 6936777493816350752788) (lf 82208726765350394861289480)) (node (lf 11289920815357025861650) (lf 119852807815184) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704470319253) (lf 9298239982621621616704) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986896951) (lf 1004418177570586674) (lf 7986896951) (lf 7986896951))) (node (node (lf 1319049) (lf 878301994170105896) (lf 891816085010481188) (lf 1319049)) (node (lf 9224227823600260169882) (lf 1134992876326420508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733455517) (lf 747672311309844488) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153060609606975676) (lf 1044949469739343952) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1237135) (lf 107215269199936) (lf 936852081955274800) (lf 1237135)) (node (lf 12027736550504451858438) (lf 963862685677174824) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257863) (lf 1098955282677751820) (lf 15638257863) (lf 15638257863)) (node (lf 3178773) (lf 8560036922513145774088) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3162451) (lf 990868890009927692) (lf 1122313)) (node (lf 10994736881380318601250) (lf 927833887449874448) (lf 7748542346939895201862) (lf 10994736881380318601250)) (node (lf 6510223377) (lf 1135007169977581622) (lf 6510223377) (lf 6510223377)) (node (lf 132507124957392) (lf 936839988334166054) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10403094675) (lf 3441023) (lf 846758101054357524) (lf 10403094675)) (node (lf 16376021140) (lf 138546787385360) (lf 16376021140) (lf 16376021140)) (node (lf 135804116164807) (lf 131948912312392) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515496) (lf 120952655151160) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14698373275) (lf 878301994572759086) (lf 945870276460675108) (lf 14698373275)) (node (lf 12685107357) (lf 7822203205952626606120) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 936823495659749384) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 120953527591004) (lf 2105591) (lf 2105591))) (node (node (lf 319523) (lf 117660831105096) (lf 114356457701424) (lf 319523)) (node (lf 5436416009) (lf 7822239238048180518958) (lf 5436416009) (lf 5436416009)) (node (lf 108807456308923179341512744) (lf 909808494965243924) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227941) (lf 891787497708126216) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 9518673074317735018500) (lf 3227955) (lf 9002902895471056437256) (lf 9518673074317735018500)) (node (lf 88859811120682653817520134) (lf 116559172075604) (lf 990889781804892210) (lf 88859811120682653817520134)) (node (lf 893003) (lf 864786792409727022) (lf 893003) (lf 893003)) (node (lf 16040943787) (lf 14965669924) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 3473761) (lf 9002947933666353479692) (lf 13624270987)) (node (lf 61026184060971) (lf 837769590141796368) (lf 936859780415881290) (lf 61026184060971)) (node (lf 12470512453668838203410) (lf 963872581281824826) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 68727597867123) (lf 105014769844266) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537312389) (lf 113262784528400) (lf 9003001981259928535060) (lf 10537312389)) (node (lf 35737953558569) (lf 7822203199355556839452) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407790235) (lf 9150666041026793046100) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599003) (lf 945864779774967878) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719763613) (lf 878304194132918326) (lf 91266713321510) (lf 121508719763613)) (node (lf 1564855) (lf 8855274917277769089064) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 1004393985764278284) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 630578721870413832) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3375425) (lf 9003056017858387312648) (lf 872488965)) (node (lf 26940786663461) (lf 1117012567442522202) (lf 1044949469739221048) (lf 26940786663461)) (node (lf 131405666967755) (lf 9150539919346505515054) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449731119) (lf 122609505796132) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 3408241) (lf 1098959680723779604) (lf 5301739535)) (node (lf 35737416622097) (lf 105557948629008) (lf 990906274479308880) (lf 35737416622097)) (node (lf 7852433491) (lf 8043735284817523802176) (lf 7852433491) (lf 7852433491)) (node (lf 16712114405) (lf 127550328922160) (lf 16712114405) (lf 16712114405))) (node (node (lf 1761431) (lf 878304192388087836) (lf 7248150564) (lf 1761431)) (node (lf 94905178124558541550600218) (lf 7600923335263932383260) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321749) (lf 105015306608690) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672658419804) (lf 1044946177043005514) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 188431) (lf 927848738104918074) (lf 9003001993354556440618) (lf 188431)) (node (lf 1728707) (lf 92365419773992) (lf 1728707) (lf 1728707)) (node (lf 827429) (lf 945860934504169484) (lf 827429) (lf 827429)) (node (lf 3285391) (lf 846751500763168776) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 3342663) (lf 7674611223571009454092) (lf 2617434119)) (node (lf 31339370061833) (lf 85766739034128) (lf 7674755365147364638780) (lf 31339370061833)) (node (lf 7583965263) (lf 864791188845625398) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695729) (lf 105014500917286) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 82209907429036952849072136) (lf 3539321) (lf 891794094777892884) (lf 82209907429036952849072136)) (node (lf 12550824083) (lf 138546787188752) (lf 12550824083) (lf 12550824083)) (node (lf 134705007206549) (lf 1080977167783411784) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130775) (lf 1044932977064927282) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959660571) (lf 878307491728326696) (lf 936857579513495588) (lf 3959660571)) (node (lf 68723570860061) (lf 9298113862040845713436) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510666338460) (lf 860285394489851912) (lf 121510666338460) (lf 121510666338460)) (node (lf 1153060609204125884) (lf 990907379560972370) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8191210140627507527822) (lf 963875884313002048) (lf 945864778902454320) (lf 8191210140627507527822)) (node (lf 127007486173319) (lf 9150566937645734903848) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781959) (lf 860278798225293332) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 846751500763267080) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40133315338245) (lf 3293523) (lf 8560136003903971360780) (lf 40133315338245)) (node (lf 11745452171) (lf 92365419511824) (lf 8117504250012521594950) (lf 11745452171)) (node (lf 62127843385361) (lf 9298113876334496874550) (lf 62127843385361) (lf 62127843385361)) (node (lf 1990771) (lf 990896932522786854) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 107213658325027) (lf 891794097328144404) (lf 14161207443)) (node (lf 31339772796967) (lf 6420223628153316507676) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761493) (lf 1135039055815114824) (lf 1761493) (lf 1761493)) (node (lf 13872528070710259417144) (lf 7248535608) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 51129237020685) (lf 878307492130979886) (lf 1098992666072973348) (lf 51129237020685)) (node (lf 12953559197) (lf 8855220874082240544808) (lf 12953559197) (lf 12953559197)) (node (lf 106390194929471084095471648) (lf 1004418174752014344) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 127556167499880) (lf 2056439) (lf 2056439))) (node (node (lf 1400995) (lf 13087014984) (lf 1098993765584617520) (lf 1400995)) (node (lf 1663051) (lf 8855256906177794457646) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 945860935041040404) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162407) (lf 990866690986672136) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 9002920909869565952008) (lf 1335429)) (node (lf 100616656707719) (lf 1117009268907638868) (lf 891816085010481208) (lf 100616656707719)) (node (lf 893009) (lf 954858784151896110) (lf 893009) (lf 893009)) (node (lf 1126030764498567338) (lf 6375800868) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 990868891083964428) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 954863182198259728) (lf 945866979670638666) (lf 91277957943850287122169870)) (node (lf 133605361377491) (lf 927847081589669952) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389332) (lf 14965735472) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14295408773) (lf 10939531280) (lf 91263223513124) (lf 14295408773)) (node (lf 1405158271937331240) (lf 8855220867485170778140) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 9224371956933029609626) (lf 1080981565830070358) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 1004423676470984774) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719730829) (lf 927848737836482614) (lf 8560226090190170095654) (lf 121508719730829)) (node (lf 35737953509409) (lf 7600923341861002149928) (lf 35737953509409) (lf 35737953509409)) (node (lf 1990819) (lf 860285394758287372) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 6936642379230459625480) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 7453151215494289850380) (lf 2483134469)) (node (lf 31339370061863) (lf 136352529055840) (lf 1044950569250865208) (lf 31339370061863)) (node (lf 131405666967695) (lf 981880382721572910) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194287) (lf 120959097602084) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 3506545) (lf 9002776801278559600660) (lf 11745222791)) (node (lf 62126769446953) (lf 981890277923356688) (lf 990907373990936658) (lf 62126769446953)) (node (lf 6241820693) (lf 9298113881832055013440) (lf 6241820693) (lf 6241820693)) (node (lf 16980549845) (lf 134153237332016) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642887) (lf 954870333855924252) (lf 108856349229092) (lf 14429642887)) (node (lf 103916399583387) (lf 8855301932278463594524) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321693) (lf 630578720997998600) (lf 6510321693) (lf 6510321693)) (node (lf 139105067245789) (lf 111057922941002) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319063) (lf 102265520914490) (lf 108856349229104) (lf 1319063)) (node (lf 1459221260487163908) (lf 7822347321140702724136) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7449944167) (lf 990868890211549196) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 945830694041714696) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3539273) (lf 990868890009862156) (lf 11208302727)) (node (lf 128104447402121) (lf 1080949679992307728) (lf 8560226102284798001212) (lf 128104447402121)) (node (lf 44535523123217) (lf 864791190456238134) (lf 44535523123217) (lf 44535523123217)) (node (lf 111225344864161882050265136) (lf 122606687027238) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3422724115) (lf 3391869) (lf 990873288056438804) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 1080980466318344208) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248672278) (lf 116554675683400) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 108864469516344) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 963877533915988008) (lf 108858899480612) (lf 10537361555)) (node (lf 1423205656265465884) (lf 1116978477548699676) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 138553297895580) (lf 74773166489608) (lf 138553297895580) (lf 138553297895580)) (node (lf 1007735) (lf 115461539594322) (lf 1007735) (lf 1007735))) (node (node (lf 6509830173) (lf 107215269396544) (lf 936859778536783920) (lf 6509830173)) (node (lf 1035945575395639430) (lf 1134999473396383784) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500755017) (lf 105013292957716) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473693) (lf 990866690986606600) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205152082650513412) (lf 3424599) (lf 8560181039900245147660) (lf 9740205152082650513412)) (node (lf 15771984011) (lf 819750793317302288) (lf 8117513257211776352326) (lf 15771984011)) (node (lf 16107839694) (lf 1135007169977778230) (lf 16107839694) (lf 16107839694)) (node (lf 7718199347) (lf 1044926379995160614) (lf 7718199347) (lf 7718199347))) (node (node (lf 7748434236364146507923) (lf 89620666875920) (lf 8560199058696801173524) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 756690504137375772) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 963883576398102606) (lf 1794139) (lf 1794139)) (node (lf 16712130793) (lf 1004411581171810364) (lf 16712130793) (lf 16712130793))) (node (node (lf 85837127663781805736280084) (lf 963877534318641198) (lf 1098999263142838308) (lf 85837127663781805736280084)) (node (lf 139101174472861) (lf 7084369471799921393704) (lf 139101174472861) (lf 139101174472861)) (node (lf 876647) (lf 1044909887320743944) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 134153237332076) (lf 2023647) (lf 2023647))) (node (node (lf 10773348921001831055364) (lf 138551552344136) (lf 7674692309255023198258) (lf 10773348921001831055364)) (node (lf 58829979639883) (lf 837765193034842158) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803241) (lf 990873288258060308) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162411) (lf 7305757404690416893960) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 9002947931467330224136) (lf 1335431)) (node (lf 127005875364007) (lf 117660831187030) (lf 990900775847247928) (lf 127005875364007)) (node (lf 892941) (lf 1116988373153153070) (lf 892941) (lf 892941)) (node (lf 8389533805) (lf 108864469516324) (lf 8389533805) (lf 8389533805))) (node (node (lf 1946296333) (lf 3309923) (lf 81367081975828) (lf 1946296333)) (node (lf 855780147877691534) (lf 1116992771199516688) (lf 9003002010946742485066) (lf 855780147877691534)) (node (lf 8043744303020015894674) (lf 105559559307328) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936101522781798484) (lf 111063492804656) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1237015) (lf 136350381572112) (lf 3758489636) (lf 1237015)) (node (lf 1531963) (lf 7084369465202851627036) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 1135026961187078234) (lf 6510321755) (lf 6510321755)) (node (lf 2072701) (lf 108858899685446) (lf 2072701) (lf 2072701))) (node (node (lf 8117414155484147122316) (lf 100066497658934) (lf 936842186350526506) (lf 8117414155484147122316)) (node (lf 96718788228421268288176160) (lf 864783493874843688) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852597349) (lf 122604942196748) (lf 7852597349) (lf 7852597349)) (node (lf 17249018049) (lf 7748299118475156291592) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 303109) (lf 3195205) (lf 76969572335628) (lf 303109)) (node (lf 57728185999399) (lf 1117024662070427760) (lf 120953527566392) (lf 57728185999399)) (node (lf 8781650092566125297862) (lf 1135002771931267118) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911023) (lf 127550328922148) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175837705) (lf 3309941) (lf 945837291111579668) (lf 26939175837705)) (node (lf 11216124826914795094032) (lf 1135012667535654928) (lf 1099005860212736104) (lf 11216124826914795094032)) (node (lf 16443416787) (lf 1080969471202164800) (lf 16443416787) (lf 16443416787)) (node (lf 8121147507) (lf 1004411580500721714) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237129) (lf 1080971123422527516) (lf 120952453529636) (lf 1237129)) (node (lf 7010609527555859234970) (lf 981870486714122268) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 105012487553032) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719037) (lf 945870277333106768) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269911) (lf 1116999922454822970) (lf 120952453529648) (lf 1269911)) (node (lf 56630687899719) (lf 954855486422417448) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927751) (lf 105012756578316) (lf 7449927751) (lf 7449927751)) (node (lf 3375377) (lf 1098953083654012936) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 9002812825677532119052) (lf 11208417415)) (node (lf 127554691580040) (lf 819747494782369808) (lf 8560280145480326545468) (lf 127554691580040)) (node (lf 6510223433) (lf 954863182198407222) (lf 6510223433) (lf 6510223433)) (node (lf 132507192074449) (lf 1004411579695415334) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422773267) (lf 3539325) (lf 7305757411287486660628) (lf 3422773267)) (node (lf 16443220117) (lf 119853210615824) (lf 16443220117) (lf 16443220117)) (node (lf 14430134423) (lf 117654187327560) (lf 14430134423) (lf 14430134423)) (node (lf 2039929) (lf 122609505796152) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 1116985077504344104) (lf 990902974870536228) (lf 12550627475)) (node (lf 139101174472891) (lf 6715398561528040243240) (lf 139101174472891) (lf 139101174472891)) (node (lf 778327) (lf 909832137216704520) (lf 778327) (lf 778327)) (node (lf 974943) (lf 1099000918718709842) (lf 974943) (lf 974943))) (node (node (lf 1319069) (lf 1135014321366990912) (lf 1098989367538040880) (lf 1319069)) (node (lf 4899528713) (lf 6863008546213539004462) (lf 4899528713) (lf 4899528713)) (node (lf 66528037642281) (lf 860290892853379092) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473695) (lf 8117369107938839773192) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1138699) (lf 3391835) (lf 8117477196528920117260) (lf 1138699)) (node (lf 12617859212) (lf 927837185984806928) (lf 990900776921169990) (lf 12617859212)) (node (lf 1728595) (lf 8855301948771138011194) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1099000915765919782) (lf 16443662515) (lf 16443662515))) (node (node (lf 1243039678521843730) (lf 100066497314832) (lf 8117504222524730900500) (lf 1243039678521843730)) (node (lf 93696104730988573316399126) (lf 756690505747988508) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138003542139091) (lf 1135020364117311566) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018089) (lf 1044940129527726140) (lf 17249018089) (lf 17249018089))) (node (node (lf 103914386186389) (lf 107214061436974) (lf 936839987327270950) (lf 103914386186389)) (node (lf 16980091037) (lf 8855256902879259574312) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 1098983321566609416) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 630578717038575624) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 30239724216359) (lf 113260637192270) (lf 9002902918560800620594) (lf 30239724216359)) (node (lf 1053962173398212802) (lf 8855274920576303972398) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117020816129425576) (lf 81371108990996) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359023) (lf 8117414143935113560072) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 8117459179931387346952) (lf 90119)) (node (lf 88858040197222780681601030) (lf 1135020368882270286) (lf 9002947954557074407474) (lf 88858040197222780681601030)) (node (lf 663627) (lf 7822284274044454305838) (lf 663627) (lf 663627)) (node (lf 7315742763) (lf 122606686879780) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476770955) (lf 3375457) (lf 8117504218126684389388) (lf 11476770955)) (node (lf 1540236) (lf 1080959575597105168) (lf 7748569370736682729546) (lf 1540236)) (node (lf 12470512453668972429395) (lf 8855392020763685584954) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16309182643) (lf 945860936517435434) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220755) (lf 107215269134352) (lf 945837292856688660) (lf 1220755)) (node (lf 1107989974220161174) (lf 6862972507520915324956) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138003407855819) (lf 1080980466318442580) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 936857580520210502) (lf 8255135803) (lf 8255135803))) (node (node (lf 88521223348365) (lf 1135002771930857507) (lf 909818389160460326) (lf 88521223348365)) (node (lf 516143) (lf 7822257249148155150376) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 76972189581324) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 7748263089678137262088) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335443) (lf 3277117) (lf 990866692060708872) (lf 1335443)) (node (lf 8486322021408760414342) (lf 119857706958938) (lf 1044946171204288568) (lf 8486322021408760414342)) (node (lf 100949364644900102929465358) (lf 7896161322331974303790) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 122609103093796) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973579) (lf 3244397) (lf 936830091722522644) (lf 1140973579)) (node (lf 35737416622121) (lf 1080966172666970128) (lf 945870278205522000) (lf 35737416622121)) (node (lf 6241820755) (lf 927847082797678656) (lf 6241820755) (lf 6241820755)) (node (lf 16443662549) (lf 122609640030256) (lf 16443662549) (lf 16443662549))) (node (node (lf 1237139) (lf 783715955829489692) (lf 115454224236580) (lf 1237139)) (node (lf 94902964506261946789871642) (lf 7822257242551085383708) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8389369947) (lf 105012756471820) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366077) (lf 945866978798223434) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 221207) (lf 1135014320695902262) (lf 7674737340853250474026) (lf 221207)) (node (lf 140750441922720) (lf 954855485617012776) (lf 140750441922720) (lf 140750441922720)) (node (lf 7315693605) (lf 909832137485139980) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 765686706262540296) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3211591) (lf 76973061996556) (lf 1105927)) (node (lf 31338833158153) (lf 819740897712504848) (lf 7748524327043827548220) (lf 31338833158153)) (node (lf 1712209) (lf 837769591081353270) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 134148203995172) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 82209907356971112272592904) (lf 3424633) (lf 7748434233061047418900) (lf 82209907356971112272592904)) (node (lf 12550856883) (lf 6443040784) (lf 12550856883) (lf 12550856883)) (node (lf 16443482325) (lf 9298276011418640646208) (lf 16443482325) (lf 16443482325)) (node (lf 7986667575) (lf 990896933328093234) (lf 7986667575) (lf 7986667575))) (node (node (lf 87970997764232) (lf 878304193193394216) (lf 990895278289027108) (lf 87970997764232)) (node (lf 1548349) (lf 954848889352650780) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 1004393985495842824) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345000124) (lf 114356457824336) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1564823) (lf 927847087293972544) (lf 1044938474622779440) (lf 1564823)) (node (lf 12027736550504854511622) (lf 8855401018067335692328) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15638257831) (lf 105013292859412) (lf 15638257831) (lf 15638257831)) (node (lf 3195157) (lf 7674611221371986198536) (lf 3195157) (lf 3195157)))) (node (node (node (lf 22541129293831) (lf 3195219) (lf 1044912086343680012) (lf 22541129293831)) (node (lf 10994736874783047434250) (lf 954855485616750608) (lf 8560199086184591867974) (lf 10994736874783047434250)) (node (lf 7583965201) (lf 954863183003811894) (lf 7583965201) (lf 7583965201)) (node (lf 140753663541456) (lf 1004417077253636134) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12013707411) (lf 3473791) (lf 7453376399873705295892) (lf 12013707411)) (node (lf 134153036513428) (lf 1117024657037197328) (lf 134153036513428) (lf 134153036513428)) (node (lf 118211661586583) (lf 136347495694408) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 127556167467064) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8043618171440365453450) (lf 837765199141748782) (lf 990906273405468708) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 7895990182247599030312) (lf 16980091067) (lf 16980091067)) (node (lf 12987084341976450695248) (lf 1004417075240370184) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105583) (lf 122610311331932) (lf 2105583) (lf 2105583))) (node (node (lf 352291) (lf 119859854393416) (lf 1098992666072973360) (lf 352291)) (node (lf 7047028745) (lf 7896026214343152943150) (lf 7047028745) (lf 7047028745)) (node (lf 108807751456828358694338600) (lf 1004413777510744084) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260709) (lf 909801896486043656) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3277107) (lf 7674755336560062316552) (lf 1106053)) (node (lf 100617059377319) (lf 116561319559252) (lf 9003001997752602951730) (lf 100617059377319)) (node (lf 614413) (lf 8855301942174068244526) (lf 614413) (lf 614413)) (node (lf 16846250187) (lf 105015306240036) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476885643) (lf 3490145) (lf 8117513225325939146764) (lf 11476885643)) (node (lf 25841409253391) (lf 864791188308672528) (lf 9002947967751213940810) (lf 25841409253391)) (node (lf 12470512453668972421138) (lf 981886979791339578) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 66528306159701) (lf 1098983323848310826) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1286293) (lf 116561319460880) (lf 9003056024455457079316) (lf 1286293)) (node (lf 66524816023607) (lf 7895990175650529263644) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 9298239993616737894484) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 1004418178912763974) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386137229) (lf 864791194952532022) (lf 7674692302657953431590) (lf 103914386137229)) (node (lf 1564847) (lf 9150422822457658785832) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 860280996711710732) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 9002641686692668473352) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1098953083654602760) (lf 1409359877)) (node (lf 31338833174565) (lf 1135026965952036954) (lf 114356457701432) (lf 31338833174565)) (node (lf 114912858300559) (lf 9298113871936450363438) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194347) (lf 115461539381284) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 3441009) (lf 6936723450620822208532) (lf 5301985295)) (node (lf 62126769446959) (lf 927847081589604368) (lf 9003002014245277368400) (lf 62126769446959)) (node (lf 5704933397) (lf 954868680561950784) (lf 5704933397) (lf 5704933397)) (node (lf 16712114389) (lf 12818677808) (lf 16712114389) (lf 16712114389))) (node (node (lf 12282159251) (lf 878307490923020316) (lf 134148203610148) (lf 12282159251)) (node (lf 94905178124557991190806554) (lf 7822284264148849655836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057749) (lf 12818571320) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419772) (lf 1044946171204460618) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 778263) (lf 954870335869190202) (lf 936846584397054000) (lf 778263)) (node (lf 696393) (lf 1080956277062434856) (lf 696393) (lf 696393)) (node (lf 16443580645) (lf 945832893937762316) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 891787497707962376) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3375433) (lf 76969572433932) (lf 4765048839)) (node (lf 57728186064937) (lf 927827290380009488) (lf 7748542341442337062972) (lf 57728186064937)) (node (lf 5436465169) (lf 7600923349557583544374) (lf 5436465169) (lf 5436465169)) (node (lf 62129722499121) (lf 860285396503117862) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 82209907429036952849055752) (lf 3187075) (lf 909808493555810324) (lf 82209907429036952849055752)) (node (lf 16308986035) (lf 113256140750864) (lf 16308986035) (lf 16308986035)) (node (lf 1098999269653364884) (lf 1117005965339246664) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130743) (lf 105015306715186) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107144219) (lf 107213658587176) (lf 945864778902454308) (lf 6107144219)) (node (lf 68723839311901) (lf 963856088607408156) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135028616763703452) (lf 801715506838388744) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056887) (lf 990907373118521426) (lf 1056887) (lf 1056887))) (node (node (lf 1318945) (lf 963877535526600768) (lf 990900775847247920) (lf 1318945)) (node (lf 1035945575865442498) (lf 9298140890235679752232) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781927) (lf 747678908379611156) (lf 16577781927) (lf 16577781927)) (node (lf 3293463) (lf 891787497708060680) (lf 3293463) (lf 3293463)))) (node (node (node (lf 40134926016521) (lf 3342675) (lf 7674737324360576057356) (lf 40134926016521)) (node (lf 15772016811) (lf 1080956277062172688) (lf 8560226107782356140102) (lf 15772016811)) (node (lf 62128917192721) (lf 963870382258569270) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679251) (lf 990883183862710310) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 107214597963811) (lf 9002902902068126203924) (lf 12013756563)) (node (lf 31339772796951) (lf 6715371533333206204444) (lf 31339772796951) (lf 31339772796951)) (node (lf 2040023) (lf 1135043453861691464) (lf 2040023) (lf 2040023)) (node (lf 13872528070710125199416) (lf 14966161464) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 51131384569877) (lf 107214061240366) (lf 990907372917112868) (lf 51131384569877)) (node (lf 16980123837) (lf 9150368779262130241576) (lf 16980123837) (lf 16980123837)) (node (lf 12987084341976450596896) (lf 990896930509520904) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056431) (lf 127550597431391) (lf 2056431) (lf 2056431))) (node (node (lf 1466531) (lf 131952334995528) (lf 1044956066809086000) (lf 1466531)) (node (lf 6107553867) (lf 9150404811357684154414) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803301) (lf 945837291984273428) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211559) (lf 1044909887320424456) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 8117504215927661133832) (lf 1597573)) (node (lf 127005875314855) (lf 1135023667417153620) (lf 936852081955274808) (lf 127005875314855)) (node (lf 663565) (lf 963865983540854830) (lf 663565) (lf 663565)) (node (lf 7584194667) (lf 14965735460) (lf 7584194667) (lf 7584194667))) (node (node (lf 1155085) (lf 3195235) (lf 9003001976861882023948) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 981884780365135888) (lf 9002956974950468698186) (lf 91277957943850287122137102)) (node (lf 120410953375891) (lf 954868679756546112) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936103172250681444) (lf 105015977410608) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1745045) (lf 13087014928) (lf 936839987327189028) (lf 1745045)) (node (lf 11511308769138242404392) (lf 9150368772665060474908) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 9224371956382669815962) (lf 1135024762163822678) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 1044943978019749958) (lf 16846250171) (lf 16846250171))) (node (node (lf 6936696433977169445004) (lf 954870335600754742) (lf 936839989206581286) (lf 6936696433977169445004)) (node (lf 70922862534705) (lf 7822284270745919422504) (lf 70922862534705) (lf 70922862534705)) (node (lf 8929278100447367282850) (lf 801717705861644300) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 7305577260705321746440) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 106501) (lf 3522881) (lf 7674512144379207122956) (lf 106501)) (node (lf 26940786663433) (lf 138549404860512) (lf 115455969345592) (lf 26940786663433)) (node (lf 131405532717255) (lf 9150566940944269787182) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 120952655151140) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 3539313) (lf 81367618945044) (lf 13892706439)) (node (lf 62125695639569) (lf 105559559241744) (lf 9003002015344788996178) (lf 62125695639569)) (node (lf 64327672045589) (lf 963875879816708160) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443547861) (lf 105015306289202) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429905047) (lf 963877533110681628) (lf 111055640920100) (lf 14429905047)) (node (lf 138001394393259) (lf 9150449837458353291292) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057693) (lf 1004379691844468744) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245757) (lf 122609103372362) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319055) (lf 107214866743354) (lf 111055640920112) (lf 1319055)) (node (lf 1630279) (lf 927833888658145320) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1004423672578670604) (lf 7986815079) (lf 7986815079)) (node (lf 3260681) (lf 990866690986508296) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 76973062094860) (lf 13355786375)) (node (lf 11342758024) (lf 1116978477548142608) (lf 936852083834486844) (lf 11342758024)) (node (lf 62128917192783) (lf 8855301946572114755638) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991998988336) (lf 860290894061338662) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5570207763) (lf 3416479) (lf 1044916484390191124) (lf 5570207763)) (node (lf 12685041813) (lf 1117009263874179088) (lf 12685041813) (lf 12685041813)) (node (lf 12618104422856248573974) (lf 1080980466318344264) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781943) (lf 108858027065400) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 981891932425502760) (lf 1098987168514752548) (lf 10537361547)) (node (lf 12953559227) (lf 1134992876326617116) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 891817738707189768) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 115455969452114) (lf 1007727) (lf 1007727))) (node (node (lf 4362346513) (lf 1080971125838446656) (lf 945866977925742640) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 9150666016837537234984) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273269289) (lf 860285395295158292) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490077) (lf 1044909887320358920) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11342520455) (lf 3473751) (lf 9002902897670079692812) (lf 11342520455)) (node (lf 102816082649227) (lf 837765192095219728) (lf 945864780647383110) (lf 102816082649227)) (node (lf 16107839694) (lf 864793387868880954) (lf 16107839694) (lf 16107839694)) (node (lf 16577896691) (lf 105014501408806) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 107212852920336) (lf 909808495837659156) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 7600815248872875294748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 981897974907617358) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283625) (lf 936852082962071612) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280076) (lf 981891932828155950) (lf 127550597431332) (lf 85837127663781805736280076)) (node (lf 1548445) (lf 819747495990444072) (lf 1548445) (lf 1548445)) (node (lf 942183) (lf 105012488142856) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 134148204101727) (lf 2023615) (lf 2023615))) (node (node (lf 10773348921001831055364) (lf 954876383787122766) (lf 7748524321546269409330) (lf 10773348921001831055364)) (node (lf 12175328519692063694858) (lf 7822257252446690033710) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1117024664621465828) (lf 1044940126843371540) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244331) (lf 7453331357280361742344) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 8117513223126915891208) (lf 1597575)) (node (lf 127005875298439) (lf 1080981569252753494) (lf 1044943972181000248) (lf 127005875298439)) (node (lf 7315628045) (lf 1135002771931070510) (lf 7315628045) (lf 7315628045)) (node (lf 13429788193594314408036) (lf 108858027065380) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246859) (lf 3342691) (lf 81367618846740) (lf 10537246859)) (node (lf 1071961176664260774) (lf 1135007169977434128) (lf 1044946171472969802) (lf 1071961176664260774)) (node (lf 8929188018558074372242) (lf 1080969471201968192) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250566740) (lf 122609103093808) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3691175955) (lf 136352529055760) (lf 103358119936036) (lf 3691175955)) (node (lf 33539064487979) (lf 819740898920677404) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 1117024657037197408) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084845) (lf 1098987173548294214) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8117414157133615890572) (lf 107214598307894) (lf 9002812842170206535722) (lf 8117414157133615890572)) (node (lf 96718788228421268019740704) (lf 8855301938875533361192) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 860261) (lf 846753702135431180) (lf 860261) (lf 860261)) (node (lf 17248952513) (lf 8117233999950018412552) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 891789696731217932) (lf 9463472261)) (node (lf 57727112241161) (lf 1135039060579942512) (lf 1098999263142838328) (lf 57727112241161)) (node (lf 8191291231262545068174) (lf 9150666020136072118318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040714415) (lf 12818677796) (lf 16040714415) (lf 16040714415))) (node (node (lf 44531361882121) (lf 3342709) (lf 990873288056373268) (lf 44531361882121)) (node (lf 1466419) (lf 113254932742160) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 1116998268757999680) (lf 14295916693) (lf 14295916693)) (node (lf 8121147495) (lf 936846585403932722) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805747849) (lf 1116999920441557020) (lf 127550328602660) (lf 10805747849)) (node (lf 9224227824150620029098) (lf 85768350007324) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369885) (lf 74773166325768) (lf 8389369885) (lf 8389369885)) (node (lf 141304224522429) (lf 1004418179583852624) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1269903) (lf 1135014320964337722) (lf 127550328602672) (lf 1269903)) (node (lf 12027736550504854519879) (lf 8855392010868080934952) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 6912794663) (lf 76973062479884) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 747672308155727880) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3440975) (lf 891789696731381772) (lf 13355901063)) (node (lf 15570641032) (lf 837761893560287248) (lf 990895279363031100) (lf 15570641032)) (node (lf 7583965257) (lf 100062001168438) (lf 7583965257) (lf 7583965257)) (node (lf 141303419314385) (lf 909832139229970470) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5570256915) (lf 3359103) (lf 7453331363877431509012) (lf 5570256915)) (node (lf 12617924756) (lf 1117012562409111568) (lf 12617924756) (lf 12617924756)) (node (lf 16577650887) (lf 1080981565829988424) (lf 16577650887) (lf 16577650887)) (node (lf 66528440393785) (lf 115461539381304) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14698111123) (lf 1116999921246863400) (lf 1044946171204288548) (lf 14698111123)) (node (lf 1548475) (lf 6862972514117985091624) (lf 1548475) (lf 1548475)) (node (lf 778319) (lf 909801897895477256) (lf 778319) (lf 778319)) (node (lf 909407) (lf 1044956072647655516) (lf 909407) (lf 909407))) (node (node (lf 12953329821) (lf 113262784528456) (lf 945870276460675120) (lf 12953329821)) (node (lf 57729796874311) (lf 7084369475098456277038) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 891817739512496148) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490079) (lf 801715507710803976) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2885787659) (lf 3473755) (lf 8560199054298754662412) (lf 2885787659)) (node (lf 1540266) (lf 954858784151683088) (lf 9003002008747719229510) (lf 1540266)) (node (lf 50033618231379) (lf 102261024423994) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 105014769352746) (lf 16577880275) (lf 16577880275))) (node (node (lf 1243039678052057092) (lf 107214597963792) (lf 8560226080294565445652) (lf 1243039678052057092)) (node (lf 100617327796375) (lf 8855193845887406506012) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 963886874932985940) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284712) (lf 103361341546556) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506572230805) (lf 1080971124630487086) (lf 990883183661023270) (lf 121506572230805)) (node (lf 1564735) (lf 9297978760649094119464) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 860268902083624972) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 630578718380752904) (lf 2105473) (lf 2105473))) (node (node (lf 56628003282983) (lf 113262784675918) (lf 8117477217419641045042) (lf 56628003282983)) (node (lf 981897982089117834) (lf 9150422825756193669166) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117024664621465768) (lf 122605479493652) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3408175) (lf 8560136001704948105224) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155655) (lf 3162419) (lf 8560181037701221892104) (lf 155655)) (node (lf 88859811120685952419553314) (lf 963886881576763476) (lf 945853785531105330) (lf 88859811120685952419553314)) (node (lf 7315529803) (lf 7896071250339426730030) (lf 7315529803) (lf 7315529803)) (node (lf 7181262891) (lf 105014769303588) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3408225) (lf 8560226075896518934540) (lf 13624254603)) (node (lf 1433647) (lf 1116988373152940048) (lf 8117504252211544850506) (lf 1433647)) (node (lf 12470404365078758055954) (lf 9150539925943575281722) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 9224480056519836713138) (lf 990896932791222314) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408787) (lf 13086818320) (lf 9002956945263654748180) (lf 14295408787)) (node (lf 1107989974220062870) (lf 7084333436405832597532) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 120410684874907) (lf 1117009263874277460) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599027) (lf 1004417079401119814) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914654638221) (lf 1135002774548742190) (lf 936839987327336486) (lf 103914654638221)) (node (lf 1581247) (lf 7896044225443127574568) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 122604942032908) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 8117197971152999383048) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597587) (lf 3326269) (lf 9003001974662858768392) (lf 1597587)) (node (lf 8486322024707295297670) (lf 119859854442586) (lf 111057922768952) (lf 8486322024707295297670)) (node (lf 100949364644900102929432590) (lf 954858784957300782) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960495) (lf 114362027737124) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140973575) (lf 3309933) (lf 990873288056274964) (lf 1140973575)) (node (lf 26941189333009) (lf 1116994970222805008) (lf 9002956978249003581520) (lf 26941189333009)) (node (lf 64327672045651) (lf 9150512907644345892928) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028053) (lf 120959097602096) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237127) (lf 878297595318222876) (lf 120952453464100) (lf 1237127)) (node (lf 94905178124558541550665770) (lf 9150422815860589019164) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869853) (lf 12818571300) (lf 6241869853) (lf 6241869853)) (node (lf 68727329235005) (lf 990902975072010314) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221199) (lf 878307492936286266) (lf 8117459198623085019178) (lf 221199)) (node (lf 1630403) (lf 963862685005971496) (lf 1630403) (lf 1630403)) (node (lf 958565) (lf 909804096918732812) (lf 958565) (lf 958565)) (node (lf 3219847) (lf 74770012209160) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 747674507715854348) (lf 2617319431)) (node (lf 57728185999397) (lf 837755296490422288) (lf 8117459208518689669180) (lf 57728185999397)) (node (lf 5436465225) (lf 7822257256844736544822) (lf 5436465225) (lf 5436465225)) (node (lf 62129856913457) (lf 134155384815652) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 82209907429028706310520840) (lf 3449251) (lf 9002812830075578630164) (lf 82209907429028706310520840)) (node (lf 12282388627) (lf 131948912115728) (lf 12282388627) (lf 12282388627)) (node (lf 14832803989) (lf 954876376337989704) (lf 14832803989) (lf 14832803989)) (node (lf 16712130803) (lf 990889780932476978) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269787) (lf 864783491727163427) (lf 1044938474622779428) (lf 1269787)) (node (lf 35738222026781) (lf 8855392004271011168284) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053717661) (lf 860280996443275272) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609606779068) (lf 1098992666073096272) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1826967) (lf 927848738507571264) (lf 103361341259824) (lf 1826967)) (node (lf 127008023109831) (lf 981877084186689576) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 81370236092436) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 8117333079141820743688) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133315338247) (lf 3227987) (lf 76973062160396) (lf 40133315338247)) (node (lf 10994736881380117200906) (lf 963862685005709328) (lf 9002920943954426413126) (lf 10994736881380117200906)) (node (lf 62128917192777) (lf 8855392018564662329398) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153054011731804368) (lf 945860936248999974) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161191059) (lf 3506559) (lf 7674737328758622568468) (lf 14161191059)) (node (lf 16376103060) (lf 1135039055815114768) (lf 16376103060) (lf 16376103060)) (node (lf 9076798001593970114710) (lf 138546787385416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 127550328922168) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1286173) (lf 878304193596047406) (lf 1044949469739221028) (lf 1286173)) (node (lf 139100906021021) (lf 8043564134837543878696) (lf 139100906021021) (lf 139100906021021)) (node (lf 12986944728738600452128) (lf 945860934235734024) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105567) (lf 1098999268176199772) (lf 2105567) (lf 2105567))) (node (node (lf 417827) (lf 6443040803) (lf 990907372917112880) (lf 417827)) (node (lf 57729796874249) (lf 8043600166933097791534) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803303) (lf 936830092729516052) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309861) (lf 936823494652919816) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3309875) (lf 7748542312855034740744) (lf 1138821)) (node (lf 96218610196615) (lf 1080980466318344227) (lf 9003056040948131495986) (lf 96218610196615)) (node (lf 7315480589) (lf 9150449847353957941294) (lf 7315480589) (lf 7315480589)) (node (lf 16846250155) (lf 122607492284452) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624369291) (lf 3514795) (lf 945832894810177548) (lf 13624369291)) (node (lf 61026049810471) (lf 100060390408208) (lf 8117513259410799607882) (lf 61026049810471)) (node (lf 120410953392339) (lf 1116994970223116346) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867109) (lf 105015306240048) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14295474325) (lf 117660831105040) (lf 1098959680724369428) (lf 14295474325)) (node (lf 66524279136297) (lf 8043564128240474112028) (lf 66524279136297) (lf 66524279136297)) (node (lf 8191345281055680184474) (lf 9298276022413756923988) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 990900782491205702) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572181645) (lf 878307492667850806) (lf 8117414160427787976742) (lf 121506572181645)) (node (lf 1581121) (lf 9297996775047603634216) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 765688908842614796) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 666607514057605128) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 666609714423037964) (lf 2483101701)) (node (lf 22542605918217) (lf 131952334995552) (lf 1098992666072973368) (lf 22542605918217)) (node (lf 131405666967751) (lf 9150548926545760272430) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194343) (lf 115455096930340) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 3457393) (lf 9002758786880050085908) (lf 11745222795)) (node (lf 62125695688721) (lf 954868679756480528) (lf 1044949470007853136) (lf 62125695688721)) (node (lf 64327135158293) (lf 8855392024062220468288) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461525) (lf 7248535600) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429642899) (lf 107212853280796) (lf 891810587452260388) (lf 14429642899)) (node (lf 103916399648939) (lf 7896071240443822080028) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555767837) (lf 12818677855) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658288700) (lf 1044957722653294666) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614215221262) (lf 963877535123947578) (lf 1098976173398310960) (lf 86441664369572614215221262)) (node (lf 827477) (lf 1116985074618269736) (lf 827477) (lf 827477)) (node (lf 16376463589) (lf 1004418175020449804) (lf 16376463589) (lf 16376463589)) (node (lf 3482023) (lf 909801896485879816) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3424585) (lf 909804095509233676) (lf 9597689991)) (node (lf 57727649128457) (lf 954848888546885648) (lf 8117477222917199183932) (lf 57727649128457)) (node (lf 53331750412361) (lf 7822284278442500816950) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 1004400584578973734) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 3219847) (lf 936830091722686484) (lf 1204243)) (node (lf 16308920467) (lf 1135020364117164048) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 963886874261880904) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 122607492759602) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959644171) (lf 927848736896958504) (lf 990900775847247908) (lf 3959644171)) (node (lf 1423205656265465914) (lf 981870487116922908) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 138553297944732) (lf 1004400582565707784) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056879) (lf 1044950575089516626) (lf 1056879) (lf 1056879))) (node (node (lf 2214830097) (lf 981891934036115520) (lf 1044943972181000240) (lf 2214830097)) (node (lf 963883583311200390) (lf 1080956277062631464) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15503777959) (lf 1004393986301149204) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 936823494652854280) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740061023700435124228) (lf 3359063) (lf 7748524300655548481548) (lf 9740061023700435124228)) (node (lf 12550758539) (lf 1116985074618007568) (lf 936857581392625734) (lf 12550758539)) (node (lf 16107839694) (lf 981884780768084022) (lf 16107839694) (lf 16107839694)) (node (lf 7852679219) (lf 1004423674323501094) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 13086818339) (lf 7674755343157132083220) (lf 14161240211)) (node (lf 31339772698647) (lf 6862945485923151052828) (lf 31339772698647) (lf 31339772698647)) (node (lf 2040021) (lf 954876377143345230) (lf 2040021) (lf 2040021)) (node (lf 136905775554793) (lf 134153237332024) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85835946946058649289785356) (lf 927848737299611694) (lf 115455969345572) (lf 85835946946058649289785356)) (node (lf 12953559197) (lf 9297942731852075089960) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 990866691188293640) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 127558314983528) (lf 2056383) (lf 2056383))) (node (node (lf 1315073083908046852) (lf 131954482479176) (lf 120953527566384) (lf 1315073083908046852)) (node (lf 7181295691) (lf 9297978763947629002798) (lf 7181295691) (lf 7181295691)) (node (lf 132506789388457) (lf 1004418175557320724) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227943) (lf 74774038904840) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3211577) (lf 8560226073697495678984) (lf 1138823)) (node (lf 127004935774343) (lf 981902379597906006) (lf 936857579513495608) (lf 127004935774343)) (node (lf 893021) (lf 95663954657326) (lf 893021) (lf 893021)) (node (lf 8389501035) (lf 105015977410596) (lf 8389501035) (lf 8389501035))) (node (node (lf 15944059559947) (lf 3228003) (lf 1044912086612508684) (lf 15944059559947)) (node (lf 96218744414351) (lf 100062001020944) (lf 8560280153176907939914) (lf 96218744414351)) (node (lf 133605092909203) (lf 963875879145504832) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250681428) (lf 108864469516336) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10537312389) (lf 131952334995472) (lf 1044926379994693668) (lf 10537312389)) (node (lf 1405189058262908968) (lf 9297942725255005323292) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1810525) (lf 1080983764853325914) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 1044943972181205062) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117288054694580748428) (lf 963877534855512118) (lf 9003001991155533185062) (lf 8117288054694580748428)) (node (lf 96718788228421268288241712) (lf 7896071247040891846696) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876069) (lf 105012756152332) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 7453151213295266594824) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 666609717912698892) (lf 2483200005)) (node (lf 57727649128487) (lf 138551552344160) (lf 1098993765584617528) (lf 57727649128487)) (node (lf 113813078204559) (lf 1080959575597514798) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 122610311200804) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 3178869) (lf 846758097833033748) (lf 13892968591)) (node (lf 62126769446929) (lf 1080969471201902608) (lf 1098993765584830546) (lf 62126769446929)) (node (lf 7852433429) (lf 9150548936441364922432) (lf 7852433429) (lf 7852433429)) (node (lf 9298276040563618513108) (lf 860290894866645042) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10134659209) (lf 981891931620196380) (lf 114354578456612) (lf 10134659209)) (node (lf 102816351084699) (lf 9298023790048298139676) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369941) (lf 860268901815189512) (lf 8389369941) (lf 8389369941)) (node (lf 139105067049149) (lf 1098989367538212938) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564833) (lf 1080966176089964602) (lf 114354578456624) (lf 1564833)) (node (lf 47834058006599) (lf 7896161319033439420456) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 1044940126306500620) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 1044909887320260616) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3244363) (lf 7453286323483111211020) (lf 11208351879)) (node (lf 15570641062) (lf 1134992876326060048) (lf 9002947960054632546364) (lf 15570641062)) (node (lf 53331750412305) (lf 9150449851752004452406) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991730552880) (lf 1004406082137194534) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3422740499) (lf 3441021) (lf 81371108671508) (lf 3422740499)) (node (lf 16443220147) (lf 1135023662652096528) (lf 16443220147) (lf 16443220147)) (node (lf 14430134471) (lf 1117009263874179144) (lf 14430134471) (lf 14430134471)) (node (lf 16577650871) (lf 122608834625592) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 107213658783784) (lf 936859778536783908) (lf 12550643867)) (node (lf 12953559227) (lf 9150666010240467468316) (lf 12953559227) (lf 12953559227)) (node (lf 794719) (lf 891787499385962504) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 1098993770618060882) (lf 1007711) (lf 1007711))) (node (node (lf 6509830161) (lf 1116998271643877440) (lf 990902974870536240) (lf 6509830161)) (node (lf 5436416071) (lf 9298239969427482083368) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738633) (lf 801722103908155412) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522845) (lf 74774038839304) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11342520453) (lf 3490135) (lf 7674755338759085572108) (lf 11342520453)) (node (lf 8633913991695749628042) (lf 864786790262095888) (lf 9002956972751445442630) (lf 8633913991695749628042)) (node (lf 16107839694) (lf 7822284280641524072506) (lf 16107839694) (lf 16107839694)) (node (lf 16846332147) (lf 91266713640998) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190509587) (lf 107213658325008) (lf 9002920916466635718676) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 7822176177757792567324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 1080977167783559246) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018101) (lf 945860937725395004) (lf 17249018101) (lf 17249018101))) (node (node (lf 85837127663781805736230924) (lf 95663954444323) (lf 134148204101668) (lf 85837127663781805736230924)) (node (lf 2072765) (lf 7822239234749645635624) (lf 2072765) (lf 2072765)) (node (lf 942187) (lf 74774039224328) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 134155384815724) (lf 1958111) (lf 1958111))) (node (node (lf 1315106069256880132) (lf 963883583041880142) (lf 8117459203021131530290) (lf 1315106069256880132)) (node (lf 129207314800843) (lf 7896044228741662457902) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150666052579048063144) (lf 1044916484390510612) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309867) (lf 7674692286165279014920) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3440955) (lf 945830695786921992) (lf 1204363)) (node (lf 6715398561535624495238) (lf 1080981571400237142) (lf 108858899480632) (lf 6715398561535624495238)) (node (lf 1695823) (lf 7822347324439237607470) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 122608834625572) (lf 1957999) (lf 1957999))) (node (node (lf 10537246853) (lf 3178857) (lf 846758097832935444) (lf 10537246853)) (node (lf 1071961176664260750) (lf 864793387331960848) (lf 9003056054142271029322) (lf 1071961176664260750)) (node (lf 8929206032956583854226) (lf 1116998268757803072) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712114419) (lf 114355585286192) (lf 16712114419) (lf 16712114419))) (node (node (lf 3691175943) (lf 138549404860432) (lf 108856349163556) (lf 3691175943)) (node (lf 33539064487963) (lf 7822239228152575868956) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555816989) (lf 1135039055815114848) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019261) (lf 1099000917913403462) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270359) (lf 1080963977066709046) (lf 909820588183715882) (lf 270359)) (node (lf 106115624304800) (lf 9150449844055423057960) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047258149) (lf 891817738975625228) (lf 7047258149) (lf 7047258149)) (node (lf 1157563659344281792) (lf 666607518889443336) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 909804095509135372) (lf 10000343173)) (node (lf 31339370061861) (lf 1135043458626453624) (lf 127550597431352) (lf 31339370061861)) (node (lf 8781650092566125297806) (lf 9298239972726016966702) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855513644349823500462) (lf 7248535588) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44533509398541) (lf 3252619) (lf 81371108605972) (lf 44533509398541)) (node (lf 11289668611578869858322) (lf 116553870278672) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 134705007206611) (lf 1135012667535917120) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147479) (lf 1004417078058942514) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319061) (lf 1135014318951071772) (lf 7248216100) (lf 1319061)) (node (lf 9224227824150620029082) (lf 1080949679992668188) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121531399715726983196) (lf 122604673597448) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139104664395965) (lf 990906273606893648) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564827) (lf 105557948629027) (lf 7248216112) (lf 1564827)) (node (lf 12027664488512367419398) (lf 9150539916047970631720) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16040927463) (lf 122604942622732) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 747672308692598792) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 909804095509299212) (lf 13356032135)) (node (lf 1400875) (lf 864783491727163408) (lf 1044938474891575356) (lf 1400875)) (node (lf 5436416017) (lf 1080963973643829302) (lf 5436416017) (lf 5436416017)) (node (lf 1153054011731804368) (lf 909818390569893926) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5570453523) (lf 3383707) (lf 7674692292762348781588) (lf 5570453523)) (node (lf 16376103090) (lf 131948912312336) (lf 16376103090) (lf 16376103090)) (node (lf 14430036119) (lf 119853210615880) (lf 14430036119) (lf 14430036119)) (node (lf 66528440295481) (lf 122609640030264) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550627467) (lf 1135014319756378152) (lf 111057922768932) (lf 12550627467)) (node (lf 12685107357) (lf 7084333443002902364200) (lf 12685107357) (lf 12685107357)) (node (lf 1827035) (lf 1004413776705437704) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 1044956066809110620) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1581217) (lf 116559171977288) (lf 990906273405468720) (lf 1581217)) (node (lf 57729259986953) (lf 819750794525327406) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 891794096455729172) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178789) (lf 9002812823478508863496) (lf 3178789) (lf 3178789)))) (node (node (node (lf 5033517067) (lf 3490139) (lf 909804097791148044) (lf 5033517067)) (node (lf 1392780) (lf 963865983540641808) (lf 1044943972449714246) (lf 1392780)) (node (lf 63227757764691) (lf 1080966172667084858) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880243) (lf 860285396771553322) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046450943836164) (lf 102265520603152) (lf 936830093601931284) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 9150341751067296202780) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 8855401042256591503444) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 1098983325056270396) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 1116988373152940067) (lf 1044926379994775590) (lf 103914386186381)) (node (lf 532543) (lf 7084387486198430908456) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 666609717040283660) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 7305541231908302716936) (lf 8658067577) (lf 8658067577))) (node (node (lf 30239724199943) (lf 1080977171206242382) (lf 909824988512075826) (lf 30239724199943)) (node (lf 1053955576127045770) (lf 9297996778346138517550) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1117024664621449384) (lf 1098983322371915796) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3506479) (lf 846751503984590856) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p37210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9c1e944e78ac2139a180c38b06010c161c5830486b30e241ac42d383da0b4a13bc1eb04ed0f561d383d487a30e9c1e843cd874e0f321e7c3a7079d0ffe1d483fe88030ea4200449f8756127a1cfc387073d14562af85148a23157c288450f8abe143a289c55f0a254b5e1d492d6a7ab0e9c9ea538d87564e321b9c1dd06e54c161c59304853f087c11285c9053d4fae01c83b2a7d31fd407f4877911e21da409c8c710254f9e3198660a7cb09a419d53e38d324f861d9883f11754f7e06993a4a7bb077c1d153db8f9222ea9ecc05727a6088a9ebc5cd0b8a1bf29eac05f0b9e0f529e9c0b3015e00a29e8c589003a088a9e7c38b0d9a04a418253cd8aae1e442b453c9868e4f229e5c70b0a8a1d1224ec3ab09394f26297939ea78f07441a393c5829605ca438c7890ab64f0423e887910f6237c46a888510e215a40cf84d2a787074c44881730faf20dc3eb539f83b24e7a9e0c1510e0a11f427a53bf8e1a0cf22b6c5570ad94ef62b084f0a77717142fd53b983ae4ec29dbc62f0c5a16529dac38b02520c029d9c1d30a5e4ec62ab87890ad24ebe37193ad9112231646388c4a757155c0e9852f0ad14ea65ca8b9708fa2e62840c40b083642029d3d10b095a4ad29d2c03901fa1fd63fa83b2893b1a1424e53a382aa02740ca53a18f2a1d0a700ce01095a3d6a8f5d0c1095a47aa24ec0f109394e7e2ab87910ad24cac1cd539d875218442ca433f87120cfa9cdc1b1037605129ccc60500fa15e4132889d0ff320a43fc53978372071c0a25395a70e4e4e0ed81bb03314e46073849ea71f014c112538d8abe158424c538b8b9a17243bd538984d20cf2160c1e705814e1e0ed8144a70b0abc60753838756039c24e53818e1a0cfa991c79526454dfe1d5849c914701cc45187b791061eda9bec129060d4dee1d385c307a14de60f485c504410e861c381df06da0e829bbc0a905290d061c48340a6eb0e24386834085430e341505373870e07741cf53718b3a17929b7c29d0c7718ec31b8594a6d74dac9b7840b21254dbe204936aa6db0f942ce83b2a6d741fc20b907a8183306c64f82ab159102f60608fc9017a4132060c0bf01823df296dc7810e5d20fe441883e912f035401b84af25fe1fee97c80fc8f93220c3e447f590821f2e41487ca8fdf105c20c8f8a8f7b173c96d46c38f2e1d1a015c46d03ae1e342ab8625070a02a418d88851116237c45887d90ff623743de88af26d20a5406480cb0caa195c12f85b9008e01f401586050b32099c3fb87f5110622fc3d688970fde002c2bc820b023a1b0c0d7875f028e1bfc1a053698c4a0e1415780a905250dce1b9879707454d9e3c28398a6cb155c3c6846d0ad5038604e80e100ae00a29b1c5a1005e4c229b0d3470f261dea9afc07f04c9201e4668806a6bb0aa41598a76a6b7168c2d392b0a6b303c425042f787060bda9abc7b310754ca61bf9328a6ab021c1fe535382b205541fe53518ac24b94014815303954d3e415934d91be1fea9a5c5570ad605c49a4c8870fa323543e853478e121c1c2ca5345a24645ec1178fce844707a41115343810e0ffa96dc1e925b54d068f1840b23a54cfe99f840d0816422299fd28b083641da99ec60d07fe0fec010870f0b29403680c840b20190e961c383a4a677069c06453398e1615143a353378c4a0aa432b443f8ac602dc21f5335810e1002999d01908363e0a998c41708324222997d08508364aaa996c55703b24ca42b5932b90662236447888ca65307641ce53278e0a0544194532587121c54991c62d0ef5067635387448337066c0d8819ca64312dc06980fe83eb167c0fa531f8b7a01341e1531d8fc21ece46787b2a63718cc3325319809201ca2a8c1670aa14c5e0f087df03e94c56386877aa6271e543a05311849207ca987c7a310714c3639184b50d354c2e0b380fea61307840fb48a5917e2292983c7250d354c1636b813506094c0e09e813703954c0625780d501fd4bfe2d481f6a5fb19b497dc0d509154be63f287c791521f1a377c6ef0dea1dea97bc6310cc94bd631982a0a5df1bcc37d877a8cd30ea497746638cc61d9433452ef8c2202441ff47eba5de1faa21fc63d087d4b061c6829e8e97158c31e844281c305e40c2809d0396038496047498e921d843a552c183d202840148179030a4b02979c129028921562b1843e9093220c4244843919a21523d1c7a310854bc642192ef919a227a3f9c8cd0fe521a609581ca8f571eac43448a18b6e0f023d3c7a7114120363d5880c908b1e9c42247ed8fda233c404429b871a0a6a976c8cd0fd5202e40588bf0fe94bae06692e991164b9e45887bca5cb04bc0998028a5c704c40968028a5c3049c092802887470e1c1d152df8e16056428852dd81520aac06552db80be08921acc35903ba0e8a3d8c81b11be23421cdc37f07351ebe31284610f1a156405481d70ad6221444587b10f5e21e43de88af09ee03242078654a5b3105c80a52d782aa056420052d5881a106c91352d38752103420d9250a5a307a400e8589044d07ce0f081f2a59f1da43b08157067d4b3696289d5120a0abc4b552c5a58a25f41558918a5970ab415b8a74a58f4b1c56692c999c6118c5634acd88b6117c2238acca58f1174230844b19914b1615682b711f14b0e02b92c180b6072a95fc2ad056e2a1a95ec1d90731) (ReplayFast.packedGroup 6 0x53160fc85d104b5530e3b78746a9270e24a4954c1807e4df401454bfa7c64fb2a5ec05d09be172c1e9541383b2504aa5dc163067d52e64398888a96f21ec44354b5873652ce0ba87d5106552c605580c8a8af515c1d9535f8c364d7aa57c795263552b6a398269074606c40da946ca9571db4a1a54a9a88a21bca53c8850ad952961349374a947097ca34c14b28d152860a98155005151a61a594688f9b4b9c3e6485b90f6216aa4fc5dd00da4fc2a4ec15726e9526e3b1876b0e8d526613b8282a86f1e141a49436a92f1b3c3bd549587da18ac21254938e220cfca48c67f0ef5523e0ee948d8f3a0e8aa45c7a70fc1522696b8442a8df055ca3754878c1e09daa42c71506814d7e054862526bd520e0a5834702e952061a68785073551fe42783e8a8fb073ca3a944186965102a3dd2e71116159aa3cc0a905560322a3bc8850acd51d629a87830ad551ce13487610eca0d040de9434a8e3222c45792e7110a4d3415a80a90c4a4cdc469823d019500ae157802aa8df09a4a36d4350eda0d02a35c14b28d31c0c195546783b21e442b648698ac221a2428c8511115519608581030051518e1298f82a8c321cc26a545f8146069c32c545d834e50daa2dc14b28b305d43e888870acd515e3f48840a8ab4ba42b65453a69a1eeaa28c1c30289513e38283ed09ed51361368612a8974b8c1835449815a109aa23c7170a2951161db94438d8a048426a5441829614d40e988870fa2026c0ba543f88da0adca09543d82520c12a1dc2ab015250daa1cc041014150de1cd9419019150d613492c091b71cc43eb88daa867054427b543184ee09faa17c25f04fd50b60298222a7cb4f942b5533ba67605d2a15c5c5044550a60ac8512a84f188c21254258b9e0f4a087c1db021e065aa11c1630e2e144a32cc32b04be4b02329c6590e9e194aa10c1d12835507ea0b941d906622342b6541b8f1e0e6aa0cc7bf1065505e3c8839aa82b4d240ba47ff911a1ffaa09c79107365046995856aa81f16b42fd540d915e195aa05c175269215aaa04c70b0a25501e3119405876e109aa01c3b707d150069be8078a7ff028c06553fd829a1c0423e84f4a7f72234459535da6ba032a9fcc63325814fde31e92c0a7eb18ac14a53f3812a09fa9f8c0cb26ba195a3e9c175019a4b9c3e953ef8f5620f29f2c73127c722e444353d9a6ca4f0697480caa73320cc44693cca71320fc3ec47f98ff21f6a9bec04f00a2072a9bbc00b0fb14dbe0ef83a4a6db03d40a252eb88da4bac9b25367835e226a9afc0c90caa4d763e088b4a697169c9f1533d8c62199a998c7830a6a4fb2997c6330539208e4118890a65b1cbc2d0873080570e2401540e18082038298bc5a7262d4c8e0f293988f5f146c3d7429f83d20a7a438c6bf10e14c861c5937ca61b0e349b752ff83a64d2a96ec1e927b115a63c48568a57b168498648e98b524c1a473c37f26592396998932e91c70e249f248e18ab24f0246fc03126d92356384932291a70e149bb48cf871a4e22466c2b526b9231e1bf9366912f078444b48bf8c0e4d7a458c03725fd07d60f081f4911f0ea499e488380724c820cec79303390afe0f382be83df07840f7439d86fe0e72149c3850525098e0f2826284cf0794133426583ca099243fc1d525b915ae2ab856a85f30e0c17c420b83c6082a103c1e3040d08260f18208840b078c1024295870a0a52148c38505210bee1c182fa85eb0e0c17a432787020c9a0f8c1e103e10b0e0f382c2906f0dfc95e439986fe0e621cbc37f072d13de2ac84f6884b15742124835906e20d2411c8371045200641b88008f8320dc3e041af911e06ba3eac88f0fa9218644788609053223c43f47bf911e1efa413c829104d1fa641487e88f7320a43dc41239106048a005c883001521ae441886a915f22c4457485f9162217a428c8b110a121ce4638872909f231c42748b991aa234a43dc8d510f5207646a881c912b237c44a47ad91be1eb243cc8df10f121be46f886e90b3237c42c481b91be206a408c8df102122a645488b8904b22a441248199152206242bc8bf10ad201645f8804902f233c40b4803919e200a3eec8cd0fb91e8646687a090c72334431475f91ca1d7a46ec8e90ebd2276470875e9137239c3af489991c61d7a44ac8dd0ebd15e644c8578912722542bc47dd912615e23edc89d0af11f6644d8578835f1f740d747cd8fb606ba3d6c7d9035d048e3e6812280171eb400547a98f52002a3d2c7a500151e863d0800a83ef07842d081f6865b0e04196432587020c92194c38106510cae1c0832a89eb156427a44d18ab61342269c55b09a513562ad84d48847157421144278aba109a9f6c5570ad115962ab85648acf155c2b353cd83b24f329dfc389277d4e3e0f4938ea73b07ac9ce538187124e029c8c3ab27214d960eb9364a6531e44994535387524d4a9aac3a926a94d663429358a66b0ea499a532787024c9a9a1c3a926854bd61c692f4a5bf151496f429d871a0a72151c38d0545110e2b184428a1b157c28644038752100a1fec3a907f90fee1d483fa887b158c21e443b8ac610ea220c56308810c0e1c58302860f0e2c183430987160c2224cc3ab09310d0e1c48342867b0e2419e433b87120cea112c1e9044908860f48220844f07a411344a18756128224dc3ab0935087e0f4821e87a7)) (q (ReplayFast.packedGroup 6 0x1f9a55ecabd159a33242268ac49c930e2c1c68e038b9e017c1134dcb806e55aa6c4c38b071a0fec1fe8585002e089a6a0c01701411a5634a8e6b082e39d2405c7e926111a5634a8e61082639d234ad5851b96380c2d5803b26121f9c41f86951cb2202c72683b29017202c73895851b961a54abd8d412b0a372c4058e710d2a131c6c48e489c9b0f6cabc4e49838a1dd473384e7095613c437c8e789b1356146e584c72722563c27c8e5c9a8356146e584c70ede1dd46a086872b1e397427c959a9a8307143ba86790df2139c2784695ab0a372c6a084c11c0600ec2d593090fca22a49c184d70cd619e42788e790db6043434a4d41901639c43b781bf1b124dec2148e5d0a2a35026c4d5851b96202c73885c31cce380c01d85ab26121f7c431876f037e005c72485152b3236242558e7905b609f2724cd411cba10a41fe4d8987120e2c21483d1079a005c00c84cf07fa0ffc279858d090e0b4c06f8e4c9a8356146e584c70a96063c6c4480bab0a372c4058e030ede06fc2cf8d411cce131c01d93090fbe1f9c3f08807107e1e9cacb84ab1cf20b6c16c8e511caa393412380df0ce60b0c160831d061a3924ab28e592b321454acdc10d0a9556662148668ab2f56146e588df2af13506701859f2b0a372c01d93090fbe1e8c26080e71a82563c72e84f92722126c2c684cf09ae0fec72c841f2b2316dc1de4d41ab0a372c1ec83e51cb235049c185872b2d563e2058e749b1310346c45585ab22561425b8e78ab1313e499a5585ab2256142598e6aab0b5624ac28e03006e563c3f387c901f2059c35895910946154aacbc3d91cb2565626b959380aa0f4aac4ce512b1e1f843d39591094603d470185ab095a399c33c957505ba1cfcac486b71ce21b6c12395651cb2135c9bf801907a616c41d685e4ab23561470180370ff6563e70180370b564c22725c7fb2611202e4058e711c061de43b483871ca2091c73a86611c96095c3258b9cab0f13e42a446958d2a560e38d8552aaff07140db81449017380c40585a51ce9202e701880b006e4c243f387e5104a55fc73c95872b06563cac8835306ee3952ac8c4a302ce564472a816d1cd639d420584ad1cba399c27c854aab231cfc29c8e6aab071f24ac155878e36561cac7c80b2afe562473c558d8df2562e33c86b6ab13128c2d686f90d6e19e42568e66ab0f380c405803726121f9c3e4958501f9560eac1958581aa034c73395751c9955fe701880b006e4c243f387c92afe393406984b72b07380cac0c03701f955fe701880b2aea225c733557587120e2cab6c0f10d0a0b4a405cdcb2aea55b46c4804106ea39d40508087101555b66e58095028255b2abec095285d55b67258e5104aa55b2abdc3890716039416986851cce0b642558e78aaf305046a05577914a1872abace7507120e34142827d010a09dc308880b88163972000c0010006099c40582c2aae7200446e55718582203c3e480fcaadf03f49ed8698aadb36241c38d410176092c52f556b81fa4be40fa5569806e559e07e92f903e555961ec85b726e1558e0a08254a707135c9c1556189ae557e2e183d2aabb19cc06f8488aab74c2434c955991521f92aabc679272155561c5838d2aa7014c10f555187021c0c44a554f83d607a414e4497892e139aaa6c9ab13f21c140a8832caa971e749b755498f3217cc33054918d065242aa3cc53189611a454655458e061cc2aa1c2cf01e619e417154d180524f4ca6841ef806e07ba3d7c2af0f5d550604d81cf02e954fe96082a104da08442ca553d8d7e1b8aa9dc62508d60abc32b54eb8ec61dc4330487583ae02aca75856c90df02ac43a886f10be2214213874f2a4d54e60ef839eaa6f00bc12285a92a6b01cc98e81f2aa67058c38b8510a7c71e0c9f15419a8320e72a98c14b2a5f1c0c194537586ca4dd2a96c51b07da1124943552b8f22549a1b7c36f074554a60eb84572961549e0eb84690ad95496362812105f1548e29a817491b714f446d552187b6473aa8fc8af0ebd5476122912891b70d2c46d551baa36547489e82412379547612782492235546e7e48fed04863ea2a8cd2e300520b1c182551783a6053428f9415a82a4fb2a8ac13509cd544e35f86e6a5334dac206841b2531544607780eb03952d4629885330a362d42a87c1190329543629885330a562d2aa85c765074954260ab835f0329541e1c48157039554160ab8340aa0718f405b8440a9bb0484a6e482d903a20b2a80d34f052552761b3949ca9ff32f464f844f194d505e0ec9416a6bf1c14a194abd8892118c22d8abc8bff073c3c0809b26bd17f62fe857b0bfd4cee0e787bf0faa4ceaa7ec09b039e118ca3a94fba5d20322a52c157294953e60598219054153de083811300511f363e680c8a8ab075ca2a80caa9eb011c10554e18c7a5382a79c29b03860c22a78d471005553bea698172a9db14c429e8b52a9d71094a74c85f11154f8e9f693e30e5d539e05580a918454f963c193e4a9cb4f4c15054e387560ea428754e1816e0a82a6fc1570331537636282f6a8c3518442e54db82421b149b354d982ba072aa6bc51329ab06f442a54d38faa208246dc14b0e06236c0ba54d184d64b02a67c38110361eb4194811b057a0c12a66c1bd0a25532e106829d05361dc4a64c1c3060d52b61ab94aca98f09a49fbc0b727ed) (q (ReplayFast.packedGroup 6 0x1c61d9935700e135862d3803b03e61f9c3db93171a6135562d38689094612ac7698d5503224e2401d81f30fce1edc7848d611acd3c2616f95751b563a8478480bb07b601c298bd31700e54e267168d61aaea0b7a6aacd551b06106c71e4d558b4e00ec0f987e70f6e3554a9b8d319a62106c6ba4d5583921de498b8d551ace0f5c6b084710a9613e4221531780de0f6c74b80bb1b3d3b4e25584a30d12063c2a9837705be55d47168d671ae23c2230bc38b071a17141138017001a4de411482531c9238446a88ed30b5600ec1ed81f30fce1edc30b80a107160e349bc82531aa2384401d82291c923b4c1ed85ab03e61f9c3db86171ed6063c77084171dd13dae1c5838d26f2094cabf46179da63a446cb80490c2d0fbe1f7859d0b5638e21f7c3ef0d293d060248f1d87b601ca78ac0d501f93a0e1c4838b1ceb03941694e67856e0abc6024c69861631a26dbc2db1c85362627c84989ae30f6ca9b4d5b896e4f7a346c03b0d1a07ca6a3cd7b0dc23542449c037048a54d230bc0bb00e1185633c80e709864dfa2f0d48b0bc10fbe7338e490c2e19bc73a83ef1c363c6430a82492b4918567248f190816224c6ad86052b0a3a0a1f7ce750c2a38f401d83ef1aea55541148ee903e61b84346c7e10f4e55921f7c03b07b216dc33781e700920924ac7959b0f461f741d983c1096212ac20f83ef1ec23d4c79884f91b11185673a83d90c2a1a243bc87690eea19847048e110dfa192c3708ce88c2b19bc1c4838b071a18541148249043e0884aaa8893002e161430282771a8d185e7338e490c2e3c5471c8f6b1d9200ecaba868d1e9e08a433684ab03e61f9c3f2883f11520ecc20d88e907b6105c2058db71df635c47ae8f2b007a021c72ec1930141185e7248e5d1c363ae478c81e1007655d43468f09045219b425581f30fbe1f9c3f2883f1152237c34d95a70c2e1f7272ec3d92b5a55d434682291cba38f47a9803b095639aea2b81f29cbb1a34114957507b216dc1c4838b071a1854716866d0956397411385850b0e0b4c00f80e504ee3714703803903ca18149c483b29cbb0f641c4838b071a011400b801900a60b4c69d858d11be09dc41c8e0703ca39aa346c38907160e3410f82210032397230ac03b03c20f642db81f3262e1f9c3f0883f0f4e0eccab285e30d1a18543ee4e679c920e241c5838d1cce3d04ad495ad2b3e006402982d30b0e19ec1108f1d1af6390c114956aab3f56b41c4838b071a089c2c382d301ca087c11495751c9256c4acf8e1b1e1256bc6ee55b19c7a3d4c6fc95af807607d42569456ab3f0e241c5838d044e161c16980e5003e16c42c2821f045255d4acf8e2d1b8a12b401c83b310761e9c2f1864b1c11567e0f0803b03ea1f7c3f387e12b2e1e8c41f87a708160ecc2f18d5b0c2a0ffcacf87dd083e11fc1de55ad9c920e2c1c68eb91c1a3b3401d95ad043e08a40fa82290b6e1f843d385e30c963a3aad6c03b00a6352c1248e78ab5709dc13e55a99c920f641f28e1b1d723c7478c840b05ae356cabcd58504f93d061c4838b1c723dc4764803b2aea19ec16982d91e9e033c6fa84ad1c95399e7338e749e03021413b4e9b832609f273acf6b0ef21da4330841308f23d02733ce752af239241c5838d0076399c6ba8f731e32555402983d90452089c2bd85850b0e07d43f387e1107e1e9c1d9956509461b6c35b8f011d361cfc13e4f0187120e3413b8377010a0a1274dc76f0ed20ddc3a34e678076569c724840b1ab6561474d86051a8e555473e864b1d060f641148e6726113a6e2058d5b112619ac33995a89ab700ecad38e491ab63c04aaa83d904523a6aad4c38b071a567c114821f0442555400b85851ace100427c84171ad9567e01d8e4907160e34ad48d551ace0f640f987e7107e0ecc20b841b094635b4acf8d30ab5300ecad38e4907160e3402982270af616140f987e30fc222943d395a90c963a8420b841b1d4e56246c855a98bc6178430e83d90db61c6c78e8f0909761ada449c40b0076569c0f388930fb621143f495a9045207d2ad4ce4907160e3410f82212aaa011400b85851aaa356c1ff83d9083e2282ad3ce4907160e342d885b7044e014c6aa55799cea39241c5838d1a76386c7218e3d07b2555402985b704523824113864b0b0e178c44f95792b43102c710557983ce561470386052b421f7273ac1e71c920e241c5838d1cea08a4124821f0442386c7218e3d008a005c2c285870b620f9413b8e070c0a102c71083ff083e228442295a1112539d672495791cea386c78c95a587ca00ec72481f30fce1f843db87a72b4a192c74b55a587160e342f185b1044e01140394e75aad638f42058e210b6e079cac28e070c0a39d43ec866b2b4319ccad08e2cab4721043dc8072ab430e2c1c68417083638cc6c184bf2b3f13e4043849f08020064acec585044d39d601883df009239d2acbc0312b2d566e017931cab2f0f7c0248e58ab1f00bc3ef81f4ab0b0e241c6957b8c22024413b4e9b83e61f8474d87a70c96178aabccf1d1c8655ae01d8e7987ca39e298ec8410fd207d273cc0492a6939d63db80729ce300bc0fa4e6b8b6e1e8c3ee88a10c0e181420f83ff1e61399ea4585e29cc316141ff4e5d8b0e0b4a3d7c1510e0a1eba72cd31d00e539563c8851b11cd394642287a49c9b034cab54acd90d6) (ReplayFast.packedGroup 6 0x71601c80d307de0bac3399570836f55d41a98e2d038a390c16c82d71b8a384470b84ad0fee381c0db8e0907de0e241c6838705120e445f88c05160e0d2c3598c10836f385c3fb8e07036e06fc0cc8e1107de0e341c38e0905120e442628c04838b0d4c0e28e070fef56143fb41c586a6071471e48bb90da1a4e3e580fc838b0d4caba8e2d0cda34dc6c181c51d0637141c4838b05a60044067801f00321a4c6b392bd1c2e397471948a78f8e03f23fbce21081638f2349c4ab0cda0fbc0f188b711521fcc43184890916133c2798693266a388475988be8d270fbc0f186010b0a15e41e985bd1c35071671e858d1a8e381caba8e2d095619b41f78605038a00246988dc505aa385c392869b116e1fcc7598264838b16346a38e070c0a15fc2c395751c5a12ac33681c51b8a0b5470b87251de21a4a0e2c58d2aea38b4255866d0fee22ec0e2869a8fef19b478c41c581ea16346a38e072aea38b41f781c5036e1c943918e171c66064c70482890fee028401e81448fef351c70386050cda01ec1328f190fed1a4e1f781e3114e22ec3ec861d0d2616e432086db0bea38e278cc4ad1de321ac24584f308164cd47104eb3851238226bdd2ed041134de1a986178b4638f21a9c5ab2aea0fbc69b861700760d4c6d58d7d01aa12b46bd8d9686a70d4c7598ef09df708ac7544ef1aaea3d3c25680d500760fbc6bd8ee49d673bec36d8eb31aa255d477f8ef09d6700ecaba8389071612dc75981f30fce1f943e488a90d3219ac16980cf261637d2759c03b07de078c1158eb311613c5601d8d5103e53bfe25686f91ead3beeaba8efb094612b425984b71eae3d2c2d6867b0d6e1cfc7a9840b2af23c8a77dcefb0d123bfc787c37505cd3bfeaba83ef03f20e241c58df505a6161c2bf85fb04aa00f40508087112e3c8c2058f529df73544778c03b1de2559a6fac011003e02826a8cd5107dd37ae3e387e526110d4e6fa8dd91bd60b9c1f7822d007607cc3f2882507120e2c33d82d30022007c37c8ddb1ba60e442d680a1036e06fc0b3819906a6131438d86b69bd755d416b83ef045a37ac01d8dff095619b40f987df0fca1f8c3f992ed1152201434c869b1ba60fbc11683ef04f237446fc82890c0a186c15c8265061a081600282049de3033c9ef4eb39d4212bc06a87fa9af708b4ab34d67895e19b498348bd85ae09f230bcd3707de00ec30b88bd0fd207cc6a8c22b045a3a4230bc1410c2d351e1c4838d1e01185e01d82d51d0619ac16c95751aa207cc6b387e51032185c6a38d7b09563bdc18c83911d4135ee01d8d5103e61f9440c8eff06320e447594d479aa20fbc0fc86991dfe09541c38f731d66105c1c88f67098e2e5230bce830cd60af430b8d470d3135461f7822d045e35426b3c6db05aa3a0c2bf866b0b0e0b64aba8d6707de07e41c48f4f1ee23bec12c84ab0d3635ec08a83491709359e1f781f91acd35ee1c381151729359e12a85fa9a8f55d415e861709563b7269bd57507de08c401d8d3705b23a0c33581f50fce1f943db88a90282351c02383e500e5351e6b38d7b1a8e12ac34c4ddd8dc21a6269bc3ef0ba255d40fc8389071637746f58d7d1de212ac6ff867b05a6004400c8f0f1d2e34da787c1c5036e018c0a24ef180760fbc1188ef11a6e4c7446f4ef187de17440fc8389071600f47788dff0cf60b4c00c8e969de355d46f5866d00760fbc11881f50fca22a434c86e11bb1377601d83ef046255d41c4838b03ea1f9c3f287c91152377425b8f1501fa3b7406786e105a619ac34c4ddd80760fbc11881f52aea37749ab801100323b747788d67008e0f944494ef18ba20fbc0fc8e9784ae01e26eec7e70f92035425680fc87bb16dc1ee8d8d8c9e178a6a4cd8d2b0a3692413c5b70bc51a5633c937e8c2f3bbc16c8eb487df1a541c5838d07de4de41298617104e3dac6a4803b006234ea6a4c38b071a17141138017001a4de41298e491a92386c69d8e4307b60b6c70b8ddd0142063c71984171c79377670483911a760e1c9c48aaa9a9316ac1c5838d0b8a089c02293790452094c72481f30fce1edc6ee8e971e3a35226eec5ab07160e349bc822903e61f9441287e70f6e0e2c1c685c5044e005c022800d26f208a4724958d262e3774039818f02ce06341ed8f0f1de20e441a987291e3156361c5838d0b8a089c00b800d26f2094c6bd82db021a028414255658b1a09daaaac6f90be94f7e06a935787120e2caba82d30cf63d5a784c2dd05c616b439f958c9bbb028498b4d3181a6035470695751c59209e1c5838d0b8a089c00b8045001a4de411482531c92209c2d38d311c3634ec6e283db006212dc6bad3191ae34d5c1d94d618db61a62698c5a7007607cc3f387b70f92358469b84b7020234c46b6c16701413586039931707b602846ee8167096e0402413c8270c2d35560c780a0904f0e2c1c685c5044e005c022800d26f208a41298e491aaa209c2588e331ada35c478748278b4e35840188d75076601c442087e9104e3c240f993899c1202ec6c14f098142059c0c681f31c2e382471983910e4e0d4a6bac3db1e1e105c78c4d619ada105c6ba4d558d120e2c1c685c5044e01149bc822904a639243b787691aaa35840c784c70aa60ddc3a14ed383e61f9c3db806e80e300c40384d618b4e358470d8e091a76360c01883db0176)))) (q (q (ReplayFast.packedGroup 6 0x5642a94d478a92154c621c1590a29207e1248e70901f1b6c27848098b6e0f7c02483c08ff71c343a145e58b6e0f7c2f247f783c221b43f488b08f9b1dac3b187a18d621d0a390c6d72a290df62be857b08520f4418ac01707fd0986137815f0675081606f82c304c24c2203dc22b03e5012e00081b700960814172837d0b5600ec251807b1bb61fdc06987df0fce218c3e480ff094612ec2628ef70e423be203dc03b0b564c243f387c90fbe1fa41be807b098a0c5203dc6b3100e128c1c6838701a603fc0b684c509763d2c33982c305820c741a583471d0e01ec608437d8b5600ec6ea8eb726121f9c3e487fb02da2022102c04b000206dc17185ab00760df413c87a11baa08146e847a18f9a1e8476684171013131476247fb894603fc06a84bb1d811f362d58f148f43034c01d84a30ff51c86293880886fb0fbc6c98d7d1b2e034c175822d03e61f7c40382c10ce612ec6d54315901e37c215fc5a90cde07cc146c2c104c3201c3ef404b8f9a00040db8315009635f2103c01f04ed012e0db8d930f42034c69285ab0076081c6cb83ef03c60e241be838b071a0e1c175822d188e2f8c62781f306420a24146826106ea0ddc3f3800b163e31ac02581d129021eb4415420781a616ac01d84ad096612dc6d58db11b8219e46cb83ef05d608b40f987df25da201c42182c1057e15dc2ba820704160984022804d1b3e135c1e78499083e13cc27c83f51b490c561f781f90ef21da41c682790e420c546ea8e7f095a12cc7608ec51d6a3c247668e8f045a3b243308c42862b1c8418a84b3101f105c6fc43158e42203c18a8205095a12dc40f8f671eba3d2c2d686790df22c661bb86b6903f203c2d5803b1aa207cc3ef880705c612b41f781f907160e3439f881f05122c64772825705d62d6a58cc4b7095a034c1f785ad1e123bfc76e86b705d619ac160481f9d523c2475042058b5600ec1f793091bb237e46e987df05d608b430282890fe64bb41028264862b207c1f785b9046216ac01d8dd905d607cc3ef92ed062a081a40fc3ef046216ac01d80d3096607cc3ef92ed103e064c1f785b91dc20bac58c8206903f0fbc11885ab007607cc3ef880725da207a69dc1d12969207e1f785b90ba20d143bc87690cc2207c3bc87690ba219841f781f9071a3ba47488c4384ae0a243258b6a903f0fbc0fc838b070e0bac12b82bf040e2dcc5768b7b06420a240e8878f2969203e13c83ef03f21de43b4838b1ba212b42598e851d0e3c247408e891d1639f4330825705d608b43258b7a8e4309e401d83ef188639fc6e88d3b04f239fc06985ab00760d141f793091d161f7c3f387e5100e1f2445480ff082e3a1c390880f1d191c8633782c105861a6c34c82eb05e651ac39086eb118a207a621cc4305c534ee1188e4c9a6f00ec7254d2781a61fea621cc431d9a0fbc1c5838d1d5a0a245f182eb1dd1202606f8808989316ac01d93089887105c40783ef07160e347628ee105d62f8c58cc2891d4d203e0c9873f0aa52026339848a8fef0fbc0f9822b1d291e866a481ff881636ea03dc3ef03c60e241c6820103fe1f6c3d0860100f609da3e6c1b705b91f1617583168c2f097c13e43538cc211e218ac2891ba507f63c586e7073a071641a88ca81af1e2c1ce4001836e38446c180d70002071471684ad095636dc6e241c58002128c70683ef05d607e41c5838d038a37142598e331e1238e413c8352838b0fbc0fc838b071a09e47038e0904660a240a0825516b500060008e0d07de0bac1c4838b070e385c16e81fd1c5a0eac0738315038a381a18ac04107de07e41c5838703d602140148e0904660e445b9807504a907f61f782eb0ce6037c1608809102e382411983910629000636d86171c1a0fbc17580011c861a4416f81411a7608e41bb83ef03f20e2c12a8b7c800338f425187c51c5a19cc06f84a5058238cc407880d031e1edc00082db1c2e07f418e8e071a8e080e2be858d0d6d07f61c4838b070e310c624834d163100062d183ef03c60e241c5838d0e7e385c3e68e070c0a0c742bc8bdb0002080c0fe8141075a01cc69d47cdab0a56823e2ce3d09461dbc3b481bf01ce19e424f87c51c66144cac28e070f9a0b6c3a347cd87120e2c16d8e170e520c7462447c58cf2039c24f8e3d09f2568230bc4a31b8a12b425b84b31c5a390c71986170e7e0b7230bc6791c1a0fbc17581f907160e3435b8f090afa38e46a383538476381c704825705122d6a0e2ce09063a0e4462140d78c2e035a06dc0d3007255c206bce0d038a37141f782eb1a4e0d4c001800701b6035c06f8e2d0f8a12f41be838b071a0e1c5f18c4f152602a415581d50f991f161f781411a7608e41f195a307650d4e1a98dc507de0bac1c4838b071a0e1c3fb8e2d0ce60b0440388b7022a2f8c5498c4f188e1f1405482ab03aa390ca1b869a8f8b0e241c583870f891fde1f782eb07120e2c1c683870fee390c33782c1100e22dc34d84bd17c62a4c6278c4701520aac0ea94368fef0e241c5838709861f166278c4705b6043470b8347163d071670681c51c5a034c3fb87c51c4e4e941f083d71c72386c698c5c32b291f161f782eb1c1208cc0e28e2d0072034c1c5844501fa1f0c3e292ed100e205c1608317062615d4337878b07220e4c1038e43287612ec54947f781ea55fa1a9c4131c79) (q (ReplayFast.packedGroup 6 0x544a1eec66f05810a361ec93ea83cf218c244416b81aa55a20b4c8a70f6903fe0f3857901fe091c1ee40ff81fe0a340f383f30b3a05a4725816b1b0e55ac1f3416987e60f642ce8403007203541d988410f961fa40f9816882d7174472d40ff83ce17440b5876707ce396c0b5828d03ce0fcc1ec859d080600e406a83b310821f2c3f481f301fd1d9e1f9859d0062392c73c8d8687cf392c69a416b8af2091c1f340ff81fe157c0b38e431b0e05ac71b41699b0e05a470c457983ce392c6cd43e783ce0f767258d8682d305a407f428d83ce3b247258dae83cf0fcc76481e7051a100c01c85791d4a0f642ce83b310761e9c1f38563049a178c1ee864108de3cf22bcc1e71d923b7a146c59d0ba2101c73f8e311dbe00ec12381f32b2e35aa0f3c1e707e60f642ce828d045215e42018039076621043f481f31c8115e61ec859d0ba2101c720803b03e61f9c3db8141263235e2146c1e707e616743b385610372157c2e88579080e132416d82d91c823bb41d18ecf0076091c9d4867301be07cc346830d051915e60f383f307b216742018039076621043f48e4103e6090c75843c38f12545a0f3c1e70786091c1268e0a87873a4c1218e1483cf0fcc1ec859d07ce17440f383c3080e00e41d9884110761fa43d385e30c9607cc70543c387b21674707857900620f0a2bcc3d90b3a0ecc42087b902824c6469f41e787e61744201840703ce00c401d83c3828234fa0f3c4a5094616741f38579101a1e8c1e187dd03c2079c6f243c387b20f9c23f86730786012416c81411a9d20362af87df03e6356471b45798b3a18043018ee51c4a07ccacb8d5e8adf09a49ba44038946100c6ed856f0b3e0fcc2b084ad1dbe091c40644038ade167c0f084a301ea0fcc1f385610abe158c25b8e011cf60eac9ac849b271a3b44067801f0032161c335858d08063ce42bc82c105d20894114880d901e1a322bcc80d0af2180c7bb456f8ade12dc723456f895a128c6ed8e30894321243f34483805a4c621f9c3f30ac2158c70243f389060fcc2e88e7c8907387c6a2802f0b3e4c442518e1f1a8a1f9c41f88de87e715bc6e78e1f1a8a09242cf83e70ba2128472584071bb2362c6a2802f03c21d9c2b081b90abe158c2648e53074a09745ca8bb917662edc0f982db09061f7c6fe87dd072218041f98ee51d3912862b78dcf095a387c6a282490942372a2b7c56f1d923a322b7c5610abe0eac9ac856f1cde12dc70f8d45049200bc7264e6f8ba239fc2034dd98ba2392c6c584070ac2157c2b184a31bb2373c73793d5094a35647894e6f8ba2101c2518dd91b9e392c6c5855f094a356473744a181aa034c2508dcf0d0a15ba6fec5610ac637f274cd2f92b01224e124859f1b96001c4494e1f9ce2387c7838e6b8ac611c270fce711c3e39c474c864f088a0f9c2cf824303e21f843d38d650bc539a63f387c901f112862b0855f019e03542508dce9cb705042034699895e1a622b7c5610ac615ba72bc0d5095e03f2727d55903e537f677993d51cad35660c7854a8adf3aec9ea8e4e87cf15bc6ac83e69b9f15842b18e6927aa3c321f3cdcf07ce174416c84069b9f17446e78407022a39f26e7c56f1ab303d49cb45d5848e07ca2b7c3e71c4e16dc7388f0d0282373c2568e5b01aa15bc07e87c70fca20f41d985d503e637f21f3c3e71b9e356472dc0371bf935661f38dcf038e1dcc18285b70b7216c43b385d1272e39c472d8ebb271e08a46fe8e4d09464ef437e8ddb095a3c321f3c1c70ee60c142dc85b71ca615bc2d885d11bfa091c0a08d45005e07cc3f387b71ab2396c75483e71cd53aa6039804504ba08926acc5610ac60f326a2c5610ac635649ea8d449cd73a147834e538ac2158c76b93d51ca5362e2b085631b15383e01d8e6a9bfb15842b18ea89bcb0b647074d8d808e54d2203c4071bf936062cf82431b19101e7258d810abe158c6f284071d0a37a2772c55f0ac6021c2014de5a6aa379276ec4c70a953b360eb92ea9d9312ec6ed4ec1897e376a75bc66d0d31392e75b8e4b27e53ade20d840d1e693ad60c8854a9abf05046af4eb38b72011c11e82089acb0f941ec83e11e0e39c46b24ea98b7216dc702ce0527aa387a6f0c1d90f224e641ce4dcf8ac2158c2dc85b71b9e4f546f04ea188ae02aca2a4e8d8ac2158c73d93d51e3d39f63b387731cf935ae0a08d6a8cab4fec32a4e8b848e07d2744c55f0ac64d5244cc6e3118a22621e0c04d0b7a0f02742c7770ece158c330846e9d074eb43754e3d82ce38f2740c66f0d3536e66dc8f2f08163dba73fc4bd1bb139f637e93bc9ce315842b18dd49c97157c2b180910c22100a721c73f0a9d38f638d854e9c670de43a14e2d918a1baa713c5610abe368a710d3db0d35386e08c81989c2f0c1418382c9042a1652706c0ad0c5654026dcc55f0ac64d546dc841b1edd381e9fd86569bf350344184df1851208226ecc5610abe37626edc67927193766073849a9b470eac9ac4d8b9b464f546c54dd580aa0f3a6e9c53d08ca026c0e78781069a0adca2e94b49ba31c5c0b183409b8b07a412b4dc180be50926ddc5570a5a1a442b48db7a75a1b9a6d8c361270136ae3ca93149b3f0134104480b901621b2338c6710ce60ca26cbc70b0a19364e30884009b070dec1424d7d8c8211e26a8c27f050a0d7413b4d498a92) (ReplayFast.packedGroup 6 0xedc9ac84d4abab4e2c11355d38a5e3beaad9d2e12b6600a2ae8c49309cd54fe0a181ca8ddb29dc6018bdd0dda54fc60546ed8dda301aae7c1db021a4e540cc807700ea054c0aa802903da0b72ae6c11509e136c61628db12b9706ec18255c98c124d0aa4ad49513a5571e0de8342ab8b11242b347b18f625512a05c5332815509629a94251d19570e381870118f252ec65c55c18a664bfaadfc35f1d9f0b3476755bda8ea1afc74154f383d607a40f694f2ab771dc43679305026a366cab584e69f833f041209114ab6f113c1db95b70ad956e62df85f8ab6f53a4a2455b5815a113c9ef55b3820a0512ad8c5d11dc956be0eb84570ad956b60e8834d118e0714abb487b8aba39bc382887aab53112473d54bb859a52eaad3c305060604c411155a5844e0952ad0c22704b5567e09584f0ab37055c1af9597858a0cfaac7c1e903da0c0a719c76d0eca38ca468d5510e060d2c468872e90f721ec44e558d8a7653be726834b029653baabcc5bf0be92ede31c8bb6a94f02ac1db886f084e135442c874d294d55de3bf86910dcd55d622993de9dff048477f557182ae36c23f6c5d91dc90b0e3f682c2aad707b41d586850b29559e1648304aab30b24a1e46ed81564f7a374c6ed0e9a1ba270fce1f0496546aa52d4a51821555e0ac849ea9a31e0ca68553f9806113c600553182b2065aa91c3490e065476348872eaa2b51e4331550183a62922a6cc76526dd5346298856490b739bc42d8e7aa97f14540dd84e6a96b02b49efc12127bd5296607869118095256224845b1925520e3818326a90352fcaa253df876e1b149ef547fa4560f6490b547ba8f6459c1159192a8f7090c11b9114a8531514a1454798c6211c2a3ac7890ad951bea3d80c4a8d70b1452e5461858a4c12a2ec52f0acd5156289944f8a2a12e42a9543f86d6523aa1dc53301364212a1bc12109a54f0e9e1856aa84b4d249f654118f122f52a06c2d305c5501e84386e121154ff67c183e5210d4d5e23393568fe31fc46cf53f38f0614b49f653dfa8c2109a9edcd5922cd4eb629a834d1df53b961868ee4a753083412b5017858a36c23d9d017049e090c7d847a58f661e929ccc2bd1c09405e8b38241202d4e5e3c89411106d4e261db86bf09a94e0e3c6856ca6eb1e342b253598356109a9abc5d90ca14c7e2278ef6a5d74bac80c531d866e072a328c78d0ca215b298bd2d520ce102c82f53158b7a0f12988c16302b6127a985c89f25da367a983c135060d35ee6bd87dea4ff11a43c492dea05340a41ed927ea5f355dc3f152eb87b649ba96fc1d70ada4af697480c49b3f16f46cf526d8b5a0b9a8d2cfe707b6485a7e2d1a507b63f1284bd29d081a425a401c8030fc207ca8a5c1d1069a231a822c8791cdd1e863b687650f4105de29a8e41269205da815c3d101660a6a803ceb300be18f46cd4f739a1632bc1868c669ee30cbc1714f6f973a0c345bd4f6b849a08cc88b4f5d80b608927abcf571fda08dc7df4f57849e08d48c44f53849608cc7d14f4fa08a10348af4f39882610548224edf9dbe457c20491709d67017c11147eb8b723acc3f585e29e273c4c7d84f2f8d8236ea791d00b07b240aa78fc05d09be0f4a786c2d70b5d21267868fa88fe31fc4424931e9e3b20bc409952490bb51fc42e4f198816452278acfbb07b64552789c3db22953c361ed913290a321442b64f098f123bb2716c3991c5a20ba783c1d91dd93bfe1db84d49def076477b4efba79a4cac41b4ef78f22507441b4ef3822a0b9a778c14105cd3bb6741856c9dd308349904ee58d821baa76fc40b082e456a76bc05526f53b469d6856c9d9f055c19f4651911622bc3284ec9853218fa75dc41b081640fa758d2a1081a4262215c42b26853aa602a83d09d4b054c07940e183d20382102c67304093a76aa794d09d2718eca9f4ddd8b3637723b3c5190ecd36ee3bf8dba90df114c437487588ae21d2346c59d0d193a360e995228bff11942ff4e7f83aa50ea69ac1d31a69239e0eb88e6806700cc0f94e7d806e07ca146c59d051936ae1c48daa9cf702b4a4a4e7986c651ba737c151289d396e0ea947888a31144a034e5383ae50fa291c52327f915a62ab85689c2b094c70a4d798f3a0e92367c1311af1125e36784969c9b0d2ca9844bd897a4e0a725c3652949390e0e894809c83074ca3a48bf83ca22fa458c1e1116120de3c888368987130caab43a18f2e0e8271bc55f25bd38960098015276d387ea8d823f049a3eda03ec07d0c0a099270cc4f9080117562ce803b0ba938562d686f92775382e2df85c10ef51f1611687c486df07741b74e058d820bda700c2691ba137f60428081258137962b594e9084d376e00f8011031202826ecc1590a21373e2c485810be9372e02e83ce9b5f06ec0d981969b37171c1e84d8b80b2072a6c3c45b08be117456f4d7984260c1a6b5c24b04a254726afcca508a6326a6a7c0ab08ae108a6a2cd4507c6353a6acc3d907c2452a104c5b90411353e1f283db24d935166a2901707b2400a6a2c3e107ae401a69fc3ef04623bea69ac51f27d92ee620b840b249d2ede31a859491cf0abc054846d29f64d92470c79111cd20ee33d86b6901f023c2808400901b157ca6c47b58f364dba32cc147037a19623b3c8e1296e159a2bcc1d302e5100e0e9817487e70744a4143e78f12))) (q (ReplayFast.packedGroup 6 0x2a761e1876526de4afc54e8a978ee2097412b8dc500ea5754aac8a96953b2fb448e4a978c624edc2389610952b4af42b54a918eda579cafa93b695171e24ade4a4d855a290a522caab088e2ab24ebc0f1093d26061ed8ff092c349c41ed901a91a355d462a46edabae139a1e1c76526de0f0a31fc10d270d0f0e3b8863f0bde18b41e195592b1e58b471293b71e02008c13e837501411946b0b827c87870f0c328863f0bde17443b687650dda579c1bb93a10e8e09f4344851703d64edc4c789d317da1b049dc46ed8b7e18fc2f7865107862584318876d0c3e275c3bf86ed2c4e326c62589c11926155cad783830d824edc44288952aa21c0463a960f19311bb62df863f0bde19441e1896113ae18c431685d10eda1bb44c084eb148a2344360898f2bd62c6a522cb3113a63b3a468c8d101521dfc04a84692a4e4b7c4448063118a095437192d10d2257ac59649818c3e291430f95dd2bd62cac59748d192d657ac58346ed8b7e18fc2f78651078625844eb877f0c62025430f81cf0dda314caa38bdd189a14d40548de507b64b7a376c5bf0c7e17bc32883c312c2275c3bf86310ba21db430f83830d821bb40548a4d09d626044e88ca513a632b49db855d0d2214ec46886e318f223041ae95c3112929364c08a459abe32d24c0c1670efe025423489808ddb18c430f8c0b0dda13ac60294a52765275e318809513b632fc6508c11195257ac3c4844f0152260696f806304aa350411349618c62025430f94e7197a327c6538cc529fe075c3c19527110a222c42c92e7084e0f6c062491b81ea0b8a1e1c6510c7e17bc2df85d10eda246c1e195e706ee09f40f58981276d0f0e2df863f0bde194448d82ab0ba202544eb89812bd60f0c4b049818556589c4b1898112f525865818b1113022c221e1c78b03aa18c43b6861f069a588c5f4896117c250941e18875034a051c5f383eb0a2a258c9db8bdf089e529c2498be493af2fbc61d8c1d13031b041868c5692370aac31880950eda26044c195eb276e2c54af38c41069a1e141558c1b1846114ca7381d50c3e1dc4b1089d70a6a3c1ca8b812b076a574461a46518c7e17bc2df85d10eda194455c8a8d14ee240c48286c12bd64edc52495e715761dfc3188aad1556187c55a81d32b6e14d49f68ab1111213ac4628aaf0d221b8a328c63f0bde16fc2e8876d0eca19443c5891b2bce0ddc9d0874704fa1a2428b81eb276e23f436086e3119222349e69628923717bc318862d0b7e174404a876d153a2a2c5228ecf11fa32dc48d8914948b292c5288a4d15ba2912545c6310eda07441a68c2f061a23ec47e8a91151e2a5c9db844f0a6a0f0ca2d8a952c1e2a2a54ecacb15c62a745678add889e246e360830d1dd9194604a876d123a246caf593b714aa579c0e88add15d21e141a6942515c118fe2df85d1012a187c3b892bf0c7e57bc2fa86352bea58c49819321025250f4b1682531e0209f41a282d5028a0734b0d878926ae30642348651056e0aac61f8b132be62fea9abd61b270a361cb1a8ab726ae2aeab1ad61926ae294caf98aa4a60757bc2df85f50c7e58c42bf87790eee35046fa822704aa00f405080b1010a020c13e93032c670d74a06563186ea0434173562f855e2c1ab16c76d0ee20d74ae5c2c52b960cfab15ccc3055e3042af5c76d2bd5588e360830d1c592b760a6814b15b957d61bb87a08ca319446618c7b166657ce29a945a8ca3194415795f5182257cc5f85315809a4c52af5c3752bd63b3a54cca8d2c462a62abac2af17b93c1e3c18de498af075c62b4eed8f163c1a62bc78908d23bb2617c1d1275a38b43608a9697db2764155898293af539c4eb82ab18ae329c2298c9e93af539c5f68c1b184655d4617498193ae0aac4c05629922624549db562792da0aac4e1562585562faab11c2ad14e5587e1e480609d9f0dd4767827cac332a241568ae69d9f07ac7808ecf0b292b76553960f15b93066b0c8c18ac3b186c608538595564e14563561bac365872328c46d0ca1586eb0d82b72c3d5876b0e8adeac4330e41558cbcac3732ec1558c36a70b0ab453c52bfac364afc66082ab18794afe95f9384ac37586c572561f855e302ab0eca83055a2ad2b0dd2bf1571586615b82af1801585e04280a08043004c01080a0ac2b305c1558ac49a8300346a04c1998320aac64e4cb7996e112422d89dca97f1db43b894beac270f6441356118bde198ab07c35d297558361bb8284ac171dfc65f54818a6a5202b04c35d058a0982b03c6a305920b7ab02c3750509580e91f841b20c9580604695f090a321441f453578c364d5aaffc78b07312c8e1a48b22abfb186c95c55fb8b8e0f52248c4910a2957e630d93e4abef1e243c58cba9c5b1e2c71655f58c362cda248c5130922154aaf9c14b28491b3e3679518abe3182c13b55ef8b5a55e2af6c5c7079957ae305827cabd343bc20590feabcf0ddc35193a0abcb07ac13f55e38f161e3c67455df99360eb4656417783a605da31fc7790eda1ddc3b28e0b2af215f431f4cb793fa111c4f54b2b960e2cac58d95b5165132d66058cb5194a02b4aef4c57993e32dc65393df18ad57563bc876d0eee1d94aea55e18c120ffa93cc3db24f1577e64d8ca527be314aaeec98f12d6271c4e195b51399576e3bc87772bb3020c04081caabaf01641e853598d7e) (q (ReplayFast.packedGroup 6 0x5772ab9c55d070a18acab98294ad03506406450fdad0243f2734c0371cd207caaa1c5910b26550c01456ada3be12cc85c56ab84aa17142fa56a98b0e17d2b53c5872bad5a9617382dd0cf60b4ab51c079009e01542205677a37a59dc88d56a187a6016442a569f80aa01e2b4ec3e51fa55a6e30683faad331db43b08660abd71e1c23395ea9047208c2b4569788c22b6ab4ac6a92d270ddc3a45691802e56aab47c78b2d1b0764a0e568b8eda1d8433256898bda179c9a356878bd217bc9a340ff81fe36e20b5c5f30f32199a080c5ab095a05aa07dc101000603eab42c5bf2aa95a0e1a48aeead030f64873567f95e22e841a58b7eacfb1e343c18cc2acf72f1c5e9852915f55936297964cabef12dca2b55e799ce326c1a68b3ca8ff1acc77953e1a8fe582c1eb921ca32708cc12691929acf16846b345ff855e17fa438c51910e109be13793e09d93182c76451758b5645d2653c789194d56fe3c395f68e0f1c1caf355678da2559aa5dc717297551263159448aab31b44aac54298e2256fa983c70b28513ace36b9306892f173c759442b8c1210aa097c12f092d527e235949eacbb0e9cb1a56218eda1d942df96210e8546ce8de83d9236558863589620a2ff45fc1169128a00f5974630cc61061e0c4462545c98b92401a630cc610616327ab3cc42f1b3559de1189178aceb46fc20d904ca0ff4cfc209907eace759cc209841b20c159ce916841520cd59c650f8a2908fa284283fc415080a41fab32cbad08c22eaaa3dd47b2cc959be02a8d9aacdb32b4596851f195559ae1eb83e1249133de22e845b088e33dab34c0532c81599e047850702c958fe5fa8c05068e2c2a9f0c15f165547ae2d38039096e4f8434e50bbac7e42ec8f55665a2464784118917aacc70ddc9d04c718eda1d943a34b77861a2dda629cc5306160c4463848bf8b9208823fcc6070ff222fab30c9b9068e24ea32ac78d0ca9597e5b8834715d959765c88baf061a2dd2b2dc2c5277d58e6b1c8b9c9d93172476456599f9246f411e9178acaf4e7c5d5565587ca3df2629ccbd061e314ab29cb9b16f20c345e8565183b2074c578564fa37a0f947e44f7f9efe0f647c4528187ca0f6c9405375911a4dd2b26c51915f1592e0f5827ca8af31242d5803b28ad48de06a85a709564e92868d0d9095643427dec2451f79445e06a84ad27493ede88b8fc31f6e3e8c11d8fa89f8748dc123822d1f8548de91b8feca22f592c1288239048a445ab25d649222608f489e5649849208bc8c4564792ba250c186894aac8b40342028413202145d62d1859d22e9590e202841322bd59062e48222a6ef45a42059156a46f08c47df41e3896e12b491b407f809a078c03f93769f3759047cd84ab1f41590625b84ad20413f567ea82471f4d58fe25b91eaac7b19b434d56218d5217ea7e6d62107c60f5c7e65621ac423f3ab1dc53328b3074ca2c563997160d1c57e5637ac6e3f3c1f291e0ac6f0f841f18fd4aa4354847ea83d91f9954861f29520ac6b13c409584e68f431db43b287430f421a8c9db4d3b868e34ea7b7cf6f17a958ce5cd8afb068e2e22b15c45b08ba28bab14cfe707ca48aa9a5c039096e4d2a4ebc68513ad589616e873f05c546460248047232158861ed91c8937726ec4da898b061a23828e8d1b307b63f227ebd1d107b63f5ab0cc6b10b5d473eb0c83e107ae473ab0cd1c907b24782b0bc1d328b537e63c78df92841583e674830d18bd34ee0a58d3aab3f567c0a2560b87c251fa6afc78b1abe0e72af9d511093557ae9c185d91c0d57762ec8656aba312ac8814579829a147c2bc55c58f1e0e72ae1c6a905cd42ee25590baa7f74fec329541da83a4ca2839c3db20e5195632a8566ab7b0764a0fc791283d56ee35486fc9c2f563c70b557585aa010aaa3c6bf09a1545e134815706c60d02a7fc26906ca09f2a73c701029a14a427a54a785a60b92a52c26906ba09f2a3ac3770eda1d943a195f50d4618ea648ce41104651a2248c15d09212c9e6488349069a2c9a648cb59068e3242a2ad63305cd502e03b825ca6730dec99c53b98f123b441f3536b948e2aea219c43301714d5e3bc87770c1609dcb008089039530d661a82b72c551d062a08740a607050c12e52df8296399e23181d71ccd4af6348852d27c50f0e1e1960d04fe0a141ae96012af6581495e854f24e14af63b69454a4e34dac20c9298a03711244854ecf9cf653a4ae24e678136502a712c92d0556249a6afc1c50dd132d6026820a97c355ec13f4a9d8232066a523ca4714920d2c54f4a998c3655123d8c7b128d123464688a98952f3c0413e43c387862f8454e876526de2a5c654c91512f60aac4e94ca78f16582a62ac03d014121ee290887a948f0d241a68a46985f399c6178cae986b58ac1558c3e985f0aac6144c23955e2b4c1568a7c96570d741a04a9d8eca4dbc1e18be11656118c0eb8a9d0f1202542b6888b25ce308c5f380c4984718c405580a912de2a5a5f6c1d728e92f9e031825c96572f843188abd17c22a741e18789152e2cac4828be583b215b2595c88510b2222443986310c5e18b430f8a971656160448589072b764d644874be1878637143b2936f259a1dc412e8b2b007a04a436781432bb52cbeb0c8aba9657097412b80532ba92b7645c872a91a3234415b9624959f097412b8075044d) (ReplayFast.packedGroup 6 0x31bc14483e1061a357a512c4e51916155c2ac8a25088a04ac21a8441078e13741d485550ef618342ca85ad1a2533ee27285590aae111437c8cdf19f6344e32f8cf699f728941d486ab176d322e64584e50cf219ec2ac85550aae04ac21a96c907160fbc6958c6f19eb0bac6964c8b8ab2155c22288550c62337c272857f2d0a0f84b8a4c6d88265bea56cc4132de905760ae8028946b06f421b851489cb15642ab84e52e05203621d843d0ee2166e0e184e689d306f428a44e5ae3a33d427284e90c620eac40685572e0e33ecb8b44e98ab6155c222843b09ae2b62272c4e52e3a33d44068557088a13a4a5f83a70b362154b8981bd146a2d3638585148b375c742ab86310b36286667184651589166eb8e86311b0d13a6222855b0aae345466d870b0a2a06f422e88550c62344a272d71d09d2128c67a855b0aae1114272859b09e2336c6928855087606f405a851507a61dac3b085c30df9166e67a84e5088a2034b8e8557297e0e9cb8d880d09d25c74b7084450b3633d450c84e50eda310c251958289cb1114b70880d0b3633d4274971d14321c6c25185570756139426b8493087618c467d8bb689cb156c2ab844519b61394692843a89cb155c2ad84f1093a4f3c6368dc109ca170c7658ee705d639ca272d59509ca18fc2a94a198946068c2ad855728465c24a6a83ab299a135c6e085c3143213c4645959509ca1c3c37993210c7e144c9cd8c6d169a03d429d958d1dc60bac73654cd887610f43b694cca9ab1434287876d29a9511e0b19446ae3b13a467cc55d0aae0eb466444e98ab2155cb8384e909d63402274d7070aba155c67c8445101a33d4b83855709d210ec1d3971bae265c664f4845f122513a64068cf52e0e166c2aa87650eda1de4318971909d24e14796840b1ed95c6631885572c555c5e2498bb69a4b18c46925715880a3cb2b89c43b10aa135c1e381bd0e1e1452b88c4dd0ef552fea5f843a8e1f1c3c389859499eb104467a970f88263d8ab85c3d71e2d5c262588f5ea7df169c9f74cf599ea5c1e2ad855715b3336c22f8ad89a4b11746894cf788ba345a67ad70719ee33d469296eb811e100267ad7072dc215642ab8cf519be0f8c2758d01096e12acb758d68886b1dc421a84e699eb5c1c2ae85590aae33d40da844509ae110431896979a2e1194b4b4d25ae0e33dc1fd8d2509ae1114b8481c90ef21102b84cd2509b633dc2aa81cb01163862692d70719ee5b842ac85552e16131c99a83fb2e1212ac20a8cd11a4a0f5c6d0970d89be10dc0e5570badc25c1c67b93350802022cb8484150b4e15546bf8d250072072c9f784df07ae3682b83c4eb2dc213e4b8384ab08263d52b84c4151b595c1e20984f91eaa5b8420a84132de621b43e58dbd2e0e154c0b3818f1bf600e49805707882a104c6de84f91c6e5c141f196f11aed5c162ab8cd2ac57341422e8cd299f758ac4f44cf78c125c141fb8cf70aba155c67cc4eb19dd33de27696e10aba155c67c869119f615742ab8445199233dc3ca8664ae0b15642ab9703ae02337a2cdc4130b355c0622f8adaadef15642ad85571a214e4626b84b909f238642c684988c9f033cab4459b882a0f84b70859b0ba211149c884ab27de00e46fd8eaf0cc610443278f63098e33529c8d3912deb1014799539188220fac7aa8f632dea13e42c693912dee37eab7fc1411afd377633696f310c622dc6ee56fd89ae3c92aebc4372bad5bee2088f62adf312dc07d56f7896e12e4b7c480dadc22034b7b56f98ab233429c8c4c127215bde20985971c7e00ec9f784112ded4fbe25593eeadef105420296f6a7df0ecc9f796f2adef15f4b7acf631b7a3cccac48f54ade715642ad866d09095bc601e808701415bbe0428028901b0f8c1eb880caddb05046ef56eb828237b2406c5830b0215f42bd8415082610146de8d2f1e3635dc7999343086e00f402a8f1f266a021c0148143101956462ae855b2b215ba61238e7cadcf4fbcb72c5590ab6035424356e380920efab70c4131ee90b0633982c080f716ac03d56dfa70652e426a56dd8a6a0d3472956db8f1a15aab6cc7250b4218723fcc1e50ff14e5e0ec9396adaf0e2c366877a9b2702446c956d380be5b4ab6ac5ed0bce1652961d2c3044d5b4e2e783d0ada316142be85faa9a7052ca3494d32a81556e2d4955aad9f442420490f4ad9b005c057822525e919f6340867d0ef5200e9bd85c32bae017c97a42b990060ae2b65c5c504495b2633b86750ef5045e084811727a550763cc931aa7eb02b49fa4579869a15e2364c78f03b2119ca0e46c78d921b1c2ca56c7868a0b9a9e5c7930d524f2aa0cc1d528314fc60ea80ab0f1e188c22c93f0a833506406556c58d9a3ba2b61c2b72b895afe3c696be87f30fe422156c18f0e11b4b5f88891116231445786e30eb2195ab5fc1d708da15b2b5ec09500951396272805d07a538862d388830cde3882b3bc6250152527a156c2ad16d629b41558b9c984730bc611517facee45fc123823b22215aee2e5877aa70b382c2fa5221ad5617f260ccc19270926064c09220855b5aec15b82ad14b15aee5af82af14bd5ae66e082a10c7a57b20aac10b02060e349e981cb02aa5192b5bd54f00524f4c02982a0ad6b2e7c53782b717a94626115823f23115ace0f482a2ad6307541cd56af86ea04340cd55dd8f0e))))) (q (q (q (ReplayFast.packedGroup 6 0x4eb4579573d8b961b5cac9573b8d125b1ab9cc52f0389217642e9448ae6f440425692a6ae6b0d24aa257038bbe2142798c41b081a3cc28c4c60f066a09da7b5d1891ed65c0ab99c5310a562f02b98c5c309da564ab97c35d05095cb628284ccae572d7ca248b92abf718c4b3754c9a75a29021ead4e11d6657ec1ea82a10b965322b94cb9f171a0d245ec4cc395ce0ac4661427b84d209eab93c2b3155d5c961588cbaae470dd40cd531d85fa4c723d8c7830a6a1ec2b8fd4e12bc25c7ab90ca5305562c4ab8fc66905395c7633c849ead6b5ad4b8e82b505662ae2b8ecae505623302b8ccad32e322ef2b8dd4e10cd15c661588caeae2f0ad415b8b94ae2b0e34057808f03951fee5b682af14dd1e5e3cb87faaddf07ac02a83a7007a5bba104c2890c0a08240028264ae2713e42a7570fae1e0a9c1528aaeae1f30141588a7cabe71634af948cd919a5c3c15382a5156d5c3e54282b118195c2e1b49538ae1320ec16e570786d64dcaa74c3a703d2173ca7487bcae0746248898237227946261219188ae0318cc1e156fb94be0c3452d56f5850a021413e54e9aace1652707c5ab1c1d1146055845129d25afab70c1d30a3e15aab59c79527cd3d760948f5c8feb1fd407d569789f2275ab34c1df25e557ce136930cab5b544427c84b92be6508c26d858d2b5950c625f9430ac57131437884f0ab5b203c0e5558d8c1a13fc200558588525b4aac1cd9327ee0ff2abbc08b085a0ff2ab7c5870afe17d2a6ac50102fa152aa5fc61104fd52d620f8470a92f10a41e854318cf2508e27c849ea843083415054158df242eaa07c6cd26414fee16293cea7bb0d1ca10532b82960d2c0ba50d18c620f24220479b8f364f72863c00f007a50c2862d0c514e20adc5d050c585660ad455d44c389f2130a7dec561292d21f62c3857f0bf5217e1b8948c89ef524416941a187da1c140a88e6f09ee21f40d0885f084909ee1ae827a864b052c1924f658cda0354ab7433186620b4a066c35d1c01031e06381a101991a3e15986c88c331a3c30c872a9e5306ec19f4ee38a360fb427bc56b296e13da727c7530651381e05480c89b6b1e749ee4a998f022a626bdc46d27f64d926afc2b106224ca2697c22d045e3f22696cfbd22f134ae15786250f1a5afc2368e069a5312b486b4d2783c64342689cd132132104c8454d1793ae1c82160c0df0581344e20a8d1188364ac267cc7712cd20c1a67bc5f30cc533d62f585f10b2933be3b5833e9417104c5054cb9882a106c8b445f78b16160c2fb4c6f8b0a15f42fa4c6d83d65aca619c6cd06092d3e163830095b752840ca4ad9a76e1982512c4291dad282e47284150822424a465c6f9281d204631594b48ffb1ff42af856326aa3ca42058f648ffb36d420d8f648ebb16a4727963c8eb71184b6d475781aa12bc245c66d09151d463a890c7095643123a8c4b7095a48222f2c59f0492207ca4585e48e5b35ec0f946498f3a19822aac497016e5b4a272c53503a64f8a0e4d6bf26565b0a0e2c1d3282906b616b93048353170c1e6415d82c205720d1c55d0aae068c2ad8cf309d633bc67c81a389ca068c2628c6c834713940e486f7034615542228c6d0e72352456c84f909e21d943b18a0b1449068e2ab8559039233d40d18cdf0ab634443b1875d0eae06a40d68c6f260a3acc15e81f9038a32e41888bc71dd251846198c8d15b611ac1558d1711a61e543fe8d1b103a0d2419441c58aae15643a88cde835b155c2ac8cf50346337c18687511971068e2ac855719be33d40e485590aae1cb40d18d1b0f2e1e5465c81c51a2d068e67a875b119620d4460881103921d842ac81a3035a155c3a88cb90c9257fa3a8c1c90ab2155c3ce8cf68e5b33d43ad81c909ca1a243ab8559035a1d442ab8cf70f2a1e7468d872d19711d6e27286890eb61d44373472d8ec22304461881111721cb4324c345069a0d245a78c8d259e566c15e8e0518dd071627286890eb6068c3a886490c9a071267ac1c909ca15642ab86f71a3128d621d8a3510a9282e39c87691416154a512c59b0881282e0ed970c8393139463684c509ca282c0e48557144a18c4b154a258cf615542ab96c907160fbc6958cf518c9282e6369707039213942ab84451a4e34a42628a0b1a5a2edcb8983f70b2a1b4c5128d129a5b155c0e484e518da131422285ad267a58aa694c3ab07520e9ca5f4d2798da072427285590aae34962628d0099f70dd40cc4c8b8e1e16541fb8512943307bc01b8d2691af0c3446b88c52aed1b9618695ac8cbf154ca9944e382c61c5c19f41c98392155c2ad83ad19b510e62568f54886b170cac941c98aae15640e48cdf039215642ab9700838b0e740e286e4839310e42228435144a138c21d83f707521b4c0e4855509ca5b242728557088a5c642ca85ad19f6197c50c44e38ed6138c51a4a258392070c2aa84450ef6289421b8ad8944b139c282843a887310d421c8ad8886b2b64512812b191610d427c8c6c9917289456c8445088213742088c8b082634ba645c5550ef613fcb874a25888a289442a86310ab2155cb4b4a258752322c22284a309ca15642ab8a25093e135c0128441176e16b467d8cde9a2b16b435b4d138c720f1c2204cfb87c25c2a512cc8b19f6139434485590346155c66f8d19144a0e1c1c6838b07de56146948cb91866) (ReplayFast.packedGroup 6 0x25448280a903ae239c54a856b13aa2214443885911721cbc1a28e7b138e5d744e181bd036a5d6c26481988e635dec4ea8731088a5dfca4a473193a614c4bbd89d50f065de44969765084225acbbe94e3139e5e0c442888710b222e473d8731138e0d14bae89c3037a06d470d972eaeff0e9c1d49758aefb1c6cbbe84f30a925dfcbc09783a9a2274abc0c9d30a625dec4ea87832ef224b4bb2842112d622144438859117239ec39889c7068a5d740de81b52a1d5dfebbe9779125a02540c7890513a614c4bbd89d50f065de4496842112d602a40eb8a950ad6018c44288591cf6271cbae81c3270d5df6bbc892d139e150cbbb577b93a65df428b977aaefb274cbbc892d29c6273c28e977b884225ac3128641120a4b340eb846d0ca95d961d483ab0e065d92a5bc53503a61e0c29194b727d95de64e981d30f0614f40b3871b004600541d483ab120a028423192710ad6153c44394470fa227344d3577793920eb44e15775a5ce222c2b54421ae161082bb9c09526555db62ab855d13f9545e4a2944712a951de1d483ab1352511c4f2543b933a1c8450d5287aec2406a822c8fd0e42243a1b6c36d1b69400e297851911eb23d4a7189109e0f3c1c519878d14753c1e3c38789146137961b5839e9b2f102c94347b192521c8449a474f86961ec2212c3a90756365a210c4210c663792210c9d3120a5d844e3844d07520eac0eb943b0a2e41144e79447134e10943a789db0f061c0c2b588870fa222e421089d9139a24b42a189c90d22102c39549cd81364caa210c4252ec2271c4e68421120a11346f2801d002a0e9c78385f3138611c44a5807900da400a783cde50f325d846a7c4710ccd2736a1d8517120a5d844e3844d03ae1d3c4ed87830ad622141d583a9208a273ca2389a70156157478395511a9e27341db89c29a9f263c27689d8931f0e9c1d586c10d7e263c39089cc8e9f5d846f28471295d1096a1d8517120a075cbb089c7089a02ac6a7874f084a2164a3b4d4f920a5d844e3844d2876145c05581d72a2e15ac54a888510b25db46a75517aec20ea404a9516a08b5d841d490452a2f11c483f5045920a075cbb089c7089a3794011801501424114238931aa8775d844e384712875411628d9761138e1df43b0856b2a2e221482289a6a87724142268023002a0ea4a9689cf29c624b4050943aaee3538c4e7576f858a0b7a6f2c9d5120a5d844e3862308b202ac1d489d308ea075c3c68de52ede276c2988f0720fe0254bb68a94aedf5d844e383ab1c6e392c4e789a70a3606826f2c78d120a075c3118459015624b4299809b152a3794bb6c3db138555161a59544aed7075c0659769a5ce222cb5f576781363b32bb0c63d2ec15d964d38701288e273abb1c3b710de5112bb0c3a7075202dc221575faebe0ac415288f8aebf23dc1558940aeb70e9cbad575d874e0ea43188442a94f16442c086b7074e0eac390802703b604340cc8157294d5d6e1ed927caeb318c421d572f875a3dc2b88c76b2c69538e0ac94e2ae1b14dc2908a2c9ee33dc4499548f875249c27b8d53f02b228240ab89ad037a051c5068f71139224343c881d90e0a523c4fa84571dc5523e1d383a9088618f431889710f5e28427b8d48f2a7e06f4506815914120e9c1d48f71087a54b44fa4f71942254fc0de890d141a055c4d6815914120e9c1d484750f5e3dc23a5c0b70e9554fe0ed810d033154c61628c32a9d326543908a069ee31d2c4b84f4f8af6161c2f38ad89d771b3418193d72b4d054e0a98109033139c6230861b0ca919661a487030cb12c667b882e69417076ca8345559d763d3a1eac55525810cd619a83d52da6015403c803d24e210a4472ca0b11c9140e0ed9530866b0cd458c83d50aaa5b4cafd943529d20e3402a8079007a0a142818855028621a428097108a07015403c803d050a15549fc826d29d21ef409a973d2bf650d4276838d1ce2140c9f387952e5e13ac6a4450390fa19743bd87370e32140ca9f540d86924af21eac335163253a427695fb00aa538499783d100f209a42bd8587002200fcb86879509d60f5435b940caeaf2ca46508c9118e95d56a34974b905a452aba0cb7f17425cc6a208af0ae1b11c433254e99b8253846ea4b1996323c362e1959309da17f26cdc64d19212c6619a8055163253849fb85cf0f7a3d74b9e943d00f200f413694e91e1a0a1258cc3351ce201546ea83d12da6366cb86829d037a06d41ea8269071a500401f84ed0022161c2bd82d309d60b7458c82e2ae5f04d4a9f57118022003c0c18164accb361cb32567b856e2e6ab26d64d2cf55c36a708d9b054114163bd85052e91431e9d68b46866b015424b80792e5e0cd446687b52e823daa19ad72f092e3dac02a8079007a170c76b95932e625b44142827f066a431c32e83332eaa015403c803d1ce2050cb86907e866b5d5402a80790b865cc4ac995fb1ce25c4401e828504fe0cd4ba55755ae5e0fbc119975384563842b97d72f0f6a0ab43cc95fb2e621982ba4c67d093d5cbe02a8079007a5cbcba4575197220aac5b0574980aa01e401e974904fe55ec9385749ae16015403c9749055a57ec863974b0b0a1e54ac9974f89d6154aba6d74514d55d2e86396d10cc15d2602a80792e8f00f4b02574596d20aac5cd574385562d72ba0c03d2da20a141ab90c6ae7f)) (q (ReplayFast.packedGroup 6 0x28dc42e811b11870d34a87485d946616042c485fb10b9226615a949e90bb27ac4ab85df1272008c00a884d122a01b4a4e80a11f11213600e801500f1046e4f58829127228dc519877f09d6286c08a811b118633ecaa5840303a2588c44c899d13fa4bcc1db8063122a114c42e940312f6213446094cb1036528c4da4cfb946620a44f5811b127228dc3bf8115003a16245188dcf19f61084201897b1bf259a4ad04df980c624540e7972f08d60abc9ae953a99f75d6c67d8914918727ac08d8939039a06d40ef8143122a100cb11899d118628c4bad8cfb856e11ac6fc48c3946e13ac50d81152eba27f41db88c3118226d2461c9152e5e50ec3bf8703138609544bd8ca903f255ca08dc939146e1dfc2758a1b022a17442ec8a312a96100c44c89fd076e2304981811a918308a41d383ab06ba450c922810121b5046e2e88a370efe24e44da834b2a96100c44c976d13fa08a40a58703074e0eac1db811b0dc2432c90c810122652266bb0949d2efe25ec48a84451cfd20a651b8a330efe04541d581db2f12289c2ac87012f161334a6f84eb0d1226d450d89eb02a2226451888290ba2177c4ab954b08060d2408d89fd2eba06f467d411b913228c4aa58403136a50ecbb8811b0dce0c344ce92f300c6245422993a912f618ac43f87c111b9046ea1d97711192230443b881b112a4e2477f83290c56046c4ce82bd12f608341804829946e1dfc51385590e02226451881db29be26d4a1d86e3118622e44648829146e289c380917f1cde1cbc4fe83452eba06f4a9f4899a8765dc4bad85d911315e2e2629630af13150ca71543b874e0eac35f86c12875537e1af94deae5f02ac054972eaf0f0d5416282e0a78b0d2c9e25785874e0eac4c9872113ed41161d383ab20895e0e360894aaf030e9c1d589630e4225ca3d8c3a707561afc36087b0aefb285c390899895bb2b74443577b86e6100abbcd1b5081646fabbbc7030e0226c2bb8c37f070a10844bd5765876e5122badc6230c4a5cbe4fe976112f55a5615b82af0842100c3da8982a84f0fb4a13550fae16100aa4ec09b1229525604d88e6a8e31084201879b130551be38087850e5d20b64168e4c838307043bd545b8b5607c2181c6cd060550962ad855909194ec61c1837f06253b3e1a28ecea5a71b6c3e2517f946e1494513501b88c6075ca374f6b8f6a100a794c02b08da51c2767c3912a72100a73dd627120d355601180151aa938ce3c1942499ef0ac4153842112d932d61a283910f36100a4edc953076e253a4ecc2c506060c043b58f2880e3169c03849d58b7a32d24e9c76b0e85273e2e886609393199cbb08470938f025406249a78f221ae43b586e312d71a24b31466783ae1e44231856d11164b9c44488c5109e25ac03189a70c6605aca578667147e174477289a51387083412a49a7aefe0e3c1d389c3134e0aacb1389891a8a1e542f983c30cc9270e1d3896f13ba0aac7e649a7875254a420691d292d721fcbbf896b0f2a52bc4b7866519ee02ac1e180ca92d75dfc1d383ab131228144f9863302d628fc33385d11dca500c4a5c9a50e42288a333c63302d628fc4f983a70cce1d8c77493e1061a2692496c4452efe406a47ac5170a6a147447a49059ed645fa42dc383070a258a398c51b10b5166e2cd84428807274c39889db129610944e7892d012a108420189d512d6241428d88e6929724b404a840313aa2414210896b0a2e239c4e9492d93a6100c4ea8905084225aca47851711ce241439889db0756252c4e78e371259252e482894b09e610844b5840313aa241428b9365110a4d349b4825f0e62276c2a587af293a269a4a5c73113b6151c496c09b1259100e39889db120a252c4ec851713a6075cbb28e33138e5d740de89c30ace221c3e88b4d139e0eb44e48547125a026c0a68403068a0a125a6c3a907562d32719c90513a65d940eb89d90a2e252c210896b1c663b3c4e74e338e62276cbb281d70a2e1084011858f07520eaca238e3704ee269c496809b05020d14a2d49d9a91e252e39889db120a008c00a80a106f6252c4e48547131f1acc3a4494b8e62276c1bd81671296128cb9789c29297252c4ec898f07521cc44ed9307139e14841bd8795084225ac0c789d30f12075cbb2856b110a216473d89c70c6219842e893b10d120b9a4a5c73113b610844b583ab2d2a1aa40c78e332a92252c15390ba8e6310844b583a907565de449689d30f061cc4bbb9771292a1c94bbd950f1886150c3b689c90d22186c2b289d913aa222caa4837525ce252c96989050152075c15380c8aa1f273cbbb977113a61e0c210896b120a075c2b5888510b2543c73d89c6aa1f5d6cbbe950eaeb75d6c398550faef65de4496871b2eba06f40da854906ea543abbed7772ee25deca4a86892ef224b40c7819305cd5dee39897772ee252543929779125a0ea41ba8bb8aee3274cbbc892d0a2e1474bb8577793a62414bb2c44508da115c4ea977f138d5256a4a9776aeb7186c4ea5495920a1cc4bbc892d292a186c4ea8543139e274c3c19765084225ac0eb856b110a221c42c88b91cf61cbc4e383452eba06f40da950f13a65de449694950a86273c210896b0f06075c2b5888510b239ec4e387310c362754bae81c3015202540c78a9500c64e1aa4ac9d30f065de44969765084225aca71948f139e) (q (ReplayFast.packedGroup 6 0x187c23c843a8e631afc36097810f5e4112225c11b1412289c4ba89110a561184157862503ae239c20d865483433c1c08d893108421cc4311844b034228245138975122214ac15781d710ea102c32a49319e0e046c4ae81a11412289c51489110a5611242b281d9056e21d4445865525ce24c2398ca31145225f4224873090f70e9c1d586bf0d825df20d0c87b0a3611240d0487b870223d408d943b10f628324aec7550c4628c451481d90892054477146479e0e0e0447a811b13ea27f450089f90aae21c423085190e0a5e142b286c11112223444d88c50c4a25bc210830d1dca191c470493dae2224d61d483ab0a2a35242864931881e54a2496c1d729e124a62559100924f12ac845492389564a9248ed2b309564ae247ac9f102360eb450948c3a00a0f6481148c1812a583242ec47127c1213e2ef830f18ad166e1d383a907561dac3b6859a8d1f1c3435996628237046c01180150d1e151c3fcc0a12c191f0e31886608d1f046c1d586b3022a1332338c9072ec210844e489dd13de02aca13462988c6241a211c44f08ce28021f3c7891a690dae1d383ab0d7e5e0a0f3c68f08ce28f208dc11b03ce0daca87885d03b21e0c11484eb022a0eac1f3862908460d1417384c50a6219c4767912723ce040485e4671875648c48698101227518a6bb08a211406113c2b68889110a213c439881b288a1f0c4d1442383b2108c186962307c23bda211c7830a624fb444288891036108c4cb8921041a532c47a89ae884721cc4279761050e1e0c9f68885110e206c42c88b90f86264c22783b727124d64aa388c1035606943aa86291316108c996832b0ce21fe23e1d76107520eac4908ee9041a4ea44e194cb0ed61dc49da82a10ba2018c12f82bd037a3bfc28a954c87cf07643c189f113c61f0c9f68889110a231440d88c307ce3bec186899112420834a6589a911eb4ed412f82bd29050f9e1a28ecf05ce1a241f3485d871e045442e890713e2589c461c7c31bc24e7c1868349132224844d4485d822a217446188f5123a37849cf830d069223f449089009187045442e88c30f0600742c4952708d2222c44892e7106a396c43f8e432d620254031834506920b9c16e84c52d5e24ac16295a49187260c47c87832a4e11a4448968f106a0c34b588963069224a242ec115071e1e0c27592cd12461744493898312e623e435f952718ae2174186897512c6230c494c92112cd249e0ec80230b1e0aac487892d123a1afc776830d1d9e23f4490827712021c0c011801511ea4f8c3449631014209fa491c38f022a4b340ec837f0f06155c27580230b1e16241d48acf124209dc49182ab11ea243c4968901123a4fb435f87030692223444d8ef727c64f9414586e1081646a2491c1150b122b3c490878311f2259ca9388c310ba25d2490c35d058a0b72461c51d110e22e41c7944106923894a3788ad8d1258c242ec3a90756511cbc489672882249a3e1c5170a3a14d44f294e3125d0dae08d836b03b2074c2019707127d1a3e222844f2efe28121b5c9f309d6288c51f811b022a0e9c1b5868f0ba21764b058a3d088a552c9dc84030d125b1c77b436b823628fc3c481e713e613ac511811507561f0c49095271112222c46288af2a7a1a24266851710ba0c344d288ad147a0dac333847100c65d740da92f2915b5b1c729485d8842100c4c4954b2a7628f23e1c78913e6176451e954b08060f941b5c9f31242549c44592e708c621fc4e4898883cf079c4f981e7147e13ac51186bf0236257c08a85df0d1e0c4420181df06d51ec631595b68d1f1afc62b892086d7257c2ef801d002a248403c8c5725e60c3c4d241e7823613ac08a801d002a1a3c0ed81e712a625744a6807911ee4bcc23489432ec6253ca879761061a5d7cb4741e7af1204540f38a2b0a3a27c43c1836b08061ec46f082b112391ec60ed801d002a0c2c4d1807925e50dae1c7836f06d61e746fc8a3b1166119c9ba41e7af121e0c2ab84eb0b0216243d885df0bf6079c188830f0842100c9e8836f0ec61e74990885b1342258c4cb89991466189435f87012a3d079e0b3811509465c1c20181d9074e0eac9f0923321aa111406a80fb1dda2a2c3e186bb03cd1ec60ed885d0f6207646f2840290bb0c44187842108064f441b78763264226423d8c4eb13c65e240ed87830d7e279428e93ed1112224446288350dd6176c4f78375291a100c6af89068d1f046c42e892f124624f43d884eb126a1e0c08a85df0d1e100c46188ad118a54f43758689061e24a4bc38cfa8d1f177c0ec83110d1e2a2c49d8445089e5dfc49848c392461084201892703be28cc6bc893a90bb230c42e4df993e251c451d8dcf8bba28ca42ec11b0a6a13ac42e89f1144225746e78a032ec2260ca8782a5273d373e29a878303a64fb444288591112213c22783b72892260c21093ad273e09341258efe90bb13ac08d811510ba14d46e7950f071e4eb49cf9647025237e447b4eff889e500a6fcc5350f06074c9f6801d002a5b7403c975f288225640a28633128a06d4a1a4dcf822a0eac26688290a9e04541d583a9288e33ee2c880270842100c9e881df06d20e8c170876326420b4a519c467266d217629a878303a64fb444488c507520eac34484c527c61bfc38187010a1a51dc50b8a2b12aa177ca9e482986224eb208dc8291272) (ReplayFast.packedGroup 6 0x26d4495814708c24bfc04d890086df145c013811b074e0eac39c873f06de2d344da81b108c20e8c20189bb08971c84278436f8896145c06c802702360e9c1d589b10a9611f41b989af080626d4390846113750db60ee80d911ea046c1d483ab288e0db41b785d70c0e112c2a583732ae2100c16c830d236a102c69446078bae0dbc1d583a9288e036447a811b0a960dcc201830d238212ac8dc45d786de0eac1d49447023615221b7c0d90b360eac1d4944709010db60ee836d0bae0eac1d4944701b223d408d836b06de112c253847d0b3628b44cc854b0e1a566a2ebc3ab0752511c06c811b0b22160435b870d089611f44cc959b126e152c29c859a88970ea41d591d5081647a21b6c3ab0752511c0ee80d902360e9c1b6870d08961c84acd8a170a42152c2cdc3a90bad112e1b6844b03ba03641d489990a42166c2ebd1ef0816475a2cdc1dd11ea13d41b98403133a0764af5899089eb046c2a5436f8752476c20591f086db077406c88f5023616442c083a707561adc4a5836b8d22186c8f841dd83ba0eac35c811b2cb9077647a878701b2009c1d483ab03ba13d4230836b0a56159427994471c6e2d3444488871256051c46287d106de0db4aa0890086df009c47a87870dd61764a3b436d87220e84201436b83ba0ddc0ee84f511ea1e1c23080d90902159444488c50742100c15b836f0742100c06c848111ea046c1b6836b0a950db61b6925d0d120e4437344f587ce10844bd82af122912062958521144d0dbe326864b03ba23d43c3802702360dbc34486e311920ddc4468565136a1c341f3840306e6152c36143e7856e24521b7c1dd02360ddc3a4854b06e6100c15b836b86d60dcc2018e4b25890dae013890083bb23d43c380d9023616442c08023002a0ea41d586b703ba511cb86854924e20dac51b84610aca2224462836d0c961bac1ae84f50722100c9b980a086db0eac48e436b8d2257f20eec5910b02046c35b88f50f0e036401383a9136a26f429886910c364a8495c807f0a921bfc49a40d98236283408d8027135a036450a81dd142223d43c3836d12660eac1d49447141223c41f3846106ca0dbc1b5897086df046c01389ad01b228540ee8a1111ea1e1c1b683ab0752511c2a58a092ec227d423a952c86db0db4725897086db0d9c0b38f71141a145c230856511e20dae496890c83bb046c01389ad01b2285438683ab0752511c3ca836b06ca4e843a386890a96145c47a878b0236009c4d6870d03ba566c5068995279a0c346db436b823603641b68a1481b3046c01389ad07560ea4a23871b0a9249c406c893306c63dc206cc023002a35b2013c0d9023612040138933074e0eac1ba8f71127a15220a8c72b11b20dbc44693cd080501fe298840508162b74a68402782a216442c0811b01b21adc18d88f5004e0074011858f0b120e9c1d483ab0d2214dc1c082d30b36108413b822700fe23d40a885370702166c201811b01b215242a9836b1269166e0f3943b0efe079ca9188d7133911268408eb080ff4a6c95a927d241a46ac8cb867301be0ebc1d885bd0c0e01fa1c0c3a707561c8408d84f086d71d841b741e78e060764a06415181b20e9c1d581510e42288c47a811b142a079c5168871146d0a3e28b94e32e19054606c8a3702a20d1406c8481127e23d408d8a1503ce28b44388a230a92529a0f3c0d9090224fc08d83a707520eacb888c4282a303644d28481127e175c47a836b07020544a718a370a2e155c3c481e7140a11242b288851122225441a862b0c8e26220f3c0d9090224fc1d483ab1886046c2cd84f082a3036451b80d9145a05442ac89a5090224fc2eb88f506d6046c50a83810f1214640f388851122206c44a832b051e20d4323c421061a20da147c01d0b122624113828f0a920dd48c741e78f1215940f389f28baf0ea41d586ff0e0a310c51645d38a7a14e450a44f587522ee4928840924b91206011801502ce028408d80d902ce154ca47440f8f4a01ca06cc02301b200541d58e370ff10fc61d483ab251e12b487841dd91ea046c1d383ab0c8d0686493908281b30c6c47a81a10f2a036451387891222075c1f884450ada222446281dd0247008c2c784210246100a1f8ca270e3623d41f8836d86da100a1f8c78912225dfc4fc95af112220d43338d5f12a9077647a8a270f12046c1d383ab2c6a13c43b887210cc256c44cc40d9901a068406c84210806008c18d858f024709dc011801510be0dc40ee80a10501036608d851b02a21c142ac8381074e07649e68885111621e497394331cde0fc443a97612eba5dfc05184450f5a03644f08971121a0aac43f8e5b00c6103c7eb40d98e0a05449e6888510f213d406c888b25ce222446285590f2a0e0447a811b074e0eac438848109e258d439086b90ebe23b44c890452f02269c2e985d710fe1f64033812290eb1c142ac8795070223d408d89f510e25e14360875e901b046c50687af875a27aa3afc789279a222444288c5112a3b9430f89ce8e6311f4a1b46478d7e1b04a74444b8c461894bc297612f01068647a811b074e0ea41d581a10c8e112c5088a31145221c450f84791019112e0d086472ec23c1c1c088f5089615643828731287625ecbad89150ebe0abc23288af2bba27aa398c7050ab25d84783838111ea0e9c1d4851b08c2159444687311136)))) (q (q (ReplayFast.packedGroup 6 0x574c49d43f182d60e9c1d5921907b63fa21b5c129004e54c431f9660840b1b14398416b8806543c0b583f1074e1094518878f2eb624540ea846b2e5e527c4ab82050cae17448e7952108ee018cbb0897b06d607e412b4205804e109448a972f080628c41f8846b2a1e07542778a0d09da286c0b588b3084e1efc51380cb08fa018c1024427916a20d445588b9080628c4a87816b07520eaca2389b527ba24e4a7193070a2e28dc1a48a98884b05ac1f883a7084a109c7e64425884a5d84201802709de05ac1d581410896174437c90bb14222434695897088970fc40b583a7239e109e2018478884b543c3c88403004e13b40b583f1074e108c5f2888b115e109450f89f70c46195c2e88477239d109601384ef02d60fc41d383ab084a27d42138fcd239e0504a0a4427880611ba212c16b07e2100c21183a7076e11bc8e44403804e13bc1d584ed02d60fc41d384032efe3f348e781410df242ec50689f5140e0edc22791c88807111401384ef2a1e05ac1f883a708e25d84201879117ca222c9738425121a25c443f806300da54842f98950884b0eb41f84403804e13bc1f883ad14190e562a9854b0e16598a1a8c66d00760d421c9c6cd076108160b583f1074e0eac7e883db239505aea87840307e208140b597612eda0e541c98027196a0ea41d582b1129e13b427784530156276c4a9895712a221bcbb1856d128622143668859084e1d643aa84d509a2069423e94cf2a2d100e01383f1040a05acbb08395072623dc48584ed049a092c4878915076e4a1c428420582d65d841ca839307e2009c36d8205258e100cb4a8a0109da5b142254403aec20fc496380271216245448c84ed2d8a4e0c487840311f908160b59761040a009a0b5c38f004e0fc4962975f09ea23e427689731952046ca95888510b210944b780ab076e109c30f816a884b109401344f5aebe4b141ca8393004e0fc415584ed121e24543d88425121512062568f648897268451894a9143d100ea5c944487e3100c01386db120e543c1c7802b2d2a589c4f783afaec20812015c02713d613bc4f0890703ae046ca0f8345075e018c1d584ed13c60ea401589f306920d344d4892f021a511c2a493948057241c0eb811b283e0d143c8856d075600ac4f294771c6e0fc2015c71b110a216448381d7023623bc11480270ece19c44d4896d005656a44f789dd084b18c4aa443af920e075408d87910ada0ebc44589dd25ce5d8443f896c8807009c00e8015120e01e44a689eb19ee3dac01384ef13c20c2c4c893cf02520b1431f89a907e34f2449743ed8f3217cc37e41518c4a05421d8c7932b750ebe0558457278256ba1b7c68d22450db66978d2c86d721fca2988d286cf205c3f043518956556a147d2e910fd0816319816b88e205aa0eec2ab27e905460fc829482471b34183411b88d218a206cc78327d901fe1aa9538804f009c0ee84452efe32da013c0d90236048c03f80d9004e23d408d85910b020ea41d582050d6e0a3c2a48553288e24d44da89bd0dfe1d843c4869102a24a5484084ad031e43da102c1dd040a0ddc08d83a707565c449d0428f87520eac94784ab2535081603f80d9004e0ea41d5828f251e0fc41d783b105b247f4102915a851f1cfc38d807f07520eac147924d25260ea41d5807f083641e40138023002a02840b38351104a1f946249158851f036439f871b00fe009c0118015075212b414790dd21ea106c81980a102ce0d4441287e51892428a147c0d907620ebc03f802707520b6414791ff040a457a147c41b00fe0a3c1d48d5520ad0a3e20d80d907620ebc03f8027075208146aa903e80ff036408d807f0247145c2408425051d01fe01383a9075601fca2389b502460eac1d494471c6e2d34385855f03ba0364013892b06ee4e8434481bf0f2a23d4011858f04fa09dc31993e70ef6174435c93b282470eac03f811b074e24f203fc0d9004e01fc1d6947680ff03643d7855903ba01fcbae81bd01460e9cbb080d9004e23d408d85910b02008c2c7801507561e242b2888511164b9c09186b70a9258d427886b90e42216c1b3809501420dbc4de9777120209dc4b38691112a075c064828b23550d9e1b584ab081a4252091c8f50f12159444488c503ba5d740de976106da0d9c09183818e1a0d949d0412383ba0e9cbb0802702360eac480896709e21c8409182ab13750db6bae81c30c62158c01388f5074e0eac35c86bf1b56139c4d7436782360e84201868911ea1e2401383a707561b9c371830d062217441b3844b13150d9e2c49017159e250a03fc1dd004e23d408d836d0f12159444488c5070226ac4fc807f0a961524bbd870d06ce1a24acd899307471b0418686e686cf1c341b393a080ff23d43c480d907462814348870100fd0e8e01389ab03ba1e5438683610e8d0e0647a87890aca222446283ed07020e8c4cc88f510f61e2406c811b0756152c2a4977b061a043437386891a4d0e8e01389b1004600541d483a301424a621d1c15706df0d8ca9f436d944e0fb44fe41dd83ba03641d689ee851f174c29b828f127d0dae1d483ab251e103484641dd81b2009c0ee836d06d60dbc21289b10a42166a1b5c36d03ba036401388f5023616442c086b706d626f21b7c51706da077406c83ab06de42ec1d1810d09e90e8e07a88f50f0e009c1d58e37169a) (q (ReplayFast.packedGroup 6 0x11d47e147a5816a43423bbc63328410cc607683308ebf167cb74475983aa5b0a398c12d169d1cae3c8967c8e0b0d84b2d46e78346379a364c1a31d3d1b0e0d18d628ce3068c7a1466783463cfa326c1a31cc5191e0d18ebc8c53068c76c4627834638a2303c1a31b5117de0d18f448baf068c79045d383463cea2cdc1a31e8d16460d18f048b1f002c143823127a516260e993c28b07075c54a45818f06520223ec78b0fd911d6122964888b31e2c77243098ed60c2222ac36d2222446c11c8fa68687052caa04323a82e4d3c14a432183463bd2087c1590a86043a179c46329f615aa178c15903b6386a176c7830ad908c6118847d0b02116423a423188fa0bcc11884550b1e115c22c891684630bcc23e823103da07a40f5954f265e0a6c3b8861f0eca1db448b80a3037a06d4a798343074a1e3448181d911fe23ec2ab832305e20ddc48f82ed06ea23ca176c70303b20e0c2ab814b1c8214d4442939710361eb4176832885e30e0c0f681e903d647cc8d182f1231908c6190823108fa07a40f5954f05361d940da8583074a25222c1c47d0642553c3b894f30eca160c9b7898c8b0711f417983210b1216440f581e92a9e1db43bb8765265e0e342c18dc513824e14bb184ed13951646aa781eb03d20a6c0da950a8b13553c0f581e9053606d43b28581074a2712190c2f303ae11f419082b7283e11f4179858906420adc0f681eb235a0c748cd432183d6163c22c83212a9e1dc4a79899f1dee0c3451c84ed13da5d8c50e458988fa0bcc2c481ed03d207acaa7932f05361db4ae389b68b1f16040f481eb265e27fa2c4c1d7056e507c191c1eb06430d1413e42f388fa16044fd8459145e188c2ae81ed03d207acaa7829b122611543b887650eda028c0de81b529e60d0c4cd89b305e60e944e842f3870607b40f481eb056e1e3c0ea91ad233645ec178c32106460bc4179936688b307a40f5932e846311f40f481eb265e11f42c0823108b2115448b845713fd11662c1858b045207a42fc947a846311f4114858103d227ec5178913056a11549a2912322f651ec03182310bee1ed49f889d088ab11f42c0845908aa244a22cc47d0b0211b422c89fa88ab11544844581816e18f4636447dac9625e423e8377130d11f62c48581124a5c2c4b4835d12ca579404a83f30fae11f2010c581004116262c089250a6625e2010c0212bc916061ba964a8a4314a4a3744f588c214cca0942f79c9e0bda23fc11505c511f60e9853511220362237c1ed03d60d849df42a38c6e0a8a147c28f2a55113e2e28253271d112e26b8dc088671bc437b877a884b063c210c0872871100e6738b3d0a52337a1f6cdc107cf5cf499043af896612b491843ab8c6633e21d4c5ab0b3a44a21d3c3a7082210148eb43a7a3a610248ef431f80161c4438a96d4855b074c0e881cf156905ae0e9853308c6026c54a414f919a0ab207fc5150a1e1c2c2a940dd97762bdc5ca93ad1781009e827841b23b1008eb8c97172e4e299200ac3db07b23ff2005d50f002a002c1f3800b2a1e1e3c00a816b00465d6c4f589152e5e0754b619419106222bc1f28656802b009c7b58023001619040b58027074e03fc77b80dd056e0d14bb0890708ee00549f086f91de103fe005816b0d9218a4212406b8b4e0eca00ac01500d5008e011862913d5008e005846708d6245200ac3db0805002e0058023004e005407f89ef04ae0ebc968411b8f324f9a07fc00b0046005412b92d12ec205ac1d3885c81bb4b14212401da0ca0f6482e4015804e002c2f989ef0df205ac1d580151a4e05040b583a707da260200ac027001617cc2778a108017002c00a801d00f205ac1d48fe508163fba035c16b074e03fc7f1400b8046009c27684ef084225644a1895312a2002c4ab40678c5656d2005c1210d8a156c1c1894d11d605ac1d483ab11ee5d8c035806703ae046c4a797612eba250405181bd0a56159c4448885110e21cc40987ad11721354269873105ee0be406e85bd08fe2554a238515169a251437f895f063e053c3c1955100164cb431387d8884300740118589044a10cc01384ef084227ac483862919ee3dac212c16b084510860b5806d084a2454486823503f623e42108de10a2e400a219c99100da23f2213c52b11c110960b583a707b6460a211c7912d19100e0b583a707c6485a1f8cfe307b23fb21b5c3db07ca487207fc3d71fcd008ea87836b004e13bc07f89eb13c2008c01381292a1e54c431f89a9125e0d1c20140238046213207fc023003a005403c80ff004e503c01193d109de04a4a8793872ec2009c0b583a7075654c41f88d270df221721f8c16b07e103fe013940f00464f44bb084ef279e04a4a8783a702d6050407f953105b226041f683f1941a27d449989ad068e4c7a1f6c4ab07e103fe0a0802b825218fa011c0272d8a543c1c780231cf600aa011c16b074e009c2f993e1088a1b349e7940f2a1e0e3cb6291b319523bdc1a281f907da03fc3cc825d028609f401386cd07160074011858f04ee0ce498e84330ef50dae4f7836b074e0eac390842302d6009c1d383ab09de050450896711a4e486437c83d92465108e01383a90756511c4dc8a3108460d141a48347147a4f2c49d442382d60e9c1d48ef71df6111421185172999100e0b595d286d704a4013816b09de28c4508863f06d6) (ReplayFast.packedGroup 6 0xb442ca4a1ba4860f6c7fb4a178bea1b1e3638772942b04ec0a181ca923b256448e4a139202072a508c0e5005128361c482cb134600a2505ca8f15920c345554a0980ea076c480819883df3a640f7450d8e1e1432503c7630ee21992091c123060e17042fa4a0595060a9455a433384fe0ccc1424a038b5239f2500c5a50b52443a4ffcac10556325a4fecc9b061a31724fdc6111aa127e689b91b70456461a4fbc5fd13eb1ed40a749f385562d924f8c233047e44524f7ca7915560a945304927a642503c2e085fa8037006400d80170bce249a284c509037d27b608a82e093d70ce414049e58e1e144a4f1c2a70562301a18fc389063e158228ec5350a3a2cea0afc15f02b600a24f0c6312b7127060208137027a268c4e080a102f21ff24eed341082610148ec412d825a03ca4edc469084527460da9450939f0e2c09481ca939b1e642f993e69397170c78f49c98f12075c0369702938b0e3409581db02aa21a40a2807712011c4e08281110b1d13a61fb871309d2110a13ac27502be51b24e0c0211346010446b80a08aa314ec2a849bd80b6015c0e549bb837a4d4c96b8635088126e61f282491c1d1226336848880e7012412883df005a01ca4dbd3b51d6612722e4c5a727d50f562e483d5092d26d64da84a50962441a4dad5d1221526ce04681ca93631c0c1a584e4913302ac31188988cef0a64af846758d6e26c433a86770cb619742b049b1ad521ada0dcc5a503e101760dc805c8b8f06e42e3491983722462219c1b9086526be0dc97148a0b06e428249ad83725d224d5c1b9141526a60dc92ee89ef06e427b49a7837256b24d2c1b9270905560dc8154934706e4aec467d837219f24d0c1b92d91267e0dc92c2933b06e4a00499983725b5a4cac1b91c15264e0dc8daa92e706e4a4849718372541a46ac1b92a2123260dc88c890eb06e4a4947fd83724df23fac1b911a91dee0dc938a81c306e40704773837221d2377c1b90ddd158e0dc93248ac306e43bd41cb8372072a2afcd6b1c3e3f522a8c77f2a39101e15282a71561071e0dc805d07a106e60dc8413082a36fc2028e891e6906e60dc84071b723a146b241b99cd626646f485630ffa06e425c8f3d12e63d2444b8e2a837326646f481b912e63d2425b85a700723b6c0e38773277a1b6c7b28f3d1c4e3afc182897101b6113c1758e64880f101c0dc8561028213c425185630ffa131425c855128ae37222a8d4571329101e0dc8407028215444c991170b46169c7bb45518372101c0a084ef0db615842af8551093219ac3fa89939cd637a23fad34b1cd63d222a8c5630ffa157c7ad8def0b4e47ac01c84b70e3615443fa440783721be46dc859d0282101c74289929337014c129942a933305040dc49978b0e15fc2fc41b98ac61ff40e381b9132e131c0a249978ac61ff40e3855f0c7e152a4cace47246e38c24c9c5630ffa445c79e8ec11c4e3d244c98ebe904f1f843d38826845f00bc1178d8c9327169c6ad49918b4e4e924c6c02f008e08bc039498b8326153a4b9c5630ffa13144b94989805e09143ae49878b8a17e24c1c51d15f125f62d48e8092f717642ee8afe92cb25945a1497987b2383a4bac31118d125ce37c93bc92e319ac336866f271a3b0a4b7c88b25ce25324b6c01700f1158e2b1841708123cd22b1c55f0ac64d5420b84191b7d0b0e36294dd12c6135433982c31b3d18ae29888e0852702ac31582ab052525a627f972c92cf58444558664838334fc0e0496596462ca24b1c6c5286d257e1a48efa92bb14c49cb49598d561a7c2ca49578f2a23d4332495585560ac45b44953816202d4466448981aa12b424449518f0a39fa4a7c4630a62504a4a6c1d7019124b6054892c9297073c29e89cc929338341cd49458a66525202ec05d1b15250e04d933a9283058c38b835d2b2d24fe0b187172a66127419f493d8a621d6a184d59b058a2174184493b880218343a3493983b64e6c0ca4937816a00a249ac37902b21514a9f493383ae4af2498c30d2bfd0d861b082710f9a1652178c54305e124be04f809d10a124b623681d727b124ae01d82451cb2516a493c5ed063e1c3c0b249258e161d0a48fc7010a3a225444280d8923b1dc43b286fc9233165446a85f4922f14c47384915a6ba57720cdc37b0335171e2e396ba8017002c7a7491380165392488c00b28e9243e00595f2921b002c67a490b8016322a387c00b0e1d24260058ad882bb002c0ae490780162b6a481c00b2d6d240600594a091ff002cb4348fd80165a22363c00b0d8d045e005811682ab002c0aa48fb8016512a47cc00b2da91e8600587a091ef002c70b48f580162a42367c00b0d9d23ce00595b291e3002cae748ef80162eda476c00b1d3923ae0058e9291cf002ca8c48d780165192466c00b29ed18ee005863a9193002ca6048b580164b72455c00b276d21ee005930c81c3002c070487580164d82438c00b26a1217e005934690bb002c971485b80164b82428c00b25c900a600580288b2b002c2ca484f8bb254f217bc82f1056204c40d82f6909b0a6413f430383da07a4181481783da07a49da41c187de38e411d8e10837f06fc0e0458183a61602406c1d31c6514861a685208ff31e14b9a47ed807a39723ebc6c1109d1ebe1158d2e8e831c2c3a041c983b2072203dc03b00f51eb62d6968488eb))) (q (ReplayFast.packedGroup 6 0x17e27dfc36905093ef6297852d16852c9615a8b249f4f055c7584b879b26138cabd4b83970e2e0c3d88b5c97830d245c44b5796ae2e5477b8bba970b579c2118b2896af2e145ca834917812d2e1a68c74964b0acc55a497b964a2d2c1a48b2c8ff725ec5ab85df15f90aa615487fa95cb2bfc5e88bd919222e32154cae505520ad45434ae5987a0a9c57247fb8ff62f527cec63b05413e362ee85d9173d38c610d8594863f1e6418f4907ac96241a0aac1db02a934262998d08939311a44e443a38f160e8a427c787109d244eaa7891292230084488490f8afa243a3f5c53d0fd5388625b8e2091d70084475487b804221ea704ce091c61347e3c38d1e8c6b074c99844e98c6a13a213ac0af04e93e263c493aa8ef707e43bd4f818ab6536a30cc7870c313dfe15a96768fd70d2ca69423d847a1faa473d58f11cd1e86b2587a09eef12ecac54f71887e125a7b5c2b108453d9671b8bd29eb754346848b44880b10148e9840d20a10b460ad82d09eaf0464a1c4f4fabb6268c3b486649b7f00846df497592ea313c1878cb095ef5c3c57b428f88d20a3a57bcaf717293d2e92b84b721bd2bde53282ab16c520365dd8bc1101a2bda4f7c9ef054e0ac46004f49807a25b4050433185c60cc4173496d801e25b27a3c65b0cba06fa7a2c41723bd331665387831989379e6f381e906013d0e13f832f04ed3cfe307827e9e7b0cdc13e4f3b9e76415420990509e77105420d91e29e6b3f9c120913687f70fec1fe8585002e088a197c27f065e0a12790c66904fd3c1e70791369e0b090c91548fbab1e23ea77fd21b07b63faa77ad27d07b6409a4bcd13b243625e491c4b559a122d5429b8b4496ef2efc5bb8b949ddb23f4518c37714613b961bb82808683102c91142d1ac960b441a04ee381da072a704c3ef045a08cc7044d919d5a106c6c84e319c620fba76dcaf317620d345c84b1b966a0c3c58d4ed988363fba769cf572cb12e3e5c78ed296e32dfc5b8830d17192e3eb3f834d068e2e3a769cb012d062bc2684c5390a7a3422767c2cb067520464088baa9d87339c59e8c9b2e962cf4a348c7c85a309c4168833e9d8316343078def0ac1320e1a38c829b7f22ac6df4bf797ee0fcc5864ebf972230040fd8c4a9d7b3af47c0840b1f153af620d840d20213ac604682769d3f033c9d24e9da89e153a3d7c531166e14cc58b87af16012cde2988533166d3a663c18add0ad53a4e47f85608da71b4c2b0400b8f32002a2c0c34b0b013a262f1948b28b53a161b6911b1f5208d48894e818f2a1d1a3d7c2a508450db61b687af048208fc7df4e31aea63a424fcc08f07f927c64fc89f11c612b065608725130139ee27d85489ce30d3477b4e6f91fa1be49d04e6b8e1a4e82732c6f905cd398e08881050051397697c9308923b18b4317891c9cb307e4110877b87de1dea42ecbb1175614d4579450f82ba143a049c1bb0126217257cc51b0a662be271bc5311c6d393e0ae96ea97870b4c16e4b398a6a2ce25bcc2c5287920465bc8b6917862ed422388109c8f14cc2958af69c732e6c5e88b8915f61e2c69d455f8abe546a35bc9a10d6d38de29e8afa9c67144c28a84b926fd38c6891917b045a46da096c2c7025938ae27695ec9c5300bc7694c8b8966322a576caff15da0c345784e27ac520f8c1f08fec9c4b15ec2c386b690a3214442e8dee9c371dc49904e1787fe41fa708d019048a45a2706cb912b7a2eaa705c799001653ac33086fd0c5a25626fccbd32b7a2e82492c9250aa52df65be8ba1061a2f626f7c5c10db137a67d383db223d1a0e34182de88072d442014405882a10148274de7969a0c126f2c4792a05372613c829c9b8b1e249d795269b7f184c2ca4d8b9b1609526dcc7870dd5347e3c4877f1a3d36de7ee83db23f136ae2d385ab0b4645da6d4c0870885363629794589b1717144cf48f3822223ca6bcc30d17bd35b614c82549ad743ac1ed8f9e98d31b5c3674563871215842b18c689ab71dac6ad4d659fde0f6c90f4d6389563d2a6adc613169935666ac93db07ae45426aac7950cc134fe33e937e9a6b01741e94d2f937a087a39ec77b133d1b9636086e48e6f1cdc39e4d2d836a1c4c9794d29969a158267dc9590df933de02b8224945b005c5164cf59efe0f948394cb78aa6153c25c9446996b2e445d8973f175532a618693ac991712dc95c49b5896626d2636c9b5096e4e9a634c7110b2928b60068a2c8da73ef4369859498bb069c0b54ad590b6550a549caaf15aa0c345494c578e2a1652621d07507b63e3239ec73d0ac12f9620690f4977340dc2059032976f12cc25b923c96cb12c48694b4fa1d20f6c7ce4b4d8daa1b442ca460d8c1a158259dc95905c52c8e2c686d89437286c1f183d71fe52b6e47f874695b306d40e1871302892b067f083db24252a667be83db20b92a5604480b89523076c0ca47798ed21de43304a8bacd6494c1ec9242947f40a41f283d92011287e09c813f0395005600a8a1e947b501c830485590aa5b4c6a24a3bacaa419251cc66920fd0ec6518876b076128deb2581bd036a045c0ca4a33ac961e543d0866081ff03fc2a54a318d5228be3c98742945b00644814a2b837a28a60da8198944f1dac3b086fc944706240c081ca94432aac2318c9a943f49241f28ff2943b076c4344a17871a0a642e28a1685a3) (q (ReplayFast.packedGroup 6 0x25a23d7c517088a02543d7974d1c73159c4b489eb2c2e2bac716c2ab148127aeba18a5c92d35d0452f47af9bf245e471c44e5a3b647448af8e2d1e122e6a184ceb30612557c00b8d50840f20444e892f52a96196c32e82070f5e13941bb957f1022196c32e919706ba274497a954b2b3e25a42e085c3132a27ac171496984aa5b4492184f72ada0db400f8b771e86376c4da44e586ba0ddcabf89d104aa21f4b6884eb1bde158437f87192306490c2e184e512d2441a272c3450d120db457684e52ca52d5e7e983db23991ebeabf88110cba0954170899513a24bd4b68865b0f5e0b72272c4e516f91ebe3d784f7003e56aa3d7c33904f9081e408957f04aa552c32d865d088a081c1bb835d0f5e465c171956d06da349c5ab47af840e20444e892f52afe0954b68865b0cba460c92185c305c6204412a837713a24bd4aa58445098a0db465a8eff0f5e3d92921c8cb05c5460e1ae84f70022007c8c14207902255fc12a865d040e0b842e085c3132a0b744f5d6352ada1c5c4eb42e191960b9a103c25505ba55fc408865b0cba0b842758def0ac2274497a96d113d60a0419c820693d72044b68957f09d6196c32e82e11bde15844f589d11bea11c427b84430e2e4cd24f5c65b0cba557c0068017003202844f584f6a0630f6c818523d90be1d0a479c4dd0885017609f8a1f038e017405888f28f431e543d08664a4731e5456d523395b24bd2912c3752449018642d8060a447043490e4f4f969a4c82408c811020a04448a8922310220434a1c813f02723d3a408c9d125ea2044911c27f050a0d745a8d57b20fd2046010921d1bea255c4e892f5273609541b6954b140e5a2c99096d110fa51542d688cb1c4a22ac2e184eb098a488c25d9227157a20449a1851116a24034915c3db24d52dd6a218b968dcb2e445d78b7517622bcc3728ba4a44f2e4476d885d13de595a912c10d1271488e220895313a1487604f809d2437216c9c349b3811226ca874c87521d13eb61eb83e31f590fc651f841b19e90c561e683cf0b0a0c521d4d64f07510dae1b583f0a433127469352178826420c256903495b7008456d51fd91fe4c4a282c4d90a093e561eb8f94a3f31e648ecd5150cc146f621681ca95bb1e0c56e80d8a35729c452f834914b9081e10384f6a22b0ce488a51a189c615228cfd1bf082e153c8dd4f3f8f3200844b98f3f11f118263049334826704cc8ec518b86ba2f828c2d24b081649528bcd39f01b246ac52f500b87ae402a341c6831ce936a60408da8a12b3f3c89189b923c13a2605d840d1fc90ea68bc91bd22360ea42dc8e8892bf29ac52f8a7112be29722c0ca6b148229c42c08a5ca02f024480b423daef2461491f918b1fde468484a823ca30b47cc84a840b244a46148cf823d851208f28f9c40b1fc947ae0c79438a3d3297c77b8a6aa3b7297c53594c914e1476605a961e976f297c520834d14e12d965db8b6521b1475e76c8f7ca3ab14c474c51d388be116c53540938386024a170c97313420b828e5c59d0479419e8338419083648ea833d067082e418a8e0d5051ba25a6a8dcc4c70aa546ce2a98510868346cc20b8340a36748ec2049226a3575cc45bf51a9898e131417349838a6a260a451c2ab061a2d6a100ced30c8227bc5b08b751f9245e48de8201212a00c402388a30bc51a8635086af0b292bd657a944915d5468e4d180a0a30f008442f966293df27bc8c349f393e62e5a8cdd1871f19465e4d08d14a31f09c459546138c2602822e5d6d1276a0b5413e85cb0509463613885949ceb0b7c73a82e6a30f5d4453045cb84f2276478043099d6600842e583d329c2003400b8d4106120dd454b518381423d0a8bfc10901c1457e5cf82ab16d9184e04382730c25456e11f824b1f6145463198912a2770c4467241a9ad4206a2894cb1117f20d1c60550d1a5f207ca1b3c01921a10c6618c836703e5447e20491d8a22b183c38c411982320b9a2e5d6d30b95444e6e089d8a2235bec5375107888611c269ac5c31a6943d6a2086349ea71104742c0b5285511568918fcf048a46da1b6c4551d0a0db47a94dcb932a16522e5ceb3079a372c2e58306a1d729842318baaa1d352142ca50d1802e05944de50bb883e11da84ac59d0b4648fa34ec0e905a51a5e34e85710d2d3dc67b893d480e301240385081937a50aa83ac4c50aa541ce5e8846d14dd4176ae2839d1a3b56fc68e4c89993e176c64e497b991225ec659834b18ed415e5d88b9106922e02644c97b069a0d1c6444f399e72415a0c5c18b0306072a0c3c735132905fe0c3817f0395356e3b88d5aa0675c1c0504ee380724fa2074c0e91dc53e36707911a98db1acc17349b5936a31b25f2cf8d20652ee65dc841b17c941561a695bca0a718242005009a012105c20c9054a01347bc20d9052804f4024013505799724102306c3572af51826304860c911f5784447449b89f2126a126c24d047e459a828d12323ca57dc85c4f059e0a44da827c43d0876540c0da81c326ad4116a708d50a07f14cc5a14f8d8bbe3e3466050339f1a2e72730c4291cc23aa2694c38b1a5140a6a818a38a02f5c7c5c350098816103482a488f911e158219bc3372aca0b4a801cc9116fd38c61368e309fdb0ddc1d84fe38d9a239a7eac6d528593f4604882809f872ec45c08bab13622bca2fcc5850afa) (ReplayFast.packedGroup 6 0x1d5432a4cad8b1e0a6a641c29911d931ce0e9856c98cb4b242328461158925be43d84968acb25bc2b24c59928a2db25bbcaff013629ba5b8cb7716e22b1c1598aaa97ef4fdc6c9874a9783325466a82b7157d2ed601880391f1d1b1e0f5821105321b1a5c1c09d013e00a25bec1f907de45fa5bbca6117220adc5d6443d887a10ec05a964096e30ad41588c9c90f74fdcb69887b2d4e0a6a5b3c1bd036a06525a5c7b3224647841248fce93af163c960496592ca275c5a5831b069625925b0c497043e22fc02b844296af383c8524b219a3e1e0c3c68d22926f02c449b4b1b89d6370257ac0e909ed2b5e40791bc949f2abc56b834d149d2bb66478cbd068e2d4a572cffb07ca496a51dce0f228927f629c85371601275e6418ca093632f4c5e08b9a92d337444eb833d06761a0498847c581de599a3d7c09b018d1de618d834e8eeb00d482046838ed61dc43ba86d28a9b103420d929c8a2b2b8404d8b5282ab08640aa44e5858a2de43b5833c82ab04a40aa9386863f235c9c3417b82f64e6a184d21d127108061aa879a81bb4a04791405d80ba47e402e80211dda48cc02e85f306da037413f825f2a960c2422286f30042196c18f80d90a2a13bc27282011b2113963798021063e09fc14286f91352183c79f91891d621394171451597562e045d88c9115e50c263cc92f705c328e413f40dd80ba0084776836d012a01742f984ed2a96037436d80210a2a0e341f781b700020b84a2d87e510321f146a583db1d720364184451580ba1bcc28a865b0f32158402e85e7004217b438785f30de6145432d831f088a0db404a86f909de13b4aa5940f01b21a0c5c783090a9a372417087af2c9a2d5cba68b8f2ca21de42b3888712d21f444f582ab17ee1d9c5b347af95ee1ebc5dd451586da01742f984ef2a961e6433292f7263638ac17082011f990b8601080d9244d081e387851484030eb457b40dd81ba096caa5820101bb081c13f828501ba0d74082811122a255ec98b40dd8042036406e420180ba1e64100420780ba1e64aa58255040e08069f3805d0f32503c33082010c6238ac1b5420780ba1be4b18805d09de037410383770842154c1a04207840e037602e82550df213bc276954b05c20db41bb82e324320372170c05d0be6179c170405d8042036402e40bd93fa339202ec05d017a26063318795130125264a48aec92eb25d45bb4983ab9a4e6a4c0c7c308e12546666830d18b1200e2559228847b2bc404d8a5e817b01744a8954b04b6260405e823d130644445be8aed23a6594c71b8e410136221c67a93fd0fa211c44a5842916e232dc401498380ba3eda4c0c0bd00ba096caa5823d1da6593c7138a3b06d611c48ed84291d1102f602e895104b6552c80380bc92a353ac99040bd80ba096caa5823d0c823b4c5d78bb115e62e4476d8a610efe026c05e90651efa411c73f91ca92932c6c188830b164124ce58e830d168121d62a689b4900742441f28f868ef32904b0b8a5c87532aec29a8a48847b01743bc823d0f2a0174010837d91ea198211ec9d12736552c02e825b012a3edc11e866325ea5a64a75844526422df457688752ca644440e786350a6a221c44587d125ce4cac5b88b2b16321a241d4837d11462d7c5b980a90d8203141f28dc48753224441a888b25ce390c401423d80ba3edc4e8954b04b608f404a83a90cc64bd44f7837d06d60ed422291db2e8a24cc5f6888511162164973972b15ea396c9d68b6e875301747db8641075124ce214834090eb2e4476d8bb114c225445b04811995a31941868d068f5f56f4b368c772c2e2cb211ec05d047a1de6a1c808101061de450f423d8a2e025402e939b0f5e0d1413c825b2a96198cb4c94eb0abe1114990823d15da594cb0b8b2b16e108f6331855f29d65a644e892f52a96096c13c8d412afe4e6c320823d08561cdc83a97131a4e466c238842906d508f674e823d0e6e59e41b547af80ba1ebc331842b1aaa41d4173480d87ee2d323d7c05d27361ebc331480396be381c52f47af88e21c6631896990cc21e5474e46e58f123b44371c7890dc5172e43a918d21d1144ea70880289cb022450f4187830e232a1bed15f14dd0c266a0955e80bb008402e80d9a446489202ec81104aa552c2e880d9022a041408891510b960c241a2837706ba0b6c1b686e506fa170c02e437d81ea11141be8af70a26476c4c084e522be1d4c36087af0d2231ca289caed22222df4b298b7122be1a444d844e5a3b61394b2881d517350df68e88df915da594c5b88b770a5a052c3c1858880bb21f425e85fb022a5b44aa5844500420df437f876f0e3201740a38eb10a1609fc04a880d0a26476cbbc915f2e8a1ebe4998ef71741144e5768d8d2ca50df627884dd0cb619742b08f4706fa14442898af72c9a358c7b34513888a467c6fc8ea71306594a1bec54d06fa1452184c0d9050a081eb7a943881b3204412a96d12a96196c222939b13a24bd410393b51d664c8416292f3124e0af43b585c1039a16b4b3182e109e20db41a2922706121ebc2668da30a2655ec13f809501b22e6c5b48bd114d6329c73f40d981b238e471b8533160103666fc95bd0a6225a406c47af888a145c25c87af04fe097cabd8ae50a2a110c65389492e9a159c5c1888510364c9ca418bcc92933bfc5cd8b6912922ed277fc5672b7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d240c782e68db31ce439989a11b95030e0ea80c288df0e2c72c805c825b04b4238837b0f41066eb4593a0825b0dec1428ed10336151c28b86310f2a4ce4a1f837b2c961c6c0b38095013e02740c08189009611bc9d089950ac21bbc2d689a110a216542fd8a230c0208a44b3842d016e24dc09686d70e7a24dc06780a30c82017403186d90e8e16ac01d8e691a42435a3a3d135081644fa36cc6d9075a282c80d80bc8db3204480d8a92825b1b6424c812c88df3b440cd8095009606240c0809d0c620decb25870d0e12563423781cb088624bc69a446f816e56aa0cdc6310f2a4ce41bd964b0e921d1c0cd85ad10be11bc2e18a2b08853b463ca837b2c963cc47768f230e8e2b6c47e8285013e06140bc899d1da13cc61bd8749031e0a12776c18f1b053b462d68da5a77601726cbc37911e134862d290d094cb3bb4b674a63807a26724afc937143d04ce0998472913701d446b46b78b5a158447f86b690c3259476193972ead08d611a934486df09341b7482d83f253823bbc20d0eee1cc4696858f80ee163a40ac8150f1a504240acbcf0f0e2f42133c60504cd1d065e98b8915f619264168e4283ff3cc40ff8da486fb0bac15f435f8d661d021acc4171b2d0c0e97480c6815b02b48fc8a6e815b0c0c53280ad09d6299a181c6db14d653ac181954b14be4444a1e82c514ba079c4c08a708607128c36d8663088a53acaa591e9068a28cc7688d2116f2257a056c021015a29c43ca837c815b02b45378a6b0f121afc2ad8663088a53acb4c871b06b2192452f946711122214409881b06be298c2988303222250f45bc82bd14ba46aca4195512b7a097c14593f714b10d7ea5a86628607476c1af895e815b1e649f38a590cc218c453180ad0c5a187c0058663088a29849ef830314b50d663198a59070a1d9430f8a710cc65a6440a8359148253648a2481594de18c4531861f10c10d6653786bf0efe156c40a889b0e0629741ac835f82ae29bcacd835f14b6444419f81212731451653786bf14be1e143198a59070a18c4531862f0c3e156ca75915b228a226c888870328d6569a8adc63114c6187c3318861888a21dc430935914c145163318445229620cc4309449076e298288ac5c3292d441e2628a9ca1d300bca9a50918df219d2847c011003201e205cc04f017130561558c1c93ff27fc60a506597022bcc53087eb1761293e52782ab185a0d34585504f899a58d2823c38306fe312a0f7c0cf03dd139e3de843f0a0a139a815caab069a2b2a0b8c1cf013605c25bacb7516e5400e5ce8de1179d3f7657890031741381e3818e069b23423c2069292894f129c6c8427584ea00a27edc973222a1582105c5b9041520364068d5a924b24942a54fd5896243ea7e0d57123411d0e3b2876d0e8508d611a8fc09f6f0c047ea943c8b8f171c1e9451f8a3e2bfa7d6d19323c208ec8bd4f9d9db638327c5d02d07b64a0a7c0c5cd2c691ba62ec86e89b1712741714d179a2e4c12687cd8b04b906fe39c8733037d31ae6598c6b061a343a62dcc9518b60c3466b4f6599da32841868c629eb722ec97e43af875e434a4cfc1f907de4bcc9cd899e9e8f1be42fe4f439d66503c2784f3f967a56f459446838d06139a79ac3cf17ed3ca61ed90e69e471da4a614d71806235c2789cd9324e127e628089f89e131c9451f4c8997ca3222783c1c301e624da782c27104f93bfe2098f8a9def3f7420b8fda9ddb105c20590f086df47841b791c89da70834a704e338a9235246a384d71c653b46535852d14e10a769fc8cf705393b0608a810d0aa53ae66118b2f0d224afa679c5570ab61574679445588aa3ac68ad8f34849b3ac41268f049d6347848918247236d317662e8e669d130a9c6074e378ef6089a168c01f05a209da10ec21d11cd36ee71b8e89160129fe2038a7e9a43296c5328a6b14be29c453791110d8207646dd4b59a9da2d642998d209d1314cc5e94a95852e2a5271cd70905cd283640c83168bcb49ac80a91650bca4aa2181c3031419082611b82089c4f3eb47894a578a66295a6e7c66923810cde046833699f700847ce47978f1a373a2c5c715231d0d6e1ad87968017162c005490f8042243a508c1ed14210b0e09082c295ab1e3479445938b262b5250bc1e9142d24562358914923f156448f460b8c163b02506c6cd19f524ee0f68a0c8ceb16b433a446f810e24ea1b0c46f06c1381e1c18f8098a7314cb2946fd8f261bf228fcbcb0a3e2f42154d4ad055137e60b691c28da3161c36895a69ba318ec9604d1b895658f2401cf07100648ba47dd4f904321dc447d4d19855e2a7a070c1f907de0382341c7630d05149e5a985271a3127f64fe8f5a969314ccbb34b2d83ae540258fcb1f16920c3459648f782522d3447b4aa986220c3c5464a578a7a346a25ad36b148e2aa41a38a568953250c41944a7895212d425390f896c30adcb17443f8f7a1d2c5b0443d887e125c21e4c659b0e31926e4d0a522c612bc8b54cc3a18a330c5eb4d9189524a8c25790fa8953440495384a92559320e1078c829b1b083c4764d63a48e0f6492d4c3590f6380a597cc35165d21ee9fb887a879f5ae405980b7079d352eb4e91ec90f721ecb69857b2055348e1a38c849a37149c68d4235846a08ac7d84cf5aaf6413a514c441137628a2030c061005132deb8d957a8cab) (ReplayFast.packedGroup 6 0x27fc62581350716559c12e8d5b28c217bc48c8c752882328274bd60d050a32841ae8dff9bfe18d2748c0950b063a3e03180d89c1302542c14dffa88231d248ec021183227bcaa485f3123937be0868a979e1e0b74490883b0afa2a5cb024ddb825a260212dcec904b5305626e83ce9403135c1e748d5a9c211c2438d6ab04b9202601780371f3118e631c87890f16326a31ccce50f22327a24fcc9b08da327221dc5ab0b3a459a1e5c63908760f2c2e185cf093e41fa396ce6305cd127e01e8e9687c3095c84743dfa9c2173ca8143d1ab1213e42c69577093e376c46a43c18c9642ec12741f588523aa2023c04703ea319488041f588f2011e1e88047215501662148470808f07d47d0910f1bfe104c205910121ee011c1f283db221a43b42e191152b323c7c02c8d4102fe09f2023d0c1221e07d47d0841322022804120802f03e6102c87b842b010e1f7c97687a31bfe105c885958d07be443432e856107c242bc02383c121da4454a5e8059144635021e0c5bd078237c474743e1a182280488781f51f42090401781f3081643dc2099101082e442c1ef910d0fce1edc1f79115263243b21efc1f51f4219041ef8def2b0a43b20fac80903ea43b4114969f1c123a420fac72d221a42ac2cf8dff101243b47049039007a305488581f507c244042388143027610c451191a283eb07d41e8ce09207107d6855803b0e5a443402a80210c8237fc01e81f50fc21e9c2f185b107a20f4c0958ea72202050c21889a310e2468a404d0ab0e5a443432090c1048700ec2cf824303ea522cb09424f8b3a093c40492f12c253bbe0438021007a5bc442d8a229dc3014c03c4ec5945a01e2747c41f1d1d3ab64f7915116e13a9e209910e9d2300f481c4e8f8cd242ca396d10f0e5a104c8804e87886e288cb78472d88f2443c3968ea5083640e2396d10f1d0e197432d90c1221e3a3c87690af1d22168c855896d0b7a0134860822b00761cb414382892166184458c82769d2316f40268dff045217a42f790ab21b2516c20587df21ee4bb44ea8df105d642cc03e897327393a3e8878a251d0f102c87b4def9bde42ba704c41b221d37be2cf83e5045d305620b910e9413282429e85311679282681f8ce687df07e41f78d4100ae016c51149c184ae1dec5674001800201040c783068ed30d2460a404b8002012a270c4e102764bcc6f7429fa7f20a7c3a2cd5b044d18de81283db24f511be8d383db1f8d04c60988300870f105c88f42bf8c6e2822132c0010082043418341c1800227020dbcb3316c22922000c001031e06dc1bb91b8836f02540db81c105bd00060008ea7082e3ab2000c095000206dc23781c107de0e2c1c683870e8a099415f84b100fa3bbc17588d0857f02540db846f03820e341c3847f1845099613c83ef00f61f7c3f9803b1c1202540db81c11ece3b1474382891ec21814770826505d6002415f474583823a3c2378ef91ece1da43b78745071a0e1c59787251ec13a3e1c3838d08de1da40e0876f0e8a586c2988b2e83830e341c38f47038211bc0a78e9088df05047a3876f0ed20e3423741c182823d1c7a781c1021a0b6c16c83ef03f20e341c38e8f1d2b01740a74e8f87de0e241c583871d1e3a54175965f16e53d3e7a3876f0ed20e340a086f908de17f27a3c3ef03f2558a68fd59d04ed329e653943f1a3d392e10a8f4e9b9f57bc2d68679115526ae0ed802106c654249d1809f10b5149628d852517a502d608684ef09da055c0ed802106c654249d181991f82027c24e885b135602d46e794470a92392c05c89d0816b00840ed83632746542404f885b135613bc0ab81991f8202d449d485f812a031a038ce0f1f5244cc038914085fb03a434e885f05fa268a5a6c7cd1699379e16486d08ee7183c78f87730e1e3f6c6f34adf964a2b7a467d4ab119d1a6633686989cdf592c737489b91360ec2798d6f50d9d3c8e55f846319a5356e2f4825c860f04fc09c91a28127024c6ad83068b9312dc2e44eed848a04026c0c3e11b013b462d69554914f03544534da59b4a17f23a8c5a9005e09140f9407d80fa48142099210891b08b473e407da35e1d448c0913100fa1f7c03d407d9da248047769131242216943a8918104561fcc97688631b3e47ecacc8429233a00ec302807d04ca416c002800926aa1cb427983150aea133c24684d724113bb69088eed0836416a776c75123020a248ce8ed1240209e480b4ed1881648423a8c751241e46bc768864b24213b469089131235e1d4490782430b3e516c3f087a70816584c90091fb0826561490247518ea2416c20d92108ea33b4416f91af1dda484489882411c1e102c20b84a3240248340c984251bea1d44a11858d2b113bb61ed91fb00be17141e982df260a09e461a4ed19fbe3a961298dcb80a6209e01e807887bf167c124881f07be209a6c1cdc1260a30d269ac4f91b25023e0478a14945316b437c84c50db23452504c70928991ffe3ff936893a718ecaf849678e863552497c29704f904b609696309137592c3c985eb0be248f242fc02904260b4a39ec1031d4904b637c960d025a57bc63785ad06f6592c04a873d031e012c36c473d825a16b42fa85c50e7a09541bd964b025a1cf442f809f1411217e2d685f50b8a027444d825490a328a49a1473d825a3d1c39e47a18ec6274a39ecd8306f6)) (q (ReplayFast.packedGroup 6 0x43840268c571f26438c325824321b6173c0fa871080f7315c7c9804d00a6592c129896d1c2a1cb2026d0ad21c642dc11990e10b72013486d909f00f6102c3ef87e121ba1fcc97687a704123604858959921bd0136871864b046e0f640268e310b3a0a2444f90b10f462284205841f0cd24372119d0b7215a315c7c990c90466427c03d87df25da38cc16890db067249b472443398096438c85b909f00f61f7c86d804d0b7a4324119841321be4bb46f890b113aa0bac8618585050a3c0419c89951d4f197423c4e49a13e438c85b90c90466104c86f807b0fbe4bb44ea82eb218601342de8df1216239246da84789c93012c87180c107ae437c23c84710c6219742058973273a4372168cc571f2642b485b90c90466427c03d87df25da38cc93685c318ae3e4c871827d050a5bd4b7782d10c221c4620590dc85a3592c2ca82770e220b42719d0ad050e53846cf8ed721b5315e84f803121c642dc209824121be516c3f387b718ae438c205805921b938c6985859c9c530f6c0604c579e82436a08cc6ad02310856b2586cd13b25dbcae582150d561a7c62b48cf80ea05120d4c63103525d6219dc269067606f44674d4780ea01dc0af4cad841e32b23b7d6f518aa0a12217d1e10b6e47221c6d47908f107fe2d2822e809707fc04a804a871301d403b802883ff0e241c68be103fd0d4e33c84bc81ff1314238842f01fe13c437c86f706a503fe262805909ae11c421784dd037e03fc2188479143a1dbc7248d470e7e01740a096bd152106fe0df8d489ba31dc4238842f2c6932a626b8694983b40948f780bb2125126e26b849a90c312e41e8449b8972126c00f93908807100c4304ba581aa3d6a55fcc95174a0ac455f47d7854e303c5ee87d7181530666088ba1054e2aea590cb210ad52f7e0e880d68e471c8c1f18f288e473e547cc45a18b4212c4391869a90132024852802d1f611fbe3f7863708363e1a5c2c6250529208e91c85ef0db2208a506c5872ab208924e9c1931709202e45488e88e331694405454d82ce03ea27ec2e9141913ee1748226872b55a40038e2881f3102c07c854d20f903e62099289082e4a5c4e990f300720e540b3915d18921f7c3f387a30f925be407d80f9253e128c1d684ad000e033c948971d0cf21a5498384fb1c66133c93294b5077d0e5620b929708264a244e990f30b46457427e929f112e4a4423c84b9072913f626290750a961ce43998c490fce1f245ef9117252213f438c4bdf898a3cac1d6847108f2560431880d50866158494884d909e11c66238871908f12e1639f907493a7063c0208f2b060d1fde3fb87568b971aa42e548f783d6274a2cec59d2c25205e40b88f686b3104c1ac4a95871e030239ec1250e790fe605883f882b7056c767433780ae2a52076c0ed066d2cb6112858703d215ec6e8821e965707645964ad5970a3cfa161c2c32a4928ee0eb8ad493df4ca482e46c7871a1b1a282c5051a7d061e39d818691470c44451495d8836485a48fc783123d06a62e181a89047592c91e476983d638c23b0c1630e2e2caa3a2c465089a332a2e5c3771135030660c89ef018204d62f991f8818330642e587950ec604d4b0a80c10e8a0aac565876114961da429a81d916f250f455082bd104639323b4c1350e8a0aac3b08a4b1832172c3ca8acb2c2a282c9d647618ec230642e58795026a1d141558acb0ec627bcb0a802106ea5814b7a809f0d9e14c45058efa8ec330642e58795026a1d141558acb13de00841a2834d06925bd41428a4b0ec22a823a2cc190b961e544f78135004229e460e8745068a1da41a696f5050a2fcc5848761813e4b3c165802900ea03623a2cc190b961e5460e8a790ec627bc09a9615018200843a28b0906ea5814b7a809f0d9e118c6bc895c8e8b172c3b087630e8a2fcc1ae8a3b2b962f7a51dc1352c2a30642e58795183a32a40604745826a585453c80c10f164b7a2e5c9ef026a5854060878b18325c0401087450556172c5848661147630741c58bf31d2f052c1a38e66947727bc60c97010cc217bc09a87450556172c5848665088a58540608021069a14d4720939728820c345f98bdf06ba3c1447b49ff834e399a456c8ad1d31172e09a83750e8a0aac60c89ef2e02008433089ff17e6055c2e549ff826a58543a282ab1832376c60e89ef0a620dd406082290ed2079c60991a914751d1660c8745154227fc74b8ddb15953a5e09a961506ea03044f781e7157e3a46b1884c511e127fe3a28aa1183227bcb808665088a04d4b0a81d901821e2c525814b068e27fc5658d5b8a6a2b6e7208c91110e097c3e8977304fd27feb06837714662b6c04a851703891d1660c89ef2e021994222802106ba1d1452589ff071628ca4ffc1352c2a0d744f78021159640ac29a939714162476490960913b2084c731474586ba30644f797010042055c33085cb8bde17a42e5438b8bde0e241b2838115b63c1436c4135993624740608c01155602a460c80210f12118c09a8b291bb632842988e912c0904d648e80c11556118c5f6878903ae30040548c1913de14cc04d816b00c604d41c58c752882585c6508345146617442f785e90dca1a248c3438b82ce27bc60c8aab1d2e350448e80c10f123004054816b00c60d74b7a943912421d1412a413593de24740608aab1832008435c86bf0d82) (q (ReplayFast.packedGroup 6 0x2f8c9738129281e1b345bc80c701962fd4b1f809501460d2406c96af123230b44cd86fd19f206fa3e1c7b508a51c1e3838be31826114c53e891d18521e642f98c2709da3094bb187c3183d247661384530f6a29f460282fd123a02d458596dd0b9630b2383c45314fa309c3da8c050e0e30a410a82fd123b2fd422987b5180a0d24b1f8c2d10b31aa4b18470788a6309c3da8c050f2229f4609846909da549c61288852a92216430f8631183e02aca024653ae02199222cc5350e21114e53e8459183e304c2298c2b0462309c3c481d70ada224441a86532a9630146af8b63149e5c044b58c2d123a2c2cb18810d06ea1c1c2f78e38923b29f41188e7128fa0c345fa8be306ba24724b5cc13184e29f41188ad70ffa174447f86b912d63712527cc0514fa114c3c481d70ada222c97380ab13b62534750830d00c62f8c015809b1615194e6158c130ca6309a22ccc131856309c22c8653ae16194a41bc36905cd194e61485d914fa1e24a93888b115e2224462846918463014ade96c10ca611f41a286890e4a2f8c61687a116f258c4b1f4459984e304c53e8c2b0f12549c44888351112231423482310c62552c6028d5f16c62a5c5f1830d08b20e8cb4788370ba21a2456b9631149d2a5e6138c1314fa30ac3c49527112220d4aa58c051abe2d8c54b8aad14fa1e24a938891106a30146af8b6300c611a411895bd017603641c5825d161630b42f7947d2c76205c5fa81470b152a5e6138c2b14fa30146af8b630f1208c45568c5d161604341c58375152d2ab61188aad16160d341c58c2c955b0d146ed8dee94c71ac435188ea91b71e0446d47098e121cd4a4c432982960ca2522c43712310f4634487488097012c1e848618096218234ec04b0d391dce0258772853f012c14f4a2980963bba511c04b1d0d0c1e0258306811f012c04749b3809626ca36cc04b0db1287e0258a62943b012c51446b780961ada50ac04b2121171e02585c689cf012c27349fd80963f6a4dec04b1a1d26b602591a2934f012c57a450580961412304c04b0c11061e0258186934b012c8cb49a38096288a4d0c04b210126760258d3e86cf012c1b349958096414a074c04b01d1062e025818a82ff012c0bf488f8096223a305c04b0c151b4e02586d28e6f012c39b49738096287a48cc04b1429240e0258d2e91ef012c50e48c9809626f233ac04b0ce9071e02581c690df012c48c4433809610ca434c04b135913de02584f68feb012c4d347b1809626923a6c04b134519f6025867c8def012c4d046f180962672377c04b10d1179602589948acf012c4b9456180962322268c04b0fe90f7e02586ee876f012c2b041cb8096072a17ec2b708da56f20fdc04b0f2a1c2c4ca40678f324bdc0338a4508be113464940678f324bdc331941d0be6019c17e80670042198c2f687990cca22ac97b941d0be65a2c1db95591cb22f7427681fa876f179403386630f324bdc2f983df1736075c2f98b9309da2e5c1db97650f622164437874d110a13bc2688567094a2e522f2c0210cc617b43cc8665115650742f9968b0182556472c8ebf22f50f7e153806d1f9d0bf676b899b09da503c0fd8b7318a22f746258c4d054e0edc8e441fb83f630046038c0b2ec6300a0fdc2fd03f62e4c5cd9763172107ee15381fa85fb2e5c4f181fb83f645ea033c663283a00842f687990cca22ac5558ab525ee2ab453b955909da2a340338ab085a3015441341ff90fa34520f5c1eb010a50e40f582792a7207fc36d82d109da1bdc37c825d0abe27f42a991d908f2599417e83cf0bc90bf623c9665029e477a168c08503d631520ffc1eb04f21a240428e251c7216b405082792a720034a05803d0aa6157c4fe81ff04d22e3c5728fc283ff088c02e814f22fa47bc8938d4b03fe3f4a0f5c04b04f202140f581db013e216c086921b05ba19ec1ef82031a2a0bf47808fa705a10bf613c82dd03d6027c042921b04d2012c0ed808503d61bc431e94e1016e0bf476246f1809607ac42d81db0de203a4509869d1206014c70d46f1809606f419b825713390f7e025867b03d6216c0ed86ab016a1bdc37886f911ee19842198fdb08f2183c0ac870f12be28544ce83df066e095a644c53503a639049a4932a8ddb070c376495f809626cc13b40dd81ba3c2400a421d8e1a28c20bec5cd0439042e01080d88207012c081810b02fa257a5f2cc8917ca2e424d4c04b13513b3e025813d11913b26007801f1b193ab642d8a129d2709a413e436386c60cea388c8870fa2221440d871126553a4635186b10b29392623c92149c672df4b024a138096076c5094e3196fa50e26f8c3772b8536366c689128b1f3ba4106877104aa0a84398858e9b0317646e246a5904e0a12172c3751d210b361ae82852dea3c142ca86a5059a50a4a1c82e495af53ac3fe4707a816389456794eb287a1b3c16b96f487171e543fe870706ee28ccb06876b1d025bd41c5812d1bea47ac62a82dd04aa0bfc16948239242582473147fd80961e5474986608e2355f4a34421586ba08522dcc04b0bd200843ca87f510450c562148314867311c41c6844285a31ff449d42898096050c4ce4237a012012c0138ad71e7508ce8478eac841312e4a114207837a10b410341f586b24a2c20492aa80f718c4a818f52809b438c026841321bd013684f90b700f6) (ReplayFast.packedGroup 6 0x3732326c1411bed15165fa8a971a8615146b983d900d5151601985ad0df24eec6bb8d3d045206e2190c865108a2fd454b886d0fd200cc19085451ae6350c2d686f9277635dc11485a31cfa34f22a2c32110ca21145fa80330a8a16a63268e150ce115161908865108a2fd443687e9011e151473980531c76209c2d582291cf915165fa808f1d4a39dc20584171cbe1c640198a9717ea35bc70a8e6c887312b4b72408f887216a404780330aae026c56283ad098a2b4221cc4390aae16a40198b3d075a13145a244cb89b20eda21cc4cb2e4619cc43085430a8a10e229fc3d91ed910e6265853f011e00cc2ab840d08363ccc6fd842909f23c6c21c8cd307b228547b64861806615642ab8cdf075a3492265c4cb011e103420d8f328997132c2d4472784060ffa303c55b0aae181c66d44cb8a7e00cc26594d5164619ce238853e8c0f156c2ab83ad19f916a6047841b180914fe601808e87bf16b432e83df0bca17ea035d59100d635ca047c607006636f420b8db301fe36840478d3300622a5c1ed884b0f724c646cc82451b09123633980df2849023eb7f85a9011e1314019408f8b52023c2568dad006619e46de840b1b4e50c427c8d89003e152418ec4d90e722652047c08f1a660c746de432187b22c2c146431d8816369c30385590aae11c4680842d0a022462047c08f1b42181c0c6c0ff0065023e2ab83db19a501ae2ae855b2dc500ce019806b063a0c8404784b109563d8c7a68e3526c61f7c3d18a9708162182019c31d006622c42468a25082e30a404785590aae10840b3818d1dfa1c9c29f88811891289618e806b091a023c7b193630fbe515c43183db144922c618e806b011e04244588a2910c6289651296f306422b9420b8c4c95cb0c847b18f4d08162d8c79348b1863a023c3ef88b1091928967888561882e3c6a246ce35082e38fa084cdf3082e37ea035c31d011e01ac2588b7315c901ae6098021063a12347b18d6f00d637cc2058f27010e10840bc818502121582035c31d1ec60c84047803908163c9c0438e611e2201ac7af8ea51cda2fd442587e9116238d2246cc131856105c6bb808f082e31447b68ea51cee00f407a85a71dd6289478d8bf510961fa42468e3e944b0c84010831d0ab2155c5128d3100aa13342878d0098a3023c01c8417064201ac78d8eeb1bba31367aa8035185130b601a8de29857105c6fd81411aed30a62048f3298270c740194a2987b62a5c98785c890c33c9c01a8f10806700cc2d4cdbd082e36ca260cd6f082e35da18ec31d00020c7419085a910c228a402c84c11a720f6c6ef44c1811e156425b84c118260f6c6b487f71a79304e1908059011e156460987f71c3928a618e88610b52023c2ac8a29081635746f183db096e3c0c6148f250fee388a614c55b0aae12e426b8cfc9453218419085a908e237ec6bb83db07ca3c6c7b684310b863c7c4d1808f0ab23504ab08f550eae21b43f488b11c7d218601e813b02863c3c4d645a98642023c2ad85570b521c6466d84eb19a612dc61245a98642023c2ad855714524fbc4308c1300b2336c2d484d7184f102c7aa4861811e28a49f783211852309c4308dec984f12dc2e484c1184e20e2614c08f14524fbc61284b70b925c1441c84b9184f1e8c54b8d68984b37ec2058de29827023c6ef8f0b1e3612dc260840b1e0528a601880391a711c66514842d08e10c76019831d1afe00cc6de808f096e102c6d38559098236b43fb8d84898315642ab84b909f2340218ec0331b7a361438c8dad063a102c6d3431d898213e475a831c8e3300ec0198dbd011e12ac38c431d8066367426085590aae13e469a96971b1e25a46ca831d19190c86019808f0c0e304c19084b700021b9a190cc13011e17dc01986070c4e30942e983210816175cac4858d1bea0822612c03b0e310c860b3818f03261b9c19087251c42191c25c96970816175a60fc40b2de2175a609c5f7082e199a019c0331807106c2fb4033883600ca38cc7192de52fd62ae855b262900d626b842919e500ce0198f1b081a01647994033811e3bac01a8f5509565bcc43687e91d5e00cc71f4035806a0f6c6bb808f08323d8c25c8bf5096e300a5fac5590aae103468084f91e6500d601a808f081a4fbc7998f5517ea301620c8f62980705046fd4bf58ab2155c5f1c4f919bd16a62ad855727de5bf466d40338b5208fc0194b73828235ba5b1c4d706292c8e216897280d70f640358b0ba61e5642440c7e911012bd657a8d3d04a238ea57ac247048a35ca572c4b1096e37ca558c3d92b2125564aa8b9b054e302a047c08f1ee92ab62168918811f023c7224a978aba156c02483db077d166e12081f2811f166c20d8dc28117022c047459b8b36102c79b8087082e3da48f58861008e3d6462484ad0fbe218cb7244a1807615742ad824100920f6c0f984a1077d29f63258242949f5b4443e964b1a2a16b4b1086d88c1f0dd4482822903b60a1413e809f0de2055cb008fa72da2183c4d44a35883644fa4b5c15903b628d4b1a86ef87a610dc3774909a66a161499a8b230c11182e2be858d0c1624222f0c6e10bc23a2a48ec1d52d011f0e01e81810de11c1e74d827e8dfb008403b80751425114e010843100aa284a0dfcc1308a629f4118870716c601b4613846903ae1f0c6028af71ed6519cade830b1116)))) (q (q (ReplayFast.packedGroup 6 0x68e3a187a1034509260a0825c832f076c0cb8daf037a1bf49cd41a38b72259a0c6c6f113a104ce21881ca81c33c8c22d845f15a1023e31986d1117e0172035c06b19ce2cf429d8cd280d73ef459c8cd8806b1c3c78f89a30a9d00ce4d18d40800b16b437b85948007000c002818d006900160358005000600cc2d685c30df217d401088cb1e3e023c36485f70cce194c262840b0f2a080c27885d726861e940438a23063e154a035c517006a105c2fb4035800a000c01985ad0b861be42fa8021011e00d432e865b0dee1654035850d0e1e44546ec800d0c2501ae0028003006616b42e186f90bea232c32d865d00425bdc26e84eb0d6d000e0018e1d0006023c002859100661be42d680e11e2213144e98001142a293c6ef806b0452040478540e180061582002c00303463c5c2c88133011e00cc0028f11098a00046ef80e11e16012c1df40058006068c76a8f1702660f9470e80051bbe12cc44940058006068c019824902661644031808f0c2a00842048f03010e0012124c00303463c5c0998e1d08723c2a0d1c2490ce204cc313859f00c6068c5a5808f00660c742e98353078a1b9c067824b1cd10c7607086e70642516c566848c84930c740998063006615740c683cb04923d7c7738f5115ea3bb42528df70992102479684292b0a09645d942498796063418e813300c615741f2824907ea0f4c793840b1ec50f4e1e98439894a26e21fac4292b0a09645d143d388123c921e5c18d063a04cc04780330aba15642ad8e3b1c5e38d41f280e1094a371c02084c9198e277c6678cd1079210a4287431d8266018c2ad831d1c76384c26b844b07ca09441e5431d8266018c1fa831d0ab6063426b844b07a63d7a1fac44b08e90c7609980630ab60c7477384d708960f4e1f283cb84b22e9a18ec033063a0f1625d8ca8863b04cc07380f128b60c743f283e510323b2c225803525a639ca18ece0f096610246164035831a00cc33c84bb09ae32a401a8499003203bca048e2507a507b626b84f08267000c04781331aa618a40848ed4826704cc36180031aae063426041338266000c01981ed0b22189c0a086e70ebe1f7c43184390ba612ecaca84d7195237540778a45079507b600181ed2dda04cc00181ed1c3a023c040875f0fce1f2418e84b31e221c641dfcf0308163c6a18ec08f007a153405041ed8212023a099c003011e3c5c3388d731c76063402a803d0b565a7c7af8141004202041148df7005212cc32741098102020a070c4ad2dce237a041c021007a216c62a845308e100160738041000a00a402e8132800b039c0709438800700cc0848005000612ec0f685ad0df228541ed806b0982023c019803d0102020c050406b806612ec33c808f13a611c4399873909e2592c03541ed800a07b429f424b82ce37d20f6c00503da0f6407c41ed8006001408481ed04960f641ed8d72849700cc25d808f0856020c6fa8ea70a0907b604781090066000c25d80052de2020c29f808f021200cc00184bb2de2020c1f5800507b2105c18e4003800a0424001808f07b635a47aa840b1e4a1c6420b8f4c800b000c00281ed184e3c920f6c08f000a000c7178ea30b5612846b481090e323d3420b8f5480d723bc2654005806612ec084808f00d600f404080a1000a020e0968a14810302040418918800b0f140358109011e151471d8033097615742ac855b28b6383c3ef87a310860efc1de864d000a15cc25983f5063901ae1e2857103da01ac42587e90a0d07b601984bb03da0f14125958b021215642ab89e90c0e337c6e784d90e1611e432e83b68ae300cc25d81ed078a092cac585590aae08a42b888cb0bfa07ec66f4571878a35cc71d82411d55092e01986f91dce01ac6b9884b0fd2141c1258eaa8a0f516c71d43c58a0e2ac43d1889f0ba2042404785450789141e558884b0fd2141c69e85d51aa5141e558884b0fd2207c01887b90ba2384c57a9318878b35f42ce431d811e0c7479641ed806612ec08481ed006616b40478f6d01f2105c18ec04b1ebd07b6558884b0fd207b46248e3e83db2ac442587e90816105c0f68c491c4507b6558884b0fd200cc2be84bb0212023c0259335268638d4283842d1232207c26041098006023c2e981090afa17dc20585d7082e562433341098006174c18e86c302120f641e2867082130c7436181ed0f46227c04780030ba60f1433885b70a8a4dc436d81088a8b08a423dcdcb1209042601984bb2b1617dc01984bb0cf2023c2058108878b00cc25d808f0df2562c2fb812d183d0c7600185d30ab2155c1ed85f70816175c20b8be30ccd07b60198bf5156216a2084c5d7082e021c33384f9063a3622001c003094a12b4251847b0212123443688650fd221142a24109876a04241ed8a9710961fa40f683c5103e371a1e2c3c5011d0c86190803283db023c0f683c5800200cc16c8ec683db00cc2ac85570dce37dc6eb8df3142a16b437c81ed08e21ccc39c8dd10c0e337c27486d286430b643234109806619cc04781410dce37cc38c8c248007000c41c88410f46218c3f496e50a89000e019855d0ab2156c19096e5091a121c24280090006001c2bb85710aea0ecc1e283db108e215c1fa81090ce734e416c8d4c8213023c0a086e71bc61c64084432190da21943f48845064215165588bf5006615143268e150282) (q (ReplayFast.packedGroup 6 0xb34205841b02fe0fbc18b900d1f063e640f084f30ead0fbe2518d13251a011c0f080d509e6150c2438d4107710c5e454866d11d20c5c81a90ef18ae07840c984f31a8212141dcc4cf2abd0c5e01d88a682ff12e4942817f21050b3601d92a5114e43fa15cce0f08260f8c7cf901f112e40b2131c5e9039a3c7c2f983370ca61e540e382b904c6590a15cc5e9039a3c7c2f983370ca61e540e391690816455c131cf3902ff07842a18d4102fd0786043854f07fa10dc4d141cd8be60cdcb8081c7098e022c264808b09b2389c19b85f30ca61e540e384c51b56131c1148641157a20240e6828705725a2c8d283911436274424993f9032628e20e6c337011613647138229038e13146d584c70be6194c55e880903e61f943ef92eb12c207843be85ef0bd2190428085051f8a181469091a5133e07340ed871d0c0a2af426384c50972128c010847f057a0b34404851704fe02541f784fb10321fcc9d88313062e1b7434587dd0a12534413182ab05162944551818f0f9e0fca131cc2104c62c441dc94ef114e49a2284c885031e16ec93488a721cd14162f983370ca61e54b4581c7098e022c2f48669133e4e6c0ed8e9c8a03022c02e44d9866e17cc329879d0182540c2f983370ca61e7406087952d16071c26284c7011658c4249cad927364fe43348e9c866f071c26284c701160cdc7e684930c6213264e8844089272af48284337838e022c2758dc100b90b6e04f8042840f00844ab41c7811617bc2f985e9045213641038471038e1e5432982db1e75071e2388a07157a13c401086410aa615246a481db11ee071c37684f909263ddc83f8dbf201a4ddc2ca8dab03260cdc017919121d218048c292eb12c21c94690420789b217cc27885ef0bd2008431882070cba13241db86d309ba144c274809d0a9113662f785e900421c3c47f8548840f18c42788a072d164bdc3d287950aa615244b584d709f25d6201bc037040d0cbe282899d10d2279426c8508840f280c3f387c90fbe218c3ae87570a524c020bfc4eb2abd02e6299853d15c5022e04585ef030602e413f968b140e094c2f4907f11ca34d465b939d065e1a1a05cc07700ea008404080290282060c7878df48127013c0bf408b8cb619740c182530bde17a401081410286022c2758eb32c620b9c171918706ba159c27b89a72ada165400f890f0172140410385491bea49c2045c65b0cba060c12985ef0be617a4278814100ea01dc01082e705c60d742b385950a1e1cc4014808b010209cc049450f804213dcab6860b003e13343f6827e8a1b0cbc27b4501885a02e2264c4f109b219f44378e7b076d0b6e32986652b9227720d1c0f128a905ee80f83db24e905861ed8eed24e5040e8a983db1f71038e2a580e31e4249c2071c54b020617cc07184c911ca19d416d92388207038c31880210206143c8dc40e38be6038cae680210be605ec0d181bd02c605640b085e90bde18c409c85010f8a0fdc341805f1cc5140622184d70a19068e0de81590c62131c8dc850109e2068c479873682f700842f485ef0e1e18c409f85f312e623244a980b1016e235c11384f10dae0edc3ca91b90e1e1444249890a81c7152c09f85f30bd2008407189731192254c05880b711ae089c2788edd1a2e1bbc93840e38a9604fc09c825301c60a1413f833302f626cc0b2454b827e04e43a68e308a2711c4274854a8307144c2ab8183098a132414296f5077e31522abc55701020dd462a45578a26060c26286f90a9b09fc2f485ad2012239493897010cba1bdc9ce45138a260dd47a486f91c2a060c262896d2da2239446a8d508a271be42d681831c2a132443e8927211e0b7416981430a2614ee01e82848a273cf437841839c2a1be42d681830282232c43e908f03fe18bc2e08927030e264c5e141838bd2385401086f90b5a13c4289812b00ee558c2a6883b0a7626947bb87632c6a38e4754907503063c1c0c5454d8a26143c3b885568a27144c91c855705ae1532289ce150df2558c0a184f1025616b441d8f7704061534b1a8e390a260d741ba895f0ab709fc2acc08118a9155e2f480210df216b43ca886f0d6e19e4afd96348a9b385437c95630ec61dc44d2837705b914feb1a805d03d630d229dc6f90c625c041018a151e764d0c4ee450f8e7e131437c8a4f071700841c545078df21eb4637956f1439132e5b08a4c8983457c1588e8889430bfc12a44998ef6088a246d2a522d248b487f8eed203111d637e863e88a70bfc2e68225003213da21ccd591cd243f21fad769018d0f4e054891c879700844554231850e08c431d43bfa72a4e4c51586fc8007000c9b34373800655421a9c003299d06be00181ae863b000c46e4199800622720c7c0031129063639d8735076d060685f84b323dd054e8b884b321510276010837306f604b418e81532816095c6ed82852dea09f404e885b0a8e268c14b8c23075a03020a9c1db063a04b41bd8373050a027c0c08c71013a35540a7815312250606010837b050a027cb7a885b03b6268c0c78181031902761bd8285013e09f40969175063a02746388d550042076c5be885b145606645098159008a014c02f8d9308863b7c23c92c710aa1ecc874900c813b02747e8927086430c848f1841123dd0c862098f44863b0dec13e812d06f628cc49a8d9308f22772125d5770fe9) (ReplayFast.packedGroup 6 0x2d3c87d958521e10116114806f0be600d4b8080090bd216aca2d87e3114a00dc06d84a3011600cc02e840b0bde3ddc7078101251e440c80e923108264a8cac28160806f00843208044806b022c02e806f001200cc2f785f30bd208a40108641006a16aca2d87e3114a00dc7e991ef217a46ec77691e71eee373c022c71b0f2a0014300861c806f01bc019808b0452105c1908387030256147eb8e0e806b00dc89340098066002401a8045082e104476f915300b245a2022c3b50116002401a8dab0452105c8bb8fb9020612c40188d74806f105c8954035811600240198fb5006245cc1148035229e0f6c03790a7039a172201ac009006645c42098edf00b24592004c033011617bc2f985e90452516c3f387c9006a102c0378417008a106c209954b0012034401b90f100b243ea01bc897006e421483d8b632119034694d8059255900deb7c889702ce3504ab0937b251e10a49514009a8b61f9c20d8e0f082e1f8c452840b0f921f7c3f9803b00422d3c77a803714325be407d80fd055a0024068816d0b2a55ac33f904e82db19043008d212db205d43e7881b1c9a099c23782790c22493a07dcef707b647da022c5e90bde022c019803500de0eb420989b5094608a420b945b08161f9c3db803b008a57dc7ea865d02da0b8a022d02725364ab498c8b6324f900de83883db0fdd00d60198037008a00d48844045806e08a402284b10832383c208806f017300cc04585ef0bd240dc5328d6b21fe021c18a84290cba03ea022c037006600d402340378452516c3f288a90fce1f24019808b1916383c022817f0822102401b80b9256100de2048411006e06248ff9203240e2d8c6db4189910614f44be417f9432482a0b6c02101e255ac316832e81733e2c02c92a0808b011411480331916383ca2d87e70f9200848fe808b0be605fc05c40fb89ba223a05cc6372572225c0f692b2808b08a42518e0f006603d4266945b0fce1f2401091fd011603ec02284d7091e295c31b40458452516c3f387c9094603ec0b38e0f006603d426687b7007600848fe808b0be602e431b9025008a55846a08c1c81731a1407880f5082210640b6853d0a66059caa58cbf01722d643c594551cfe163c61d417f9a1203ea071c0211eee12ec04e8df5065d036e2f785f31eee022c50a8203140e205c29f406f806600d60719562806701bc11481c7098e05fc01a84a31c1e022c01980591ad6036c20d90311ef1036e04581c7098e00d4114806f094605fc707803300b235ac238842d28b61f9445484c5008e00ec32d865d0bde17cc2f480210c82021cac683b701b635040f083f70b2a34a402e866b053e23a413c804c81b7021c263854313460624200858d09c100ce0e384a3045201bc26380350116036c0198bb881b7383c06d840b1ad5036e7cb83db21c900d603781c7098a128c04582291c1e00d406d844900663e2c205926707b6404a06dc08b038e128c25c84c502fe01bc01d8229098e383c238945b006a036c3ef88630cb619742f785f30bd200843208059085a3e2c20d8c43010e56341db81e109e60fdc97d866b0b2907860438229080218042c68d210e36153c4d1818909c1036e81092b707b6102c93b8429252900d603782290116071c25184b902fe516c3f387c90fbe218c238803b0cb619742f785e901b6078421480331b22102c20d9078806705fc23884310bd2196c32e85ef004200d401941e18076516c3ef88630fce1f2406d8e0f03c207941ed900f0816407a0f2d2750816498a0f0c03b28b61f7c43187e70f92036c3f188a51c1e008432081e107b649d420d906f03ca0fdc2ca8567143247d20f2d3350c023484b6c871b131649120f0c03b28b61f7c43187e70f92036c3f188a50042190480f841b1f0a078430084e91a425b6438d898b1ff107862ca856714323f6206dc66d25f61d7498084f31c7901be0bf81c7098a12e426384a3011601bc895909b225a449406a80db0816448206dc0591bd22642037c17f038e13146d584c70946022c114806f00b2036c8508f8f0062079206dc5f30bde022c0e3817f0cba196c0378059098a36ac25c84a3045200e40f080db229a3ecc0f2c3db1ae9073642087b92631036e02c81cd01b5078601c8f151f7645541d988410f72120a06dc0d5007211c46d5866d0916122427984cf1e6a364caa580c10206106c06d83db07763e940f286050d261f6a06dd03d0c12242417484a101b644ba0e6c03908e201646d580210c82219c3d5886310d6229441e88b707663c54081866d1ace106c0e69143207a09e40c9808727ee44646a0958d0c0a0edc30e871b0a9e203471b805c839b008432083db1ef63eac0438279032656347d293f71a820edc0f286050fb218742de871b1f46153c4068e3680df05fc23885550cb619740e384c51b5612e426384a3011617bc2f4806f08163ebc8ac916121460734aa580331e321d2c7144033806611c20e6c02d08e2008426784890f5620f41d983db229210c401ac4dd076e1ff401a406f838e12e426384a3215245bc01c80d51176071c26390a9097245bc06a84c522ee05fc23885550946022c2f4848b091213cc2678f352a96030408180339e3e10c4019955e808b557c022806e82ff17a40e68f1f0be60cdc3298795038e131425c84c70946022c114826328b61f7c3f288630572))) (q (ReplayFast.packedGroup 6 0x27742128f3a8347034c0c6c0f50206448a069c03901a647740c691e50b4e068c36d84808347034c8ee818d23ca12b401c83c1034625b40a18ba509e610041d384050f863d220d1d1dd04520404891418d8042060c283832081a746dc01080f501a616b40bf86f9030612ec2c285bf0b823ddc28385fd013a0e840c691df2d5a205c6fc8b1e81a7034c11489f11b963cea069d123236e34c48e480f528b6034c3ef85870b8a4bb48bd82bb13aa46b417481a281a7448ca2d87e70f9205fc8f284b702024774ac080cf01a646b4342832104122772039d12328b61f9c039828d06dd01ce8f091b70f6e448c07a8fcf04ba040cb1b909500e62634b5691c922f6135c24d8f7086df448ca2d87e511520dbc8f287df0f4603d41f784a32d5a12b48ee95950cf247248e7842f13ba3cec6c484f9010e133c1fe841f07790fbe70791cf2b2a04048ee436fa3c246dc89185ab0dc21a6425b836f23ba565484a428da3c246dc891945b0fca22a42d580390b620a348f286e10bc212dc34b83c58c36478a146d123051a01542e7825700f2004408083c523b90a368f0912328b61f9c41f80f506de472436d828d09465ab42568e2523ba5894b4b89dc87bf0f7c8bd91ad01a608a412e9123001217142d59569096e3b448f243df83f209548d681f90452095c89182bb85d6516c3ef92ed100e275416091c91a6247720f7cac919d20adc64f41e596560ab459841e394765afa0d9d6df076a3792038c337089e01c407f803903c644dc0f28849036603fc8a085c910821f2c72b913883cb56143a341e383c603fc00c96cb045207ba038c1e300325b2c114844f00e23f241f18f8c80e3078c00c96cb001208a42e28227089e0a1c07f807107c63ea42d58e7d0fc61174402845f057501c607f80711b82133c70791410b9220e443184892ac244e2038c4452a061d1403841e38b8a05fc07f81e3036703c4171405b866e17147ae81bb0366094c09489bd001208a4092812b00b6070c1ef85f12abe23ac2c681390df60b8c2e2956b03ca18f423b92c7234a200a1efc5c51eba04a40928139001255bca2a43378b8a05fa118c23125810c8e6828f73195e342c1888bbd0b1e3dcc6858caf02520c445de8ad303aa1e2c0df8c2f01520f7c5bc9321190a07e4129863f168e0d1c0a58337064620ac3aa835287bf2b4c61781bf1a163dcc6578311177a061409480210ec61dac3b88cd507821ec4234828f000a56f403183450c7e1f34bb7897a87a7118c68243c380762ed21e0c5850afa099a0bcc17912c10eee4078918870f097c3f5433785565ac2197c5e504cd0c5e37d86f300650c5601e893a860f2b245658ac5155620a452543038102028208bcb7d022e0a82068c52501a22f32077c0ef2aad0b36b998bd30a6e2eea15cd1d321d50a7e56c82a0838f444455481c684cf17ec00485f484c7540c67a425b9c060952127cdc104a9080e200927083db26cc4eb41e58ace529416941e184f255d20e6c4ef09da4dfa0e3ca6f15720c2c54d4189a06a106c87f40ffa1ae071c7c880ff0816433485a909d0312433c12081cd1c1d071e20d902f0312433c0e3840b0e3243320e6c3db00b2432a0e3d0d3082e435a0c4c41321ad0616010857b0b0a392a0bfced10012232a07fc17f0946011c20d840b082e104c81790cd21a6433c043958d085603fc219871913a6432c7c8964b030a435485a864b0782093c6aa841f0e4d0616283818180120f7a0bfc6890946349c5b2841b0816104c81790cd0096433a0bdc467270505e61f1900a82eb0dd4b0296f5013e1b3a0b6c791198905a63998739076d04c6109813082c30024331415391fa26a2099c955140a29aa081d1b71f9e42e477691dc81f718f443d966f04b5038e42683c281b70c0c5f640d18a622f1a037c13500dd024e6a08051012501be0108e0b00de11c205cc4430e963a12037c06f0cb636a42f6800b0f3200844d486f30e1e00cc5fb8443037a06d450f89a100b9022e10c8fe280df01bc0e0808b030a05e402e8dc12da6137c099408b80de020e020830680df13bc045801f003237d404196792a921e6400c806f076e00840088901001602743308f1f0bda5584387805d01e627f44b7408b81161e64010967900de0edc08480b90012179c2f6937b2abe3c7c02e84e70ee625ba05cc799011659e4330408b80aa017c02e406f8ed61b2c2e34045809e110a01acc1707a62b12019c3b70e1e2652004c5f30066002401a854c806f105c2099164806b00dc03780452152022c7dc803302a645c45da85f3006a5c0402e80090bde17a411484111dbe45a432e958501c6454c081916f263203540b44045806e17cc03780352e02022c02e8009006617bc2f485a3082e3ed485384131dbe459432e958501c6453c8b683db222d00de01b8417006e17cc03780352e02025400480330bde17a402280b9220a3ddc3ca80e2817301bc11484a51c1e104405c4045806e022c02e806f00661044204804508965b4c2468429068240447769292808b00dc20882290966383c2f980352e02022c00480330bde17a4975865d01c604040bd403780de08a4a2d87e70f6e00ec045805d006600dc884902524763bb4959844b0c6e4c6493d403780de08a4a2d87e3114a16ac2f980352e02022c02e8009006617a4205803701b6128c7078413008a) (q (ReplayFast.packedGroup 6 0x1a1419840e1a73e0384ade44818b3e34da237ceff2665117629e894285875dd43d740dfa9ba258c06f82c288ab54345aa4453839e0b3604d83368363113c04e82cd089e06c4068444f9b760ddc22784530a2e14e44c78bba88a72bec227c51715f2391c277870b089e1e5498986af065e4762227c53315e614cc7238a4108c613bc3fd85fd08f2105c95744338f0627fca7e4309821a0c22215c42b1736042c22780752c0a0434010843303262e0c07882dc886710ac2198b9a889f58c42158b9b02160084b02803d00ea113c47882d70e7a0204014444f889e58c4b02809d03d61c1a227d63108562e6c262843386ea23c2215cab50856117c64d442b889e08a4215808f026618ccb02809f1d8a042a215d605013e08a421981db071a11c408586f100f2372c022842b25ad113e55a8cbb164a1194138443389de577a0cfc8770f7e134c0d5819f019110c60518e0916cd057e1ae82c512425824098804102be33bc473442f8a7a452c1a694b288570f044824409a9be1f0ca84440583fe17f21fecca11596339c17e8cea82af0d740ab43f78ec6114a1eec00d11f501ee004807a824f049c46743c5801a32b21d3c009130107b638a81ec805f00bc2cd433b871e27ba18ad64b16990c060108e62855316b436c429d82523eda0f4c633053906ee4f18a7e82ab07a40aa41a3858a0c02012d6650049051619a81a281c3051455e8517088a31940dd82a90a560382154c70b0c62535c98983f700421a840fd86628377118c298845b159506c61ba82f0828b116c231851b158502be5e8831515fe02bc5c6814b03622f641a587831cce29ba057c0af16da06c45ec831515fe29bc4a280a917aa53f4aa584c0815f06c45ec8783062a2bfc4ad94ad04d22e7c1d3834d14de4fe40da81c3016602bc1e288cd028a018c62e41b1862a2bfc19d8bd5102a0f741b28a6f20e60aa41fe856f1c02051c0d881bb1796147cb70888711161f4497387af02e2018c9b643fd86762f54537831518b22bfa154c2a92d690f7618a8aff07ba2efc2978b8d06762f540e9875b110e1f445bb83f307f90f765c683dd07fb0e845cf43dd862a2bfc0a5833b102a2f541a384610a66162407a837718d90cee18a8aff14de552c5cf879107ba1a3c19d43ef829a399a19dd54b173e0c5457f879114de256c47a8d5506760f7674b8b8c86770ddc1c0870d149e3a0218aca6f2e162e7c1ee809d17b20c545b6833b129d0c56b858b9f03b20f7418a8bd5013a2f641efc625122d0f7618a970b2d690f3629895f8862b0f3404e8bd9287e29bc5cf81d705da2214445881b25ce0f7426086330676076c4ad8375021a03640318a2d02760c545c687030cb2517c4e38a90862b0d8c18a95088677256c1a29729067639e416580b3170628da1eeca6f03ae0f3404e8bd905da222c973943f173e256c4a7972903b60364086806310be54221e6c46314dd0f165df83ad175d0e9e5ec83a715fd0ef62578520874f2f545cf8dd314dd0df663b80cd19550dbe34f86ab11d5030e03180c282af055c16288e286c30ddcb038db10e0a1b541b0433d9c9e2462024c0492a6d0cde30d88da8303196c0c043218152054669596bf0ba222149a6815104b10b0631287bb0f7e4d344598b85298a195a15dc39b28363472146c477258e023a138c479011d093652e8b7f056e2e2a11dd46106ba444a009c00904b9003e0068013001e398a11acb2d0535088e0a7825d04aa1714113420b84d20302104c021211e25b476741ff88f200ce01087990bce17b40a086f90de600cc32d815313521c3c17181a993fa09fa019c6f3001213b44b685ed0bce1e6401080330cca18b470b40338c6200cc0d441ed84e20cf20c6c03b0ee904be02e8ed91efa3fbc09782791fc23ea419b803b0b4619047f8872503ee1f943f188a9114a102cb6c84171fca15dc7f584211a6a3e6c34d412f9db23df402e85c50012104c6a08fe70446044e9fb8470820f2f3c5ce96391df5040e37c8d1481d7008408988cd020e07b2073c7110c69001e40392ed05d608ec1ee80070415034e2d68266808b0154022408f82060c8404780d323ca130c4ee40d38346034c7e691b71f9e472402495372245023e0698fcf02060c8425c90b9004a46dc1ef849d09ae472402491231f9a24aa039c25d00121be4016c5ad2441009604784ed031a040c2518073004a00b48f284b123be21f4a1189dc805b1be40bf81ff2e3a07ec2fe40258206023c26d818d094601cc10480cf004a006407380f1025e42e401683c12d5a12dc8f28dcf1439023e081818d0946127404780cf003203ac07384f1005b034c7e790b9005a46b403986f9186647948db96cb224611541be917a811f06342518103093a01cc069937f0d0221f44cb808f135108262e184d72ac20f3400c937f0afe1a0443e89e11351068e1468102831b040c069818d051a3f320c6c0d32246115470741038206128c069818d2172068c84a418d898e477c20b91e2820747740c691e50956082489180d308aa383c0818fcc84134794255912301a63f3c11a91b700ba09544c483c5177906368db91dd01a6448c22a818d217201cc16c91ad28b61f7c40382c105d60cdc8bd418d831a034e0a090b901a601ce0398209064101ce126807321710a364ee849b0641040e8f191230896040c20b91df0413) (ReplayFast.packedGroup 6 0x6160c293211d664ed44db8259062a0af4ac984e9264e340a061c0a90526077412f81f90506096404a80c282af1924642410386ea008404e9707195e0a3c0ab80fb18ce0c2c18481db021a3354012807500ee13b49d182e712020f3c2c9810308f201420abc28f15a65c1c657809d1a1a055c64283490b1e3414011894e851f5c1c5698375037e32bc010830919aa3414031828e867700f40498078865f0844a70431f98ca023a181ca4114d614d4538424f821a076c093893900ee241a100c2bd05bd072e0a98d54833b001437a80d2832b4eec9bc87991bce0f2c4cc41078112024422140bf84d251cc9fb8d4e816706f4a444085886a093a03fc07f010a00f40409032810b01fc01e80850b5a02cc0e0822c810b021403f803d016709f41ba8302810b01fc23c8c650042021413c8c5502ce027405f879f078217f40e082672af20cbc11485c3020e56341c493772bd2033c28380b2820f21440fa40bf80fe070413c8e6481674d6c734407f88f201fc129907f04fe28e40488611208901fe786847920fe17e44b683ff2a0627dc79d4025833a2ef40128afd179e01fc5e4851914da075c08680b3173a02fc5eb8107015e15a40f3869111122e2c46283a312422dea083c02515fa02d45c5807f179229b45e781d7033a2ef4b32876709da2f1205fc025087102ce012970715f901fe0128afd00fe5c1c5ce407f94da009457e8bcf03ae04340ed809d17ae056403f966505da222c9738195012a1e0c0ce8bbd0a5a008472d8b6b2746027c42d81cb086202cc031831e80ff00941ba8afc804b29b40b3802500fe2e2c0a58bcf102a43d45eb83a12c72399a03fc07f178a06745de80bf17ae2f3ca5b8343179102fe5e783a1033a2ef4012852f06c20d8c7b79002804b01fc5e2819d177a2f3c2978479017e08049fd8b9d16f64f344448873040a2f24066814f004902fe5c5814b08f206745de8bcf0a5e059c53690f517ae1aa41d08b9d2c721e449e48419038a02fc07a83771e9501fe03f8bd707422e740ce8bbd179e14bc53681cf02ce4f34448883509da0e7c7b7833b06c6041a1cfc07f17ae2f3c1d08b9d0f22059c5368361171658e496f4363a9fe053a03fcbcf14da073c87a8b8b033a2ef4a308b7b09da02bc797807f1edd0d0e03f819d177a14bc5ce834d06864e7a1aac4ed015d06761f781df179e06745eb836314da43d45c58355073d0fbe1b1819d17ae2e741a68bcf0a6a13bc5368635275a4e7c7b7814f28822e2c1b8c35d04d213921b1cafd03b60434b8384ef033a00841ba82f12cca03441b18f6f061213ac5d685fd08f20fb40284363ae0e2e740ce8bd7179e00849cb862b0692053c5c583631cf2542416580b317050d0e066814e833b2f3c1b88b9d0f2229b40ce834506f60d9421d8afc833b2f3c1b88b9d0f2211241a18a6d033a1c2c386809d179258e41f78afc86e30dc43cd834288932f3c1a186a70a8e2bf42a08bc9029a0e8457e8a6d173a1e4473383452c721c34517443ba5be2e2a1a1ca6d179e2eb440a952711164b9cb3281b107422e7404e8afd01360d0c72d963929fe2daa21cc09d15f90d0e3c881d1071e29b4b3294130ad6053c44394ff0fa20d0c5c543839a0e0c445dd40fb81f62042190c51702d70d14a0940fb864225d4549802100ea316c0b5837706fa3dcc07d83831d921cb43448a63016e0a3415b8cb1189e1b046c0438392ea00840b5837d1ee62a4c62d846900c6075c0df8c2f01521894065891525ce32c4445844881f725d40b58c5b0eca1db4afa832f0eda1d94010837d138203ec31e847700a10df600488f515ad05ae549897518b611a403b807500c600840b6837d02d618cc764885b06020e0c1ba847511e20f7e28b8430870705ac6358a9318b611a458f8e411526075ca52845918ee10ec643416b92ea0df4004816d1526018c0df8acf01523894b18816b163d0df66358a9303ae3dcc1be81bf185e0f7a1becf731526316c234837d056e09c21bec97502da31ac5498c5b08d201d40108cb1189e0df436085d907062fb46e288850d12063cb18861f0c462c7c7648ca30a6a1cb4a63834508710c864ba8a93004203640098b1f1ee6121c6358535064252944bd8438890f2a4c4ba80131ee6121c190c1bf185e0c82243c37700262b6412e94ff14c655bc73a4449952654ac62d42c18582396a21dc30d188d0df6380870306f910e60e793651ca632cc22c8c7688334f1c9a493cc81e70b1c07941b7883206da028c051239d1066265972084c74b2c5fd82ab154901460108d4527c2098c01e80810a8a0704050903302ce0dd4545839100a200a421580cf08b610ec21c405184c6351401e80810142013c02889a300a6151412b891913760ae40fa426384fe0a141ae82631471103647289f920fd0f66004849700f50cc6086943884971a546c5407da2ee01f484c81410286011c1988101256e092c20c92bb082a0f64958928309ae3754214840d2541092e84c84151c1e4ac4224824b191510660a080470662040495b8d312506050c03e909907ae4ac420c84492572092e27c824a8663490411f91f080fb01f44138229007a36ac0a0813b0286008404080470052033c7348167135908b613c82e680fb0504029919900aa4a0c0278919248208b40238dab1cfa04043ef92b725da275417482eb00fa))))) (q (q (q (ReplayFast.packedGroup 6 0x10c17a802900225834565404380ee010a17bc375049d00462c7838f0042097c1369469103620ac8a58a0b00220bdc12b8211052e2cec0a180e885ef17ac48682cf1675004612e85f100210bd600c80751b1a35b41e2427583b22b120b7c4ed19b9056e1c781ef001e03d45b88a950042056c13a81f503aa0adcb07810d051e0d1c0a595ff10661f5404d816e84eb0e3c5478a0b04ea0434525427580422a541c78b71001e056c55081ef0d82578c0e883472bfe20ac13a81051b1909d630f837312222b2a0adc26906ba056c1e2827485c30ddc16f82dd0e26298a12cc38f03de0adc54a8b710b1e317c360960f03aa0aac15882bd29fe0ddc0fa814b068e57fc417882b05ee204c40d812105ea0c943f8825f10f6484a125c35d1d262a520facc75056e31fa067c07f04ad01ae004970b018218cc6aa970b018201ac05fc63300120d7405f406b80d65c2c0608633001200840b08471016e53841078ec906ea097429d8eac80d70584004970b01824ea43198445019e3b2403580bd165603c47b28d5b04b103c663a8c81061a3112035d70b088a095c12e80530602008407f917507123a7c251806b01e213c424a840304be156a078c4a30aa60eba067d70b139a0302038c53501cd007e1e5825303ea002496384770042030410780710be237c427780d909da054c5e0801f0022092a00fc553094d004600f801115b24e6c092954311d501c600483cb04a603044e185c503ea4b1c23b82292ade21c406981ef28aa165c08e82e705c6033c038834501e20ff417086911b923e6c0238eed254d0b869d28b5683eb003c0048477258e0b8408684210ca207d41bb8ec0879700240d242018e4a0802061c0c302f1073684781cc873f41048b4841d22c90e7632a8e98870300c41d943638222010a1add1710836410a1abc5d90bba02ba1a9c0f9212d0d0e017808e8647521c1db431f9c2248b217cc7791ce90bce0888a1085830cd424b8e948553462c83f42a38c1a09e483f42959cc6054c58c4293889a52c2073c1d301cd098e1318bf11a32098c63d4197821a065a148c29115323df41f1906100b24c5a148c41b2ce64b5402c8d64851f2cfc52582b716510a06165870d04de0e22133ca0b013609664998b288477184415142278f1e02a41604219946a40ea103c61b0a6235ea100c5a51cb907ee57882a7149107c60a7808e82cb25cc082816483bb339464f8c8127922d020d2c07f04a905fe597853d036d054e0bf86f90b8a054c03f82550bf9054e0bf85c502a5068e96c9018830f526c268404b897e012a0c2c4171fd5060e2e28267023b0ddc3d0812d0afe15f473a828504fa5bd47808219023a0444473412da9fe04b41ad8381018205ce23c831e825b0e0423c80e5823e03940968183041a53fc43d826d142e15fc0b94183825a03941bb8e0311360a1413e83c104763c02096c0e5025a060c1bb889b050a09f41e083611e01060e09680e504a61714113805706ee3f3471382291b56047c38d889b0e86286c142827d0782110478081f106361f94412834f258e0e448d2412d823e039410694ff025a55bc0b9c3771ce904b62e580e5823e261c2fe812d146257d41bb870d0e160b9c16f80e502e650ac08888ec82e7005c02b816512e5055e7528032823f047c10341538306017208fc153023e040c1e0865b00421e5400482a9030e00140fd8f130501047e08f80090cb602743ca805d211e0ddc3a487a11cd6249499084f708fd054e08f809d00123504413805c823f58342e2817f0012027432d8d41285637f4a1c811d86ee0b9a081c65b0042054a061c4b70e4502662998564812f025c657811d02062d1c56995391a0a0d5ca3e8c84812f025c0ab809909da33fa04cc38f15a634143c88099185e030c419888d023d030e04b815702062d1c72185cb1a19026668284cf012e055c56996c518ce33541e797631bca33c204bc1851a161e2c04c882f118a05cc67f95130d121afc37585d11026040c5a3809701863434a6e8377040106161c78ad319aa061461789db1a09061601081a30be217ac68281850f260ddc354923c8347163c633817319fe040c5a38fed04ae34340fc8f1d229505ce2768172830b343408190c682e7342c04c8833111a1e2c6828ad3023f549c66a40998f160e3c5698103168e073c5ef914b0732308c04c8d0c82072b4c08e809d1a1a5c1c65781d50f0a047c68285170ad6224441a8103073a0e646118349294a321208fc11f2e0e32ba08fcd05021a0e3c04e8d0d023e008c0a6c375077d047e5698463020618aa08ec3d315a503f63c1853105e50266a7f8d22812f1e2c569914b105e204c06180970d8206ac05480ab05f206fc4168cf0812f452c41788130f16030c04b81a5029605347028c851a060af41ae84e2812f1e2c061914b10661f541a68ad303aa0dfc0d7811f023a025c7468d04812f283c04c80970f521f1c07e81730a6a341208fc11f0187030c633415782062d1c1c78d0b06463dcc3c580c3a75204a4569838f037e308c0618d0d030a4ed40d182bd02ad06166868e4310564d3441987d5015207e4148825f03ba0d740c241dd9a1a390c41987d509ca06164a58c84818702a40ea837706c232141a3814b2d6220cc41587d50f7e4d3440d80c319e206140fc8291052a097c3aa828306a60254a4d851707e5) (q (ReplayFast.packedGroup 6 0x28c0d580ab138a324c0d98c968087000c6008a0b200e00440a88c9d008610ac08681db06f20efc12785170a8e025476680632b3d010e0018c011416010c2228465295e3272021c2671652326c6258c9f137e282c63080110f1214cc5f680db0aca22240d380a5014e00c443995c1081e03dc06a80fb12c6010a0a8c0092d6503f65058f65200e075c00880fc8007282c80380110152000c215809d03ae3d9407ec0fd012a0bda001d00700063274010837d19362ca47b28011141602a4a7e412d9416075c008809501f9000e3128003085604b404e8c991416075c64f8c4b0d82411c48f8f64825b282c0eb8625002224d448b8f648007282c594800318ea0d7409685ff1ec9000e00890471416312c64f86c10f0e189408b8b290296000c3818ca106ee0544a3f80fa82a3282c054900700222ca405e852f125a018c0a8400381520c74001880105de234a096d00702ae00841be825d04aa21c42d6812c82af00846a38281270104868038011049e065c19080bc823704342814117839e075459440f3959e31a416380f309e212ec23f40e789fe153a06cd40b00ea0cf2060c8c307ca49e2035c011011d006e02880118022552c00d404389d6325a00dc011018201ac00d932f04be09a406c8043120a419407397470465039e008801b00b9010e060801101b201ac00d932f04d2097c9198233007a5814019804320c90366008801b00d60174119803d2c19033e6ff8b288037004406086330042033c0e58011019e008400d81531c15006e06c801100d6033c2778abf0f32030431980212c62006c4cc9559144e23e40ab85ed04da34b4118401b8f324f5c27784ed0c664e3c1128cf70032157c4ce85ed1352006c387897310e90366073801100d6033c2778abf09da03045308b9117562e9c0ea852d022e0364344963115e652dc87a8ba9019a2e0208bcedb016a415a06cc63327c61bfc06c40e7802201ac5d88ca105622b2a06cc9a90235033e008806b019e13ac55f812b0182007c31980e701b20dd431f853b1d89039e060801100d6082c1ae946110f607a44b48f8081b300440358043172202bc5d88bab03ce2e02067c01100d6030400f863309e2033c803811501ce0554696943501b1039e008806b1b962484b0280d980862ec45d58af310ba039c5c04043860e0ac40218c9a819f13c4008806b0182007c31980d912da372c09d8ec50a7609fc12f826904da0a5c08b8cb5019e0c1a08bc18b021e080a06cc4f1002201ac060801f00220304319806b0042045406c89d1196a4fe4a1a830704be033e76182b100872ca463a90f51941007e3198d552776054c08e4011ae1604845e0801101822dc4a528c75019e312c00f81ef0d82010c3c38aab1936127c08b81d717da22140ad8ca10e060dcc348852d0c8a3a620adc37702b6060c12482e682b70ddc4978a6282435c2c00880c116e2529463a80cf1896007c0f786c1155604542758c9b093e325c0eb8bed02422224409811703f20bec15e82e105ba32841ba8d5b051d045e1e58256803f5c2c008815b18ea2aac021801f013a04342158ca1093e075c381861b079a5cec8ea401fae1600440ad8c75019e312c55580c100860a3c0e7814b003e045c9fb84ed1926325c05586231fda32843c08e06822f5c2c5b880cf0182045c108820f02b6007c136826b052e502c641802104ba0c0459d8143059e1a7200fc0112e162aac14781cf02b631d408b8b710182094c2f88ad911d6326c24f801f0b1a356c9fb86c71941056eb8594a50181045eb858b7104ae5c2c0d28b70819f5c2c0608b71041a06949d440c59b361d3a021c0112e163272008c021071e2a545b8801103aa0adc12581f50086096467587850e060bd404a80cf1042206c40e87bf1056231c13a811704be332c055804303aa008419b92c7167e3a3c0624117999602ac0ea837f02de0664963861f018a4b040318ad8819f0bd400882b704b233ac3c2838f049607d45b88a950042056c13a8ccb022e187c067816f06e62214ad78ce2819f35b414c80ce82df532c62f960f0d8a05ba08bc021152a0e3c5b88011056e0bd40ad8275049607d4021825919d61c0c0d780950f0a045ca6592c12c1e2b6496384ef00c62f04671852d0b05045e381825f04f251a41938b3f057a045c16e4275a9c218f41978ed327ee083c764960f04da09e4731895905cd06be055945f0c7a332a0adc38f0022092c0fa82b704b233ac3818043152a0c94195825f27ee332c0558a95071e2dc4008824b03ea0adc021825919d61c0c192832b04be532c9fb952f057a07543c2839910660dfc0d7827519ba13b40ad82dd06ea338c9638e71051d0c9600882b7071e092c0fa804302962cfc671837508c6392217ac38f064a0a3c17a8011056e0964675824b03ea010ca178337829651a441087d51d1a338a192c38f05ee2dc217ac09b002109d600882b7071e2dc454a81210b1e317a12cc38f16e2172c1c7809d051e00445b88a9504b20b82021c349068e33ac04e8b3e802309d4563838f16e22a54a528aa1002202741ba9631021a0efc5658689158a145c381861b15b9004654a838f16e25294550858f04ea2b1c1478011012a37d419b8acb06ee0b8416986a301060b9a008c27f071e2dc454a802104d6004400782f51cc5004654a838f04d600845b894a51542) (ReplayFast.packedGroup 6 0x41fa078c1f704021f942bb880a8077418401d80f1000d00ee01d807f1f0500ee82085ab031a040411480f1211607cc3f288a9009241b401d80fd09ae021201dd0410b560634080822901e2422c0f9804920da03ec09087e511521f7c97681070db60c34ab78117206a12f401d90832092346c6e0871b011e13ac75c4117a08201248368eed21064cfc24d88e481f7048482085ab031a040411480f1063228f403f8f83208203c484585ab031a040411481f30fca206418982e9020e01248368e0320920bac82c8319147a1b6c412956f2112045c83482d5206a12dc77680fb11c9048682085ab031a040411480f1071e0c6451e807f01e2422c82085ab031a0404114838f03e61f9440c831305d2041c7c1804904b641b208bc3450e4a0be2080c0f12116041c820818d211204040fb87250fca2094205907703e20e3c1a7831b17c10406083906903e20a8c13f4007a0c241048438a3d000d03c60788107208201fc8439089267e2394080873f050634d45c3908305b240d44ae80d50901040683088e5267e03c403f90872082091c2628141206a0404ac3908281e3054c0784107820e1b6c08b8121028a3e0c82085ab20c2049484587510fca22a450080fc824b418436d81451f06054c9fe9041048a16ac0c6822f03e641243f284fd0f79048608b81070db64104836808f0036054c8459061132e01241a88f83039a420a024c3db0091045e143811720da08a482085ab031a04840474117820e13b41e74107820e023a07dd083097203ea083c287208216ac0c6810720da045c114812183e61f7c9768d9f2092004483683db28c6014208bc0110bfa0142083c107066a00442fe93fc820f41042d5818d045207cc3ef886300220f3c26784d72106041c9fe8141020240d2083d08302a6422c0d082850912557481a82d520b1025e25b85a707b635c4241403b8012422ca7a89d50aea41b4ab79089097a168484181a1210a2624263861b012d001e84585a700763a2c123868d0fbe1f9483688a901fa112c26b9049000e416424e84b911c903f6845908303423ada078d3fd00d503be0088270819f026c14940cb8e061542064c621264502f605e8003041a010c00894e1051902f631c80030022300407e95bd14f204a41a280bd021a18fc37e88f100c60f7a05ecc0101e22c241a3836117e5010e00180ab020e010c05e8777180203f43bb8c0103ae04a4010801128ce56f4445801325ce018c06580a308ea03ba05ec0430156000c3bb8c16808702ac0218107015218e400181290022033c64d81d70ada222c97380cb0192018c31f80bc819f041c00180ab03aa02a431c8011022e5ac40678832822f004c031887f25ce222ca33800900420df4a7581752bcd041e05580090042000c0088aab158a03f4ade8345281653ac79840ef86fa03c2067c7bf0196018c00940bd9652026c55540ab800600440948121088a02ac05e8eb30dae5184067802b0756372c077831102a23832077c0ef00223394ade83492d5e58c40b48cec819f02ac00180bd28c2041c090844501de033c1a38011022e0c44706410789d602f605580bd02421114008812500c613c408a812d0622041c5d580db01362bcc0ed840902a3027482b412d99ca13c4001812507da04a41d5896d00c618e405580bd03aa048422280112b7a519c75083451116333497380cb018e21fc0518c1b0136110c5a082f12b0504960558003025218fc0678639017a026c27881152736049422785332275049600180111a7603bc5bc82c506ba33ba077cb8106223202067caf306222d02055c003019e02ac6e083ed00b902ae5558c9b03ae04842228639193e033c2b6888b25ce221c3e8888910e6325c0018b91015618c400880ef165200ac031896d09e2032c06d80a3015202542218c01021e560a077c6bf03ae026c29987af019209440d381ab0dca05c491b84d2819f04840018445172218e464d80ab1556075c0088eb328c231d42b6888b25ce033c275872101de2ca404d801f019202a460040efaab2076c01580ef00c64ffc4e740cfa8c231d47598c9b088a004424b8429003e2ca401582d1004d007e555947d003e3282055cc93155602ac0eb8129002215b475088851116018c11c934d25ce18fc9fa80c91802025413d80cf2c1a3282090c06b01fa288208bc01103ba335a083c0111c1903f607e80bd020e118c672410781fa0c4415c40fd80863192078c34512ca02fe4ec82130042208a05eca6106222b22021c44502c1000e8038a0b0006010c05f80bd088a11b422b960f12a200243ca933c817f010c00180bf013a24ca05fc10702ce03f4021800314160084803801104ce0df4b0795e31a7603c4a7f8157044e02fa083c377008503f60218003200e145c07e8d97126503f629980bc80873d9402180bc817f35e460d4043800600440218933069a253c50540438006282c05e804308c60482021d00703b604340938021017e010c23a40bf817a028c0964043824a2e0a001ca0b0042401c0018c0100863d9408b8c9d0c6602f405f8b29021a076c07e8127014602ac23a89c527f2324c09283cf020e0e2400940bf993a0024331844528fa02fc63a411780063004a528a0b00863d940a8811716520b3407841518c82010c0018c01193e312c3608a0b0042401c215810d03b603f40eb846d024e))) (q (ReplayFast.packedGroup 6 0x31caa58aab19362ca40f280ab279e02cc44284ef09da21e464a8c97093a01a4650947d0a4631d432f8c98803f031caa5806519362ca40f2801f25ce222c059863918e502ce03284ef28ba325200fc08f00ca2ca464d8aab0022026c4a680a30152300401b801100ca2aac594809b016618c464d803529c250d400f8c74816701bc8264065818e00d41c780d10db602ac3c5806501660044a1e8ac5057a075406b883310561efc40d8b3d01aa033c66440d583aa0044318809b123a069c2178ce70f2a264c1db8c7d0dfe0d1c19440d1818e01940598037287a0af46728b3d00224fec63e864919ce01a60818fec80cb02cc3668ac519ca1e2c0638035071e1b3405586d70d7202cc00881d5011e035c20f882f10662eac4f38cdb09e22cf443988c50f7e026c3d7891d00d201940d580a5022a03fc375819f09aa035472888a08167004421180b3071e00d401b80ab02060e4a059c0b3018f04a4035863e816702cc008838f006a02ac21140b3871e004405980c70a3a504c9fd8964818f031c01b806f002202cc82a8035071e036406893cf058a2594ade40d9821a046c035851702d624e2068c38f00223e741858b1c818f02cc008862a8167031c0598036818f1114063803517620e3c00880d10616024c63184ef27f600ac22a8ce712ca504a068c0c700de11140088ce701a2109c4708ce119b2043c50440d18022339c0598e54818f00d41c780ab0022339c21180b39596118c6734035874e00d456580b3012a581404d8b4281670e9c09a8ced01660e3c02180111596075406b88330f7e0584222800917ce031a01ac0d101661e140b08445026a0e3c021801101b2025406d94a50846004401a40db8166034406d8161088a04d41c78043002203ec1a480ee81f702cc3c28161088a04d41c78043001208a43208011072e471c017911d105616640dc87e10f4e178c2da85b306e603be3158c7c81b7058422283a7026a02cc1c7804300220dd456a40d982c211141d3813501660e3c02180112c0a2b52068c0b302c2111409a838f008600441a68e431ce220cc22e8ac481670e9caa580b316522aac650801101a20d142198c9a81a30024059876f04b902ce1d3809786ea09f4b0282e503d658c201ccc6501dd00be92f8039083600bc8354039a4be104c929402fa4be03e420b925b005e016403a402fa38a497c20b925b01f2021c8f5804d0072168c04b802f24c1025eafb9146805f012c92c80d5095a0ecc42087e9012e31547fe802f228d025e0b38ee280eb1c6400a40298166008400494eb02c20e343fe808f2d32025c03b807500d6153c0ae83f900522ab42484097abf60e2c04b8dc101b5025e04780970852058204bc06b2e9e023c9388109012d01ae1ba806b2c620274b02827d1b960b940f5406b86ea043406d81db0812036478782dd02a6034499083e71e8658ac2518a9d00d615140d8897881b7002412b40d982823acc1ba8f0f02a60b74068c67b07c20b4a059c077011e00240b080210276050c05989ad24e210b4a5f80d8816704ec004808f032e1bf4035842d0681025e01e863102c25a8a049c08f0c6247e4049800900de00f4b514093806647e2047cabd08e200da035d1f9038250fc021806b029a00f4b4f807901fa013c19c406ba87e010c01e809500c601acb4f813b00f2372c07e8143009e024c2228471071a0a244b881590166061c11d860f015e03446538d63136246ac2c180db01520e445af406b82c211c4216813b0df9012619a801a808f5cdc25584b721f100de3318153006e0b9c01b8285008e00041ac80870661011e02380012555011e20b9169082e145c0248285006f011c01b839f01f600de023816104f2023c01b8049082e01ac0d1801107b649ac43d849700b901ae0b0833a8093023c0b092ab0362090411590191b96465201bc047006e45a2023c101140e023c0c9804900d6025c33185ab022e090401787df10c6020c87f840b02a643bc02381071a8213cc27c90f9125219b4707848507721c8a08bc10100d6025c7cc84252c89040607d8049820201241544101812e4294212937680d70584035409782c2025c035c06b03263d2204bc101012e03ec8b440978202406407a8663032645a40478d410482054c958848d012e55849374101820209e40c98d4101ea198c0b0805d285618cc4e892c0820f4cd4268854e8203106c00340fd807a5a7c02840fb800e03ec33181531a2103ee0b0866300d60124003805d07b203ec20d933f11ca0fec18f84f91246383a07dc04900d6017424b800708364baa035c663001201ac01983c112da06340a9800708364cfc1d688e51a260ffc70c84010c625a8c95284f3007e2e940c440498092198a078ca5f282629aa024c00904fe023c81483350012001c99994af04f6023cb0280bb1972106c12085808077002402e8da526f21e6475d4007800e422c01d81530cc5001e0038f83007641042d580f1009226e484380fb0fce20fc1c083db023e4cfc472906d0936272c2e190832bae062c44b91b9206903ee82085ab068501260038f830d1200ec82081a120c20174024844b20d903c6344803b211219040c6904120d2080407886030c0a12c40d09077209634d484240078d1200ec82085ab031a001c00480330282423c43e903511ca37ac82084b72b02035484184b92846) (q (ReplayFast.packedGroup 6 0x26aa069c00b2d6901f603e902c8197074c22c40c588c20f32056c10d01ad02362ec801081170ab4595810703c9019e236976a80cb4bfc0d38564809b023448c403b8c7a575200dc00b0bf9005601d801b009a0a9c04582af004a36d40328a3300ce0044160801501b900ee00d804d054e0abc012808b050a02540088db5001602bc054806324fe04ca00ac01b009a0a9c04582af004a36d4032803b1466019c008800b0582017451f801504421ca471284c5018100ee00d804d054e0abc0128065011628cc00d804d054e0abc012808b1b6a019c008801b009a0a9c157802500ca198c22294eb2d320aac0458db5001602bc05495cb00760a1404a813328fa049493f40658016006c02682a701160abc01280ad1e0a031413e815300ca0b7c17380ed04110316b16976f13b2171407940ad811609f4b7a800b078209da026c08b2a72002c026808b029e054c7788065878201749bc942b2ede5a42026c04d01160194a9c8a5e80cb241404596f51c3e14eca16817d2aa5013600d838f054a02b40a7401b80160134543801b011603146da8a770622032c5198a890022177c032802f02160d3452140cb80160134543801b011603146da8a770622004408f8a8900ca032c24b85c51aca034c56040cb950e36d453b8311023e2a241b6806580d62a0c9d68a42809b0314aa580650036013448282b10116002c00883c112da1f5c13e89d904ed019600d836d009b006c026806d0021013600d82b10116031406a954b1336013406c8b06809b022c06a899b009a006c158800b018a4de4aa5806518321714065834b17e25184162894103763024a5b80d313da06fa06ac0c5011636d4065800b0982031424b801b0562022c00891d900da177c3ca8c190a620eb40df80d501bf14ec77040d581ba131481140cb818a552c09940c5ae16053a00dd70b16d2296400d84690021006e0658aeb018a019c0a78b5f14b22da40eb800b015e0044a958889112221cc4098835018e2d6c45189311e5e0d240df80df0035032e062806716be2da452c800b015e022ca3e8e7116ba228c5bc82c528c21dac19f829d130503160a780650117032c0628b69019603141b4837700ce296404590f5020503161b481030116035406282ab06ee3062045c0cb06d20dd4045410386d2032c1ae803a81ab032c06282af004a552c08140c58016032c057836906ea0d741bb808b14be00ec033878b14d603144428634818b002c057881b018a393435c86c1057a50f452d40cb86d20dd41ae8377019603541588b0718322fc4081d0f502650356065837706ea002c5218a7715122a1c1888a77229620cc44686351505032e1bb835d06ea002c15282a7183207ec54f8ab90efe032c20386bf018a22141568133075215a2065c2a500160a9c55c837718320d7454f837503f60d142758af7019623644468f890265033e08f8d54818b1c0c1c2881b031e0a2ca34401b89d6006a045caeb1c5a2bc2033cba116de0aac538403b93d62dfa00dc9f314cd002e005801b13e900de01b8024803700ec00584ed079e379400584ed079e11cc00d403b8076019c16a827d0076019c16a82d9001609ac13482f307ba265c73a406780ce022c13c815305cd022e01d88bd00161ed4033808b05ce0ddc66193f7001621ec0088471258e3ac4975861b0049022e19d827c80cf50bc00587b502a60b9c1bb8cc31e1e09ec0338025049a00dc0628083acf629aa033c00b0f6a054c173837719863c3c13d806702020ad41598a49018a2a7a033c00b0f6a054c173837719860d14787827b00760af40418a53154a2adc0e8806681071ed400582b1166631ec0e780678e060c9c410888d0f6a002c277802327e6040201dc03b00c3054c171403b82a600ec16f8375010500ee005807f04fe09ac007803b29c20414389829f1c56018201dc27f04d6581413d800f0016022c42682972d9604fc4b983671352142c23c907e806f290415b8af080171e64005803700de47e42f681030cb600cc033803700de47e432d81530066040c2f6800b0f321bcc4d4803b019e06a2033c6f302a626a406a805d019e09fc135829713fa58140b282e2806f1e6401b931b25ee004409a87b500ce0a94158844714f504d615c8036825b19046958de516bd049657880630215048601b807e80bf3504a1540098012050409c813f00ba048421e807b07b2017c4d7830082430994004814100ba17140828111116a10344b9411b9b8201ec047411788de1054999410f8bb636e2084c29711d5041e0ea8a5082032b7c59297248043008414a40fb80420e22079c021033903be0108e9080c3008403040e98042057a06dc021062d0016010800481b3008418440d78042486a06ac0210ac50346010890c819f008438740b380421b3a058c02110b502ae010859480d35874606405585ce054c02a82572da6173c02c84ed025601dcb2582dd00d206f405880b701e624da034c1432c9603a4b7a838880b310d46e0825680ab0154352404d809a00bc0348fab1ffe3f2c53e840b1fe601647fa404d809a02ac034806f0509013603480ab050a5bd47ff83c11f56105c2058ffb1fea5634ac491eb266a06047fc804d09e61fdc80040ab88f201a67fb84131ffd01961428035806a054c4c04035930202741bb819b0ede01bc0c1805c803f007c0328035006e) (ReplayFast.packedGroup 6 0x2b600181008143000cab7409380062f92048c003165d023e0018c648047000c01140878006048a03fc00301a501f6001872a80f7000c46840798006586a03ac0032b7d01be00192be80d7000c6c3405f800617f202ec0030f3d016e0018aa48097000c606404580062ada021c00314a501060018cc0807f000c65d4037800630f201ac00315cd00ce0018a848053000c5fd4027800630da00fc003162500760018bea8037000c61f401986ee1acc00c804105cd006604e86508027004c001801916660ac45294019856a0acc5244013800600da000c00502a6004400b800111ca0a1412a80e5032246e2000c0170022004c13c80010032095416a8d828033006420883e307ae401200cd2eb082e48ac80a40138026005e001801a802709540078b7d0ca1003600184788013000c03f400582e6000e006800900060014009805d002e0d4c32d8027002a11c421f80b927ee0a1406b89cb182a09ac18281e111cd005e001800d00ba005c0048445002611c421f83e5003d005e0018005001a3af2004c0030026002421e808e8013003402e4003801a017401480170852004c24b800300121ef46e08437001a4fe4a57968b003a364a00bc003002600a4318800d0b8a01ec2228017003e4de4b6680330bda15fc11280190022054c0028285023a0d14aa580352ce9005e001802900f617140068631000a004c08f801726f20894b668019006615fc2f68285068a0a447df8035805210b40018153000a004cb029455006a051c4b940178052000c03d842d02a60034002801727f2035c048830106c60b8c17f88e6802f000c01485c5001a18c400280132856005c019857d1aa100ce06d8da4800700a431886610cc61e743cc8005088a00cc008801f000500ce006803f0065000e0019674807f00a42148662806700141f84029800a3c8200ed503089605549cd84eb2365003600280130c82018c4b6806b001a59cc98b821900b63984014801d0836487c1219674801b552c0478631012601ac019803f002625b40028043001a011462980dd156a248463c80cf04fe0e1c65f4045808a012c002802713f609fa025c005016e009c804827f0c220eea022c45b0c6200140098015066a033c13f874b016e09ec59b825f04da3f7411f83bb06b50036049804300d6022c0478631006600fc006801312da018c00280450f22116c02583110ada221440d805f002a0e4406780b704f601bc62e8b0115de196448c406f8026290453880cb14b9017e035804501c20d143b740578a660b0a025c06300960d743b7404b802602bc22d808b000a012c15880570f2a04141bb890527ce0b9c384849880af2c9c5ac94128097116c52a80e7154e033c56d8ae8808b024c047863100d600cc01f80050026012c0228015019e09fc13d825f009e0c441588ae0809f2bec5358bd30fd62e22025cc5300960c4449096328097248457640458026024c629804300d6022c019803f00c60114570845f16a62b843d792e710620e6c3be851500262484647814b0fa614e42938b5906be0e0a022c08b06221e2c15c81b101e22bec254839a806b314c4a481c702da399a019c01300f2013c029908f22a200cc331808f071a0114002891901f209fa019c00500660f04009807900a6423c8a8801512da02c40478005028608da002c01300fa001403787990cca001401a85ed00261db4319819500b900d68fc8005802600140258015237e00d40508087081646d201ac0050216004c02580152a9600d4006805d092e50ac8e8855f1969012e3198dfd015a017c002863300ba015c96082790096004403a8b1b06d501d60a98ef2809718cc025954b094600d4009805d00ae50d49608279223646c425a8b8f00da515a02bc1b50386015c07589d0800b031c02e801300ea197432d83c10b8a00147ae863f1a8250ac132808f045a4fda03ac0c700ba552c021805f002613ac1328dc1011e0e344e895211b52110c00a80a1286a4b0413c82db0abe00d400981b101822e3c03a40c78cc6017c02e84eb0235017e009810704ca4e6c063805d00be004c083826500ba125c9cd80c701fe198ca9084451a82007c10f40c78026031c0ed890300b9041e01a8ad927f207ac11686331bfa0cc207fc0350026005431980ff03d62b6496040ff802600543198dfd01fe02b604f80ac81ff004c00a86331bfa50e4009801513a208b49fc40a1815a028207cd57b02c6364a073c53314a903762158b308053580c91f96f101f1004e0148012803b0074008904c80b7016c06e804b080a01ac08f855320cd0376025807f009601f64b6806b18a9016e025805b0432012c202865b03fe0f0413f807d022204dc09e8ec512be0ccc378407d809609fc202896d01fe037483393171a6a563491a8181112e01f206ec04b080a102c13f865d0cb601ac0ff83c112da111420b841b20c6417c826810507fe039c00a94e103020edc13480dd08fd016e03f806b0ab1012e7f7818523ae012c21291f28097475c07f8107030a3ea40258ff12bee102c2098fe51fce56141b5805b08e211e421689a3025d012e7d481530816104c7f28fe700963fa4256958506d6515a083c05d082611e47f34105823e01fc23c933282070ddc079c0f30d52226a079c3b1001639bc0b940ed8a72250a041cb25010503763b883f681af005c1ee40d5821a)))) (q (q (ReplayFast.packedGroup 6 0x43d400f402980522ff40018bf8805300a40818bfe805300a45fc8a750086008c022803100ce2c12022c7b501b500de0108c40805703cc00ec02b008600dc4bf83a100de00740df809d162a00fe297846d0f1a026c5a480a501310076011801d162a0dec2a388f0803b00741a2947e803b0e840378c0f09ea00da001c00300b60ddc01a400380b60ddc04e80570f121a2435981bf0006007c0258f89111223141d1801d06c200a4460808c8007016c35981bf0d12008c02b802b2d7e018c444852f118a019401f8e530006301c42780bc8007016c015805700461a24032803f2d7e222446283770d6204ac05e85d92d8200bc022807b0006094c0434065ad7e224441a8889118a1d643748c00807f0d1401f96f505ce016c04e94392c1a016a01fc3452dea008c1a2802b00ae016c01f82dd0d125afc44488c500ca03ec05e82c70bb25b04022807a80cb01cc011403f80460d1416c803f04c2055c0f6830104aa085c077403f8f121acc0df834500c614bc07a82d90d6211b4011809317e24b2c01f806517b6025440b81311dca09cc1804093ad7e221c3e8814b02e1018e344809d01725b042ec8b0880b7015c01580210046304400d809103920bf41868bef01262c5c086805b00c5024e1a28023068e02fc5ff4057ae0e015c011402b950e008454483a114ee027452180330f0e008cb068377012a09f4b7a808d14ea03a453986c1061a024c0df802b0bb229e2049c6b31eae08b2046c34702960714b9c8517131e06fa01fc1d90d820c340fe810f1bc10086010803f00eb074c0ec8a432e0e29da01fc0210066118449e8891106a01d4521970b004229dc01f8e4280eb008c0108033127a221c45c861b0a620dd4b838a770ff229d40ed810d05ee035409382dd013e24ea033c10d00b611d409d810a80c704340ed81290dfa4bca02dc0a313a2018c033402180421c6c04b80228043008458a970b003e2c1c5b0805b037e2c242ec82fd2d820d143448ef280b70dfc23681d70f061a449f9852d08460bf41ce96c1110a1b7c38f8643031d00fe011806f0a6a1c6c0608adb1112036c462835d050a03a403d803f008b1b041d186e3011a012a01fc6891de6034a010c4630136322401f8045056e008202bcfbf06d25bd4a1c876f00e620da010c0232e162fc41ae96f50ede09f4142825d1a820082022c02900460d743b782851a8203a4b8580c6807f118c021905500625c2c025403188c61e0c01f94fd0062029c04d853500ca075c30d8207073a0444ad185c8808708a4011403580020b9a011c0150009003e021805b006a5d540224001801e00047df8369021a1942000c023028209740068000804701b4002801900ae005407a94a5021a050408a80130abe008c5358a5d0a5e1062036c0170009015e15882b7004900b61ba802d01be042a016c05709d6015c251810d06ea017c08580ab05e2023c00682e7276a368c8ba8fad220e03f4016405786ea042c05580df1e85006600c80418016001201fc1d700ad00ae7418f88803302a400c802b007e01fc65e8041193e2cd40368b48807f00e401580a9012600640578b3100ea0ed401f846b015a01b41f488530f821eba03ac0af003200ac04580a900ea00fc44c8ca51efe041460540af8152017c00c89c9076a0142015c05f005602ae1ba81db021a042c84784092d4900ae1ba8019015600aa054c09300be006455c80a906ea042c055c0df120902a60228ab51556119c00c808b149205ec4448885110e222c46288790fa222e445781070f2e2a3453b8371153e052c0558377015e1b943449693016e145c0548ab2816f2aac2a083ad155d02be0bd888510361ae43a9943d057a185c19640ab953e2924022878d15760ea425a80c8815355641bb8361153e4d7c1f582bf062a4c8410d9619015500660578ba1013a00945c880af1742297c23580a9016e006411e8006816f2e441d68b94815302dc5cb802501521b6c04980af17422e6c52f8d2b16be017c238811b07920f1c21482bf2c3202ac50694e0816f009405486db01262e445cd8a5f1a562d7c2288b930c7a02dc26782a11b820412057ca5f004a2e4423580a90db6024c02f861b001a4aba054c0af09de02bc52f810317422e6c1aa8b970152018c0858af1004a2e54a5b8b99019a114c5bf40cd928e297c01280cd06ba078c5af40a9815e13b45c88a5f015e01fc012878d172e549c228806711122e4c054887316be04141da8dc1281e2dd208dc3551722297c044812c81bb1ffcb5f4051801a0142044c6db01b90136044804c82230f941fa410f8a2e0f42064c70301924cacaa28c91265a1af435d93228193206c3c6932b0e063934aa283730696324430c92db0cde0322052c065014a029c01880f7075a103a083c6c1061e043a04cc09b01310416006950281bb177c06e410184f22d4207fd2c1046a1dc4a1e40f982a60142078ce4d278a0af448d40eb81361ebc48e80a5014e00c420740e786ea09f404e82552c0a38cc0f5822c81c30d34012878120aa14d4b6e8e411ce2071c44388b90a421cbc53487031282032a06ec357004900b65ab8e0f222e458a001c003005901a600180688073000c01c40db8006098a06bc00302fd0096001802481a7000c75c40cf80060aea065c0030499031e00182228183000c59040b9800606da058c0031985) (q (ReplayFast.packedGroup 5 0x20c00980cb1ab602c2010c079012202e403880da803f09fc33b85af05c614342b3876905fe0c8a00ec08b00f2024405c8adb01b5003e00f825f2e1600740028229003208fc15882b32c0a0a141ae960d001d007e13f801d8452002423d401b8032009400d82fd06064e7a00dc025068a2edc13e825f01b9000e001801b003a0d1402b8a7700961e34010803706f6007a010c021003600741ae80308043006c001805714ee012c3c6801d068a216400fc365160e4b7c014401d80360074010879b0036007438d8031004202d400e801b000629dc025846d160e3904444887300420a1438d803100b6007c0f58034803f008c001805b037e08545ee8761181213b41028c06803b006c00180570056304200dc00300ae302a001c027003e00cc1bb947f004e007c019801d000600fc588838f00f225dc541801b0f1e010c0df804522520d845f4830d0eb220bc41988c50faa1efc23e84650a7203ac0a480f702e10116013801d0006006c541838f00f200fc58881bf03aa033c419846501d9007e013801d00062a0c00d801f007f009c00e800300460dd4b1888f1098a305c1d681be803b30e400e8036806700dc61d40278066009c04e80b5006100ce0138033043a00fc0228531162d01160138533007f00cc0118045007e2a040b1871706ba09bc2c584e32976034412e82cb01f500fe0228027003600cc10e8e53068a00fc58784ef09da154c49f403f8066010c00d82b7004e0874b6e898509de00fc0df4045804e076400d803908ce5b6c44388b90fa2221443c80330046087410a835d00b606fc0318a89148601141de94e680c7016c0df888910e6018c581820509da2c32031c01b004e06fc44488732dba2fbc10284ed1861016e3568ef2808b2a242bc8a428067009c0158030804f2a0c00d82b70009007e6e98b108037007c00d80270057008c1bb85cb000600aa00fc71b003e00dc013401f80721c6c022801f069a00cc013803108d20d7413e8285012a05dc07a822d09de07aa022c0b5004e00c6022803101220012018c02900b6018c018803280c7011459580290e0601942368063160e0d2c29a8e41110a221c40d87d1117203c434492da80c71c0c0314065808a2cac0148703148e031202dc0290e06011402d803314ee01d4031c3490189016e01b804500fa00a402d804b00c606fc1ba811880c70d24381852d0946075c011846305da221c45c872f0d12581407381c11e1d016e0eb80290e060114236805b037e14b403180691159018e1a48e5280b7075c0148703006e03141a28118808b1ed41d08045006f016c01b404580525c1c1d08c3b1506009c2298b108063) (ReplayFast.packedGroup 4 0xb740078015002e27441ba800b04f235040118015000e03fa005c015000e0b741bb836906ea0d74007855f04fe097c00c80250d120ae4002804f0016004c07090c4802f001c00b4029800e0004030401780020b8a00ac001001e001c03982e2800f0054003801700020b9c33d8033006a00a414294a51bea5a9201ac2e704360a1413e826d0ed203bc35a81ea8067003c56c8cfb05361ad4b0c81eb050900a600780d88037054c01a40178046003c12e801582a600d4003c00105ae00e40078029002a006c002801706d200dc0028007088a09e40194037802a001c00d80e504f236ac007835d06ea01ac01b80470896030a01bc00f000a0f0c0f987e5115237d4010800f041a21eca2a81790cd63584050403382260ddc1b4837506ba025404880b901b6322403c403185fe02ca00dc00f0b5e097402884970f7a0f541648768802b003c12a89d1002a077c1d287650542008a00ac00f04aa001c00c89d1057a042c116835d06ee0a6c001801500361d02015c08900fd001e0078007005308a4036855e800f00e400780291b560eb400283e3001a001c0c480bb072900a60068116801f00040078377013a1dba007c08f001a0024002804904ae01dc04b876f0ab20d7400883ad001201248ba800f04fe0624080864f1905009e04580250572))) (q (ReplayFast.packedGroup 3 0xb9c1bb825700a620dc001827f009a017413f8257000a000c07185af05ce0d74171801f0ace00d2001c0410072000400d803f0be200940018015006e0954005802905c613b437d80850ace005c01d8470803700fc00d835d06ea040c00e403f84ba13b402c8050803b1ed400e402584a600942388abd024100760358005007e007201ac043058e00d200ec28700390086143802080072b6400140438212000a01fc28701ad00de1b78002806b0a1c68f403390f6000a003c0071e7100a6b628002804b53840014023850e2b3a00bc0071c4d0056475800280274fdc001400f800e44f2005c20f0005001e0148001000e) (q (ReplayFast.packedGroup 2 0x9a004c001000a0044b85802a800f0004001802c800300040058153000e20dc006800b05ce08b4787835d06ee00140088009002e00840194007801a001a005c25d00160014008800d01f2001c12b800b00b2173cb698055035a008c13c80128017002c1718257000a00441168081007a00c461a80508017) (ReplayFast.packedGroup 0 0x1800100be0024002800f2e16001c00c807f07220c44017837706ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37210 : (runProg 6 (evenMask 217) (s37210,get4 s37210 0) p37210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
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
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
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
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h72 h76 h82 h86 h88 h90 h92 h100 h102 h108 h112 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s37210 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3543,Z6838,(R u1 Z4 1)⟩,⟨Z935,Z4640,Z7611,Z935⟩,⟨(R Z1922 u102 102),(R Z5454 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2700,Z6168,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z221 65),Z3749,Z7015,(R u65 Z221 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4808 u72 72),Z7795,(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2089,(R Z5670 u100 100),Z2089,Z2089⟩,⟨(R u113 Z2955 113),(R Z6302 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4004 u72 72),Z7157,(R (R Z485 u12 12) u26 26)⟩,⟨(R Z1388 u92 92),Z5072,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2330,(R Z5843 u112 112),Z2330,Z2330⟩,⟨(R u63 Z3127 63),Z6570,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z706,Z4362,Z7331,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5248 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),Z6032,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),Z6723,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,Z6873,(R u65 Z29 65)⟩,⟨Z965,Z4688,(R Z7659 u92 92),Z965⟩,⟨Z1989,(R Z5484 u112 112),Z1989,Z1989⟩,⟨(R u63 Z2811 63),(R Z6202 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3794,(R Z7044 u82 82),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1180 u88 88),(R (R Z4839 u72 72) u100 100),(R Z7817 u118 118),(R Z1180 u88 88)⟩,⟨Z2135,(R Z5716 u100 100),Z2135,Z2135⟩,⟨Z2997,(R Z6378 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z531 15),(R Z4048 u72 72),(R (R Z7207 u82 82) u88 88),(R u15 Z531 15)⟩,⟨Z1464,Z5125,Z1464,Z1464⟩,⟨(R u38 Z2353 38),(R Z5871 u112 112),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3188,Z6603,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z728 15),Z4460,(R (R Z7432 u92 92) u118 118),(R u15 Z728 15)⟩,⟨(R Z1655 u92 92),Z5267,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2546 49),Z6067,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,Z6747,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R Z6910 u82 82),(R u65 Z66 65)⟩,⟨Z982,(R Z4751 u72 72),(R (R Z7687 u92 92) u118 118),Z982⟩,⟨Z2028,Z5508,Z2028,Z2028⟩,⟨Z2859,(R (R Z6228 u82 82) u118 118),Z2859,Z2859⟩⟩,⟨⟨Z372,Z3858,(R Z7094 u88 88),Z372⟩,⟨(R Z1259 u26 26),(R (R Z4862 u72 72) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2169,Z5750,Z2169,Z2169⟩,⟨(R u63 Z3025 63),Z6426,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4196,(R (R Z7237 u82 82) u92 92),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1497,(R Z5155 u100 100),Z1497,Z1497⟩,⟨Z2380,Z5966,Z2380,Z2380⟩,⟨(R Z3224 u118 118),Z6642,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4514 u100 100),(R (R Z7511 u88 88) u92 92),(R u79 Z750 79)⟩,⟨(R Z1788 u33 33),Z5297,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2622 113),Z6098,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3399,Z6772,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3686,(R Z6975 u92 92),Z139⟩,⟨Z1037,(R (R Z4774 u72 72) u100 100),Z7731,Z1037⟩,⟨(R u38 Z2044 38),(R Z5615 u100 100),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6266,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,Z7125,(R u65 Z434 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z4899 u72 72) u112 112),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u108 Z2225 108),(R Z5782 u100 100),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3086,(R Z6478 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z659 79),Z4318,(R Z7271 u82 82),(R u79 Z659 79)⟩,⟨(R u90 Z1533 90),(R Z5212 u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6002,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R Z6694 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4564 u100 100),(R Z7549 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u34 Z1830 34),Z5435,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2669,Z6136,Z2669,Z2669⟩,⟨Z3489,(R Z6818 u92 92),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3555,(R Z6854 u118 118),(R u1 Z12 1)⟩,⟨Z940,Z4656,Z7622,Z940⟩,⟨(R u38 (R u34 Z1929 34) 38),Z5459,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u113 Z2738 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,(R Z7020 u118 118),(R u65 Z232 65)⟩,⟨Z1130,(R Z4812 u72 72),Z7800,Z1130⟩,⟨(R Z2107 u33 33),Z5692,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2965,Z6338,Z2965,Z2965⟩⟩,⟨⟨(R u90 Z491 90),(R Z4018 u72 72),(R Z7168 u118 118),(R u90 Z491 90)⟩,⟨Z1393,(R Z5092 u100 100),Z1393,Z1393⟩,⟨Z2340,(R Z5849 u112 112),Z2340,Z2340⟩,⟨(R u127 Z3152 127),Z6578,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z712,Z4368,(R Z7340 u92 92),Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5254 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),Z6038,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),Z6728,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R Z6881 u118 118),(R u65 Z34 65)⟩,⟨Z970,Z4700,(R Z7667 u92 92),Z970⟩,⟨Z2004,Z5491,Z2004,Z2004⟩,⟨(R u63 Z2823 63),(R Z6207 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3823,(R (R Z7051 u82 82) u118 118),(R u15 Z308 15)⟩,⟨Z1189,(R Z4848 u72 72),Z7827,Z1189⟩,⟨Z2143,Z5731,Z2143,Z2143⟩,⟨(R u90 Z3004 90),(R Z6390 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4140,(R (R Z7212 u82 82) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1470,(R Z5138 u100 100),Z1470,Z1470⟩,⟨Z2358,Z5895,Z2358,Z2358⟩,⟨Z3197,Z6616,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z734 15),(R Z4476 u100 100),Z7465,(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5272 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),Z6075,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3323,(R (R Z6752 u82 82) u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,Z6925,(R u1 Z92 1)⟩,⟨Z986,(R Z4757 u72 72),Z7702,Z986⟩,⟨(R u38 Z2032 38),Z5597,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2871,Z6234,Z2871,Z2871⟩⟩,⟨⟨Z377,Z3863,(R Z7107 u92 92),Z377⟩,⟨(R u90 Z1265 90),(R (R Z4866 u72 72) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2178 108),(R (R Z5764 u100 100) u112 112),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3049 127),Z6438,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4210,(R Z7257 u82 82),(R u15 Z619 15)⟩,⟨Z1504,Z5176,Z1504,Z1504⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z5974 u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R Z3228 u118 118),Z6652,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z754 79),Z4528,(R Z7532 u88 88),(R u79 Z754 79)⟩,⟨Z1809,Z5304,Z1809,Z1809⟩,⟨(R u113 Z2633 113),(R Z6104 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,(R (R Z6794 u88 88) u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z153,Z3703,Z6985,Z153⟩,⟨(R u86 Z1051 86),(R Z4779 u72 72),Z7776,(R u86 Z1051 86)⟩,⟨Z2048,Z5636,Z2048,Z2048⟩,⟨(R (R Z2911 u88 88) u118 118),Z6272,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3886,Z7141,(R u65 Z446 65)⟩,⟨Z1341,(R Z4903 u72 72),Z1341,Z1341⟩,⟨(R u108 Z2271 108),(R Z5786 u100 100),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3095 u44 44),(R (R Z6486 u92 92) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z688,Z4326,(R (R Z7276 u82 82) u118 118),Z688⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5218 u112 112),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R Z2477 u44 44),Z6007,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3252 127),Z6699,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4574 u100 100) u112 112),(R (R Z7555 u88 88) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1843 u44 44),(R Z5439 u112 112),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2680,Z6144,Z2680,Z2680⟩,⟨Z3496,(R Z6823 u92 92),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R Z6861 u118 118),(R u65 Z21 65)⟩,⟨Z950,Z4664,(R Z7632 u118 118),Z950⟩,⟨(R u38 (R u34 Z1935 34) 38),Z5463,(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R u113 Z2745 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3764,Z7031,(R u65 Z239 65)⟩,⟨Z1150,(R Z4830 u72 72),Z7805,Z1150⟩,⟨Z2116,Z5707,Z2116,Z2116⟩,⟨Z2977,(R (R Z6354 u88 88) u92 92),Z2977,Z2977⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4032 u72 72),(R (R Z7174 u82 82) u88 88),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1412,(R Z5098 u112 112),Z1412,Z1412⟩,⟨Z2344,(R Z5853 u112 112),Z2344,Z2344⟩,⟨(R u127 Z3163 127),Z6587,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z716,(R Z4432 u100 100),Z7363,Z716⟩,⟨Z1617,(R Z5258 u100 100),Z1617,Z1617⟩,⟨(R u113 Z2537 113),(R Z6046 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3274 63),(R Z6736 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3617,Z6892,(R u34 (R u1 Z39 1) 34)⟩,⟨Z974,(R Z4712 u112 112),(R Z7674 u92 92),Z974⟩,⟨Z2010,Z5498,Z2010,Z2010⟩,⟨(R u127 Z2840 127),(R Z6212 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,Z7071,(R u79 Z341 79)⟩,⟨Z1199,(R Z4853 u72 72),(R Z7832 u118 118),Z1199⟩,⟨(R u34 Z2153 34),Z5736,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u90 Z3009 90),(R (R Z6396 u88 88) u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4160,(R Z7226 u82 82),(R u79 Z555 79)⟩,⟨Z1479,(R Z5144 u112 112),Z1479,Z1479⟩,⟨(R u38 Z2362 38),Z5954,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3201,(R Z6622 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z742 79),Z4496,(R (R Z7501 u88 88) u92 92),(R u79 Z742 79)⟩,⟨(R u38 (R u34 Z1730 34) 38),(R Z5276 u100 100),(R u38 (R u34 Z1730 34) 38),(R u38 (R u34 Z1730 34) 38)⟩,⟨Z2594,Z6086,Z2594,Z2594⟩,⟨Z3341,(R Z6757 u82 82),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R Z6952 u88 88),(R u65 Z116 65)⟩,⟨Z990,(R (R Z4764 u72 72) u112 112),(R Z7710 u118 118),Z990⟩,⟨Z2036,Z5602,Z2036,Z2036⟩,⟨Z2880,(R Z6246 u92 92),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z411 1),Z3873,(R Z7112 u92 92),(R u1 Z411 1)⟩,⟨Z1280,(R (R Z4885 u72 72) u112 112),Z1280,Z1280⟩,⟨(R Z2210 u44 44),(R Z5769 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3057 127),Z6448,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4228,(R Z7262 u82 82),(R u15 Z634 15)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5186,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2399 u102 102),(R Z5982 u92 92),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3235 63),Z6663,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4538 u112 112),(R (R Z7537 u88 88) u118 118),(R u15 Z761 15)⟩,⟨(R Z1814 u100 100),(R Z5308 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2647,Z6110,Z2647,Z2647⟩,⟨Z3452,(R Z6800 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z164,Z3718,Z7005,Z164⟩,⟨(R u86 Z1058 86),(R Z4783 u72 72),Z7781,(R u86 Z1058 86)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R Z5648 u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2929 49),Z6282,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3946,Z7148,(R u65 Z452 65)⟩,⟨Z1355,Z5062,Z1355,Z1355⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z5820,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u108 Z3100 108),Z6498,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z693,Z4344,(R (R Z7288 u82 82) u118 118),Z693⟩,⟨(R u86 Z1541 86),Z5235,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2511 49),Z6018,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),Z6706,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z4584 u100 100),(R (R Z7566 u88 88) u118 118),(R (R Z886 u22 22) u26 26)⟩,⟨(R u38 Z1879 38),Z5443,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2688,Z6154,Z2688,Z2688⟩,⟨Z3505,(R Z6828 u92 92),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R Z6867 u118 118),(R u65 Z25 65)⟩,⟨Z960,(R Z4678 u112 112),(R Z7654 u92 92),Z960⟩,⟨(R u38 (R u34 Z1942 34) 38),(R Z5470 u100 100),(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨Z2764,(R Z6192 u82 82),Z2764,Z2764⟩⟩,⟨⟨Z258,Z3771,(R Z7036 u118 118),Z258⟩,⟨Z1168,(R Z4835 u72 72),(R Z7813 u118 118),Z1168⟩,⟨Z2130,(R Z5712 u100 100),Z2130,Z2130⟩,⟨(R Z2989 u26 26),(R Z6368 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4040 u72 72),(R Z7193 u82 82),(R u90 Z504 90)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5115,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2349,(R Z5864 u112 112),Z2349,Z2349⟩,⟨Z3175,(R Z6594 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z720,Z4452,(R Z7397 u118 118),Z720⟩,⟨Z1629,Z5263,Z1629,Z1629⟩,⟨(R u49 Z2542 49),(R Z6055 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),Z6741,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3632,Z6900,(R u34 (R u1 Z44 1) 34)⟩,⟨Z978,Z4722,(R Z7682 u92 92),Z978⟩,⟨Z2019,(R Z5504 u112 112),Z2019,Z2019⟩,⟨(R u127 Z2849 127),(R Z6222 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z349 u72 72),Z3847,(R Z7088 u88 88),(R Z349 u72 72)⟩,⟨(R Z1204 u22 22),(R Z4857 u72 72),(R Z7851 u118 118),(R Z1204 u22 22)⟩,⟨(R u108 Z2163 108),(R Z5743 u112 112),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3018,Z6414,Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4176 u112 112),(R (R Z7232 u82 82) u92 92),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1491,(R Z5150 u100 100),Z1491,Z1491⟩,⟨(R u38 Z2366 38),Z5959,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3215,Z6628,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z746 79),Z4504,(R (R Z7506 u88 88) u92 92),(R u79 Z746 79)⟩,⟨Z1771,Z5293,Z1771,Z1771⟩,⟨(R u49 Z2598 49),Z6092,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,(R (R Z6762 u82 82) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,Z6964,(R u65 Z127 65)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z4769 u72 72),Z7720,(R (R Z1020 u82 82) u92 92)⟩,⟨Z2040,(R Z5609 u100 100),Z2040,Z2040⟩,⟨Z2885,Z6258,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z421 1),Z3878,(R Z7117 u92 92),(R u1 Z421 1)⟩,⟨(R u90 Z1324 90),(R (R Z4890 u72 72) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2218 108),(R Z5773 u100 100),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3068,(R Z6467 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z648 79),Z4244,(R Z7266 u82 82),(R u79 Z648 79)⟩,⟨Z1529,Z5192,Z1529,Z1529⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5996,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),Z6671,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4548,(R (R Z7544 u88 88) u118 118),(R u15 Z768 15)⟩,⟨(R u34 Z1821 34),Z5312,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2664,(R Z6122 u92 92),Z2664,Z2664⟩,⟨Z3460,Z6812,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3733,Z7010,(R (R Z190 u72 72) u100 100)⟩,⟨(R u86 Z1110 86),(R (R Z4803 u72 72) u100 100),Z7791,(R u86 Z1110 86)⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R Z5659 u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2946 113),Z6290,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z3992 u72 72),Z7152,(R (R Z480 u12 12) u26 26)⟩,⟨Z1366,Z5068,Z1366,Z1366⟩,⟨Z2326,(R Z5833 u112 112),Z2326,Z2326⟩,⟨(R u108 Z3111 108),Z6518,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z702,(R Z4354 u112 112),(R (R Z7308 u88 88) u92 92),Z702⟩,⟨(R u90 Z1545 90),(R Z5243 u112 112),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6024 u118 118),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3261 127),Z6713,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z917,Z4632,(R Z7603 u118 118),Z917⟩,⟨Z1912,(R Z5450 u112 112),Z1912,Z1912⟩,⟨(R Z2696 u100 100),(R Z6162 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3525,Z6833,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,Z6849,(R u1 Z5 1)⟩,⟨Z936,Z4644,(R Z7616 u118 118),Z936⟩,⟨Z1923,Z5456,Z1923,Z1923⟩,⟨(R u49 Z2706 49),(R Z6170 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3756,Z7016,(R u65 Z225 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R Z4809 u72 72) u112 112),(R Z7796 u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2095,(R Z5671 u100 100),Z2095,Z2095⟩,⟨(R u113 Z2956 113),Z6314,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4006 u72 72),Z7159,(R u76 Z486 76)⟩,⟨(R Z1389 u92 92),Z5089,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2331,Z5844,Z2331,Z2331⟩,⟨(R u63 Z3128 63),Z6571,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z707,Z4364,(R Z7334 u92 92),Z707⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5250,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6034 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),Z6724,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,Z6878,(R u65 Z30 65)⟩,⟨Z966,Z4692,(R Z7663 u92 92),Z966⟩,⟨Z1999,Z5486,Z1999,Z1999⟩,⟨(R u63 Z2814 63),(R Z6203 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z300,Z3799,(R Z7045 u82 82),Z300⟩,⟨Z1181,(R (R Z4845 u72 72) u112 112),Z7819,Z1181⟩,⟨Z2136,Z5725,Z2136,Z2136⟩,⟨(R u90 Z2998 90),(R Z6379 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z536 u12 12),Z4124,(R (R Z7208 u82 82) u88 88),(R Z536 u12 12)⟩,⟨Z1465,(R Z5128 u100 100),Z1465,Z1465⟩,⟨Z2355,Z5872,Z2355,Z2355⟩,⟨Z3194,Z6606,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z730 15),Z4464,Z7437,(R u15 Z730 15)⟩,⟨(R Z1656 u88 88),(R Z5269 u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6068,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3318,(R Z6748 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3642,(R Z6913 u82 82),(R (R Z87 u82 82) u98 98)⟩,⟨Z983,(R Z4753 u72 72),Z7698,Z983⟩,⟨Z2029,Z5587,Z2029,Z2029⟩,⟨Z2860,(R Z6230 u82 82),Z2860,Z2860⟩⟩,⟨⟨Z374,Z3859,Z7096,Z374⟩,⟨(R Z1260 u26 26),(R (R Z4863 u72 72) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2172,Z5751,Z2172,Z2172⟩,⟨(R u63 Z3031 63),Z6428,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4204,(R Z7239 u82 82),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1499,(R Z5156 u100 100),Z1499,Z1499⟩,⟨Z2381,Z5967,Z2381,Z2381⟩,⟨(R Z3225 u118 118),Z6643,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4516 u100 100),(R Z7515 u88 88),(R u79 Z751 79)⟩,⟨(R Z1789 u33 33),(R Z5299 u112 112),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2623 113),Z6099,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3412,Z6776,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3697,(R Z6978 u92 92),Z141⟩,⟨(R Z1045 u22 22),(R Z4776 u72 72),Z7770,(R Z1045 u22 22)⟩,⟨(R u38 Z2045 38),(R Z5616 u100 100),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6267,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3883,(R Z7126 u118 118),(R u65 Z437 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R Z4900 u72 72) u112 112),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2229,(R (R Z5783 u100 100) u112 112),Z2229,Z2229⟩,⟨(R Z3092 u44 44),(R Z6479 u92 92),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),Z4320,(R Z7272 u82 82),(R u79 Z660 79)⟩,⟨(R u86 Z1534 86),Z5215,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6003,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R Z6695 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4568 u100 100),(R (R Z7550 u88 88) u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u34 Z1831 34),Z5436,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2670,Z6139,Z2670,Z2670⟩,⟨Z3491,(R Z6820 u92 92),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3557,Z6855,(R (R u1 Z18 1) u33 33)⟩,⟨Z941,(R Z4658 u112 112),(R Z7628 u118 118),Z941⟩,⟨(R u38 (R u34 Z1930 34) 38),(R Z5460 u112 112),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u113 Z2739 113),(R (R Z6180 u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,Z7021,(R u65 Z233 65)⟩,⟨Z1133,(R Z4826 u72 72),(R Z7801 u118 118),Z1133⟩,⟨(R Z2108 u33 33),(R Z5694 u112 112),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2966,(R Z6342 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u76 Z496 76),(R Z4020 u72 72),Z7169,(R u76 Z496 76)⟩,⟨Z1399,Z5095,Z1399,Z1399⟩,⟨Z2341,Z5850,Z2341,Z2341⟩,⟨(R u127 Z3153 127),Z6579,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z713,Z4424,(R (R Z7341 u92 92) u118 118),Z713⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5255,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),Z6040,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),(R Z6729 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,Z6882,(R u1 Z36 1)⟩,⟨Z971,Z4704,(R Z7670 u92 92),Z971⟩,⟨Z2006,Z5492,Z2006,Z2006⟩,⟨(R u63 Z2826 63),(R Z6208 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3827,(R Z7052 u82 82),(R u15 Z309 15)⟩,⟨Z1190,(R (R Z4849 u72 72) u100 100),(R Z7828 u118 118),Z1190⟩,⟨(R u34 Z2144 34),Z5733,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u90 Z3006 90),(R Z6391 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4144,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1471,Z5140,Z1471,Z1471⟩,⟨(R u38 Z2359 38),Z5903,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3198,Z6618,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z735 15),Z4484,Z7485,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5273 u100 100) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6078,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3324,(R Z6753 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,Z6939,(R u1 Z102 1)⟩,⟨Z987,(R (R Z4758 u72 72) u100 100),Z7705,Z987⟩,⟨(R u38 Z2033 38),(R Z5598 u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2872,(R Z6238 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z378,Z3864,(R Z7109 u92 92),Z378⟩,⟨(R u90 Z1267 90),(R (R Z4867 u72 72) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2181,(R Z5765 u100 100),Z2181,Z2181⟩,⟨(R u127 Z3050 127),Z6439,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4212,(R Z7258 u82 82),(R u15 Z621 15)⟩,⟨Z1510,Z5177,Z1510,Z1510⟩,⟨(R (R Z2396 u102 102) u112 112),Z5978,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R Z3229 u118 118),Z6658,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z757 79),Z4530,(R Z7533 u88 88),(R u79 Z757 79)⟩,⟨Z1810,Z5305,Z1810,Z1810⟩,⟨(R u113 Z2634 113),Z6106,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,(R Z6795 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z154,Z3704,Z6989,Z154⟩,⟨(R u86 Z1052 86),(R (R Z4780 u72 72) u112 112),Z7778,(R u86 Z1052 86)⟩,⟨Z2049,Z5637,Z2049,Z2049⟩,⟨Z2912,Z6278,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z447 65),Z3906,(R Z7143 u118 118),(R u65 Z447 65)⟩,⟨Z1343,Z5058,Z1343,Z1343⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5787 u100 100),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z3096 u44 44),(R (R Z6487 u92 92) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z689,Z4328,(R Z7277 u82 82),Z689⟩,⟨(R u90 Z1538 90),Z5219,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2478,Z6008,Z2478,Z2478⟩,⟨(R u127 Z3253 127),(R Z6702 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4576 u100 100) u112 112),(R Z7556 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z5440,Z1871,Z1871⟩,⟨Z2682,Z6146,Z2682,Z2682⟩,⟨Z3498,(R Z6825 u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z6862,(R u65 Z22 65)⟩,⟨Z951,Z4668,(R Z7634 u92 92),Z951⟩,⟨(R u38 (R u34 Z1936 34) 38),(R Z5466 u100 100),(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨(R Z2750 u118 118),(R (R Z6187 u82 82) u92 92),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z244,Z3765,(R Z7032 u118 118),Z244⟩,⟨Z1153,(R Z4831 u72 72),(R Z7806 u118 118),Z1153⟩,⟨Z2121,(R Z5709 u100 100),Z2121,Z2121⟩,⟨Z2986,(R (R Z6356 u88 88) u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4034 u72 72) u112 112),(R (R Z7176 u82 82) u92 92),(R u76 Z500 76)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5099,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2345,(R Z5857 u112 112),Z2345,Z2345⟩,⟨(R u127 Z3164 127),Z6588,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z717,Z4440,Z7380,Z717⟩,⟨Z1623,Z5260,Z1623,Z1623⟩,⟨(R u113 Z2538 113),Z6050,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3291 127),Z6737,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,Z6893,(R u1 Z41 1)⟩,⟨Z975,(R Z4716 u112 112),(R Z7675 u92 92),Z975⟩,⟨Z2013,(R Z5499 u112 112),Z2013,Z2013⟩,⟨(R u127 Z2841 127),(R Z6218 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3831,Z7081,(R u79 Z343 79)⟩,⟨Z1200,(R Z4854 u72 72),(R Z7838 u118 118),Z1200⟩,⟨(R u34 Z2154 34),Z5737,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u90 Z3010 90),(R Z6398 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4164,(R (R Z7229 u82 82) u92 92),(R u79 Z556 79)⟩,⟨Z1481,Z5145,Z1481,Z1481⟩,⟨(R u38 Z2363 38),Z5955,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3209,(R Z6623 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z743 79),(R Z4498 u112 112),(R (R Z7503 u88 88) u92 92),(R u79 Z743 79)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5285,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2595 49),Z6087,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3352,(R Z6758 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3660,(R Z6955 u88 88),(R u65 Z117 65)⟩,⟨Z1006,(R Z4765 u72 72),Z7715,Z1006⟩,⟨Z2037,(R Z5604 u112 112),Z2037,Z2037⟩,⟨Z2882,(R Z6248 u92 92),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R Z7114 u92 92),(R u1 Z414 1)⟩,⟨Z1287,(R Z4886 u72 72),Z1287,Z1287⟩,⟨(R Z2212 u44 44),(R (R Z5770 u100 100) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3061 127),(R Z6458 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4232,(R (R Z7263 u82 82) u118 118),(R u79 Z645 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5188 u112 112),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z5983 u92 92),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3237 63),(R Z6666 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4540 u112 112),(R Z7539 u88 88),(R u15 Z762 15)⟩,⟨(R Z1815 u100 100),(R Z5309 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2655,(R Z6114 u88 88),Z2655,Z2655⟩,⟨Z3455,(R Z6802 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3719,Z7006,(R Z165 u12 12)⟩,⟨(R u86 Z1059 86),(R Z4800 u72 72),Z7783,(R u86 Z1059 86)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z5649 u112 112),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u49 Z2932 49),Z6283,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z455,(R Z3978 u72 72),Z7149,Z455⟩,⟨Z1356,(R Z5063 u100 100),Z1356,Z1356⟩,⟨Z2295,(R Z5824 u112 112),Z2295,Z2295⟩,⟨(R u108 Z3105 108),Z6500,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z694,Z4348,(R Z7289 u82 82),Z694⟩,⟨Z1542,Z5236,Z1542,Z1542⟩,⟨(R u49 Z2514 49),Z6019,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),(R Z6710 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4588 u100 100),Z7581,(R Z887 u22 22)⟩,⟨Z1885,(R Z5444 u100 100),Z1885,Z1885⟩,⟨Z2691,Z6155,Z2691,Z2691⟩,⟨Z3517,Z6830,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,Z6868,(R u65 Z26 65)⟩,⟨Z961,(R Z4680 u112 112),(R Z7656 u92 92),Z961⟩,⟨(R u38 (R u34 Z1943 34) 38),(R Z5471 u100 100),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u38 Z2767 38),(R Z6198 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u38 Z262 38),Z3773,(R (R Z7039 u82 82) u88 88),(R u38 Z262 38)⟩,⟨(R Z1176 u88 88),(R Z4836 u72 72),Z7814,(R Z1176 u88 88)⟩,⟨Z2131,(R (R Z5713 u100 100) u112 112),Z2131,Z2131⟩,⟨(R Z2990 u26 26),(R Z6370 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z512,(R Z4042 u72 72),(R (R (R Z7203 u82 82) u88 88) u92 92),Z512⟩,⟨Z1447,Z5116,Z1447,Z1447⟩,⟨(R u38 Z2350 38),(R Z5865 u112 112),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3177,(R Z6595 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z722,(R Z4454 u112 112),(R Z7404 u88 88),Z722⟩,⟨Z1630,(R Z5264 u112 112),Z1630,Z1630⟩,⟨(R u49 Z2543 49),(R Z6056 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3297 127),Z6742,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3633,(R (R Z6905 u82 82) u92 92),(R u34 (R u1 Z45 1) 34)⟩,⟨Z979,Z4724,(R (R Z7683 u92 92) u118 118),Z979⟩,⟨Z2024,(R Z5505 u112 112),Z2024,Z2024⟩,⟨(R u127 Z2850 127),(R Z6223 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z365,Z3848,(R Z7089 u88 88),Z365⟩,⟨(R Z1205 u22 22),(R Z4858 u72 72),(R Z7852 u118 118),(R Z1205 u22 22)⟩,⟨(R u108 Z2165 108),(R Z5747 u112 112),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3019 63),Z6416,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4180,(R (R Z7234 u82 82) u92 92),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1494,(R Z5152 u100 100),Z1494,Z1494⟩,⟨Z2367,(R Z5962 u82 82),Z2367,Z2367⟩,⟨Z3216,Z6631,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z747 79),Z4508,(R (R Z7508 u88 88) u92 92),(R u79 Z747 79)⟩,⟨Z1773,(R Z5294 u112 112),Z1773,Z1773⟩,⟨(R u49 Z2606 49),(R Z6094 u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3392,(R Z6763 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,Z6970,(R u65 Z128 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4771 u72 72),Z7727,(R (R Z1021 u88 88) u92 92)⟩,⟨(R u38 Z2041 38),(R Z5610 u100 100),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2891,Z6260,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z423 1),Z3879,Z7119,(R u1 Z423 1)⟩,⟨(R u90 Z1333 90),(R (R Z4894 u72 72) u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 Z2219 108),(R (R Z5775 u100 100) u112 112),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3071,(R Z6468 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z656 79),Z4246,(R Z7268 u82 82),(R u79 Z656 79)⟩,⟨Z1530,Z5209,Z1530,Z1530⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5998,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),Z6672,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4552,(R Z7545 u88 88),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u34 Z1822 34),Z5431,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2665,Z6126,Z2665,Z2665⟩,⟨Z3464,Z6814,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z194,Z3735,Z7012,Z194⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4805 u72 72),(R Z7792 u118 118),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2083,Z5660,Z2083,Z2083⟩,⟨(R u113 Z2947 113),Z6292,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z3998 u72 72),Z7154,(R (R Z482 u12 12) u26 26)⟩,⟨Z1367,(R Z5069 u112 112),Z1367,Z1367⟩,⟨Z2327,(R Z5834 u112 112),Z2327,Z2327⟩,⟨(R u108 Z3114 108),Z6522,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z703,(R Z4356 u112 112),(R Z7313 u88 88),Z703⟩,⟨(R u86 Z1546 86),Z5244,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2525 113),Z6026,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),(R Z6714 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z922,(R Z4634 u112 112),Z7604,Z922⟩,⟨(R Z1918 u102 102),Z5451,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2697 u100 100),(R Z6163 u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3536,Z6835,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,Z6852,(R u1 Z8 1)⟩,⟨Z938,Z4648,Z7617,Z938⟩,⟨(R u38 (R u34 Z1925 34) 38),Z5457,(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R u49 Z2707 49),(R Z6172 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,Z7018,(R u65 Z226 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z4810 u72 72),Z7797,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R Z2104 u33 33),Z5690,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u113 Z2958 113),Z6326,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4008 u72 72),(R Z7161 u118 118),(R u90 (R u76 Z488 76) 90)⟩,⟨(R Z1390 u92 92),Z5090,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2338,(R Z5847 u112 112),Z2338,Z2338⟩,⟨(R u63 Z3140 63),Z6575,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z708,Z4365,(R Z7335 u92 92),Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5251,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6035 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),Z6725,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,(R Z6879 u118 118),(R u65 Z31 65)⟩,⟨Z967,(R Z4694 u112 112),(R Z7664 u92 92),Z967⟩,⟨Z2001,Z5488,Z2001,Z2001⟩,⟨(R u63 Z2815 63),(R Z6204 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3813,(R Z7046 u82 82),(R u15 Z302 15)⟩,⟨Z1187,(R Z4846 u72 72),(R Z7821 u118 118),Z1187⟩,⟨(R u34 Z2141 34),(R Z5728 u112 112),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u90 Z3001 90),(R Z6380 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4130,(R (R Z7209 u82 82) u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1468,Z5131,Z1468,Z1468⟩,⟨(R u38 Z2356 38),Z5879,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3195,Z6607,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z731 15),Z4468,Z7454,(R u15 Z731 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5270 u100 100),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2548 49),Z6070,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3319,(R Z6749 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R (R Z6915 u82 82) u118 118),Z88⟩,⟨Z984,(R Z4755 u72 72),Z7699,Z984⟩,⟨Z2030,(R Z5588 u100 100),Z2030,Z2030⟩,⟨Z2863,(R Z6231 u82 82),Z2863,Z2863⟩⟩,⟨⟨Z375,Z3860,Z7101,Z375⟩,⟨(R u90 Z1262 90),(R (R (R Z4864 u72 72) u100 100) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2174 108),Z5752,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3037 63),Z6434,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4208,(R Z7244 u82 82),(R (R u76 Z612 76) u92 92)⟩,⟨Z1500,(R Z5174 u112 112),Z1500,Z1500⟩,⟨Z2384,Z5968,Z2384,Z2384⟩,⟨Z3226,(R Z6647 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z752 79),Z4522,(R Z7519 u88 88),(R u79 Z752 79)⟩,⟨(R Z1791 u33 33),Z5300,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2624 113),(R Z6102 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3413,Z6786,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z147,Z3699,(R Z6979 u92 92),Z147⟩,⟨(R Z1046 u22 22),(R Z4777 u72 72),Z7773,(R Z1046 u22 22)⟩,⟨(R u38 Z2046 38),(R Z5634 u112 112),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6268,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3884,Z7137,(R u65 Z440 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4901 u72 72),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2230,(R (R Z5784 u100 100) u112 112),Z2230,Z2230⟩,⟨Z3093,(R Z6482 u92 92),Z3093,Z3093⟩⟩,⟨⟨Z669,Z4322,(R Z7274 u82 82),Z669⟩,⟨(R u86 Z1535 86),Z5216,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2475 u44 44),Z6004,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3250 127),(R Z6696 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4572 u100 100),(R Z7551 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u34 Z1834 34),Z5437,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2671,Z6140,Z2671,Z2671⟩,⟨Z3493,(R Z6821 u92 92),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3559,Z6856,(R u65 Z19 65)⟩,⟨Z948,(R Z4660 u112 112),Z7629,Z948⟩,⟨(R u38 (R u34 Z1931 34) 38),Z5461,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u113 Z2743 113),(R Z6182 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3762,Z7023,(R u65 Z237 65)⟩,⟨Z1141,(R Z4827 u72 72),Z7802,Z1141⟩,⟨(R Z2109 u33 33),(R Z5698 u112 112),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2968,Z6346,Z2968,Z2968⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z4024 u72 72),Z7171,(R u90 (R u76 Z497 76) 90)⟩,⟨Z1401,Z5096,Z1401,Z1401⟩,⟨Z2342,Z5851,Z2342,Z2342⟩,⟨(R u127 Z3154 127),Z6580,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z714,Z4426,Z7346,Z714⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5256,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),Z6042,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),Z6730,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R Z6883 u118 118),(R u1 Z37 1)⟩,⟨Z972,Z4708,(R (R Z7671 u92 92) u118 118),Z972⟩,⟨Z2007,Z5493,Z2007,Z2007⟩,⟨(R u127 Z2834 127),(R Z6210 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3828,Z7057,(R u15 Z320 15)⟩,⟨Z1191,(R Z4851 u72 72),Z7829,Z1191⟩,⟨(R u34 Z2145 34),(R Z5734 u112 112),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u90 Z3007 90),(R (R Z6394 u88 88) u118 118),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z550 79),Z4148,(R (R Z7214 u82 82) u88 88),(R u79 Z550 79)⟩,⟨Z1473,Z5141,Z1473,Z1473⟩,⟨Z2360,(R Z5907 u92 92),Z2360,Z2360⟩,⟨Z3199,Z6619,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z737 15),Z4488,(R Z7494 u88 88),(R u15 Z737 15)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5274 u100 100),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u113 Z2569 113),Z6079,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3325,(R Z6755 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3652,(R (R Z6947 u88 88) u92 92),(R u1 Z104 1)⟩,⟨Z988,(R Z4760 u72 72),Z7706,Z988⟩,⟨(R u38 Z2034 38),Z5600,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2875,Z6242,Z2875,Z2875⟩⟩,⟨⟨Z379,Z3866,(R Z7110 u92 92),Z379⟩,⟨(R u90 Z1268 90),(R (R Z4879 u72 72) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2187 u98 98),(R Z5766 u100 100),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3051 127),(R Z6442 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4216 u100 100),(R Z7259 u82 82),(R u15 Z622 15)⟩,⟨Z1516,(R Z5179 u112 112),Z1516,Z1516⟩,⟨(R Z2397 u112 112),Z5979,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3233 63),Z6659,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z758,Z4532,(R Z7535 u88 88),Z758⟩,⟨(R Z1812 u100 100),Z5306,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2635 113),Z6107,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3428,(R Z6797 u88 88),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z160,Z3706,Z7002,Z160⟩,⟨(R u86 Z1053 86),(R Z4781 u72 72),Z7779,(R u86 Z1053 86)⟩,⟨Z2050,(R Z5639 u112 112),Z2050,Z2050⟩,⟨(R u49 Z2920 49),Z6279,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3922,Z7144,(R u65 Z449 65)⟩,⟨Z1344,Z5060,Z1344,Z1344⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5788 u100 100),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R Z3097 u44 44),(R (R Z6488 u92 92) u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z690,(R Z4332 u100 100),(R Z7279 u82 82),Z690⟩,⟨(R u90 Z1539 90),Z5220,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2479 u44 44),Z6014,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3254 127),(R Z6703 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4578 u100 100),(R Z7561 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1873 38),Z5441,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2684,Z6147,Z2684,Z2684⟩,⟨Z3500,(R Z6826 u92 92),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,Z6865,(R u65 Z23 65)⟩,⟨Z952,Z4672,(R Z7636 u92 92),Z952⟩,⟨(R u38 (R u34 Z1937 34) 38),(R Z5467 u100 100),(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u38 Z2756 38),(R (R Z6188 u82 82) u92 92),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z247,Z3767,Z7033,Z247⟩,⟨Z1154,(R Z4833 u72 72),Z7807,Z1154⟩,⟨Z2122,(R Z5710 u100 100),Z2122,Z2122⟩,⟨(R Z2987 u26 26),(R Z6358 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R (R Z4036 u72 72) u112 112),(R Z7181 u82 82),(R u90 (R u76 Z501 76) 90)⟩,⟨(R Z1416 u26 26),Z5100,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2347,(R Z5859 u112 112),Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z6590,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z718,Z4444,(R Z7381 u118 118),Z718⟩,⟨Z1624,Z5261,Z1624,Z1624⟩,⟨(R u113 Z2540 113),Z6051,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),Z6739,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3619,Z6894,(R u34 (R u1 Z42 1) 34)⟩,⟨Z976,(R Z4718 u112 112),(R (R Z7676 u92 92) u118 118),Z976⟩,⟨Z2015,Z5501,Z2015,Z2015⟩,⟨(R u127 Z2846 127),(R Z6219 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3832,(R (R Z7083 u88 88) u92 92),(R u79 Z344 79)⟩,⟨Z1201,(R (R Z4855 u72 72) u112 112),Z7839,Z1201⟩,⟨Z2155,(R Z5739 u112 112),Z2155,Z2155⟩,⟨(R u90 Z3011 90),(R Z6402 u92 92),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4168,(R (R Z7230 u82 82) u92 92),(R u79 Z557 79)⟩,⟨Z1482,Z5146,Z1482,Z1482⟩,⟨Z2364,Z5956,Z2364,Z2364⟩,⟨Z3210,(R Z6624 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z744 79),(R Z4500 u112 112),(R (R Z7504 u88 88) u92 92),(R u79 Z744 79)⟩,⟨Z1765,(R Z5288 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2596 49),Z6088,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3355,(R Z6760 u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R (R Z6957 u88 88) u118 118),(R u65 Z118 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z4766 u72 72),(R Z7716 u118 118),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2038,Z5605,Z2038,Z2038⟩,⟨Z2883,Z6250,Z2883,Z2883⟩⟩,⟨⟨(R u1 Z415 1),Z3875,(R Z7115 u92 92),(R u1 Z415 1)⟩,⟨(R u90 Z1320 90),(R Z4887 u72 72),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2214 u44 44),(R Z5771 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3062 127),(R Z6459 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4236,(R Z7264 u82 82),(R u79 Z646 79)⟩,⟨(R u90 Z1527 90),(R Z5189 u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2401,Z5994,Z2401,Z2401⟩,⟨(R u63 Z3238 63),(R Z6667 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4544,(R Z7540 u88 88),(R u15 Z766 15)⟩,⟨Z1817,Z5310,Z1817,Z1817⟩,⟨Z2657,Z6118,Z2657,Z2657⟩,⟨Z3456,(R Z6803 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3721,Z7008,(R u76 Z175 76)⟩,⟨Z1063,(R Z4801 u72 72),(R Z7785 u118 118),Z1063⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z5653 u100 100),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R u113 Z2940 113),(R Z6286 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z459,(R Z3980 u72 72),(R Z7150 u118 118),Z459⟩,⟨Z1363,Z5065,Z1363,Z1363⟩,⟨Z2318,(R Z5828 u112 112),Z2318,Z2318⟩,⟨Z3108,Z6507,Z3108,Z3108⟩⟩,⟨⟨Z695,Z4352,(R (R Z7290 u82 82) u118 118),Z695⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5237 u100 100),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2515 49),(R Z6022 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R Z6711 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z888 u26 26),Z4624,Z7599,(R Z888 u26 26)⟩,⟨(R Z1897 u33 33),Z5447,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R Z2694 u100 100),Z6158,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3521,Z6831,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,Z6870,(R u65 Z27 65)⟩,⟨Z963,Z4682,(R Z7657 u92 92),Z963⟩,⟨(R u38 Z1944 38),(R Z5472 u100 100),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2775 u22 22),(R Z6199 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u86 Z281 86),Z3774,(R (R Z7041 u82 82) u92 92),(R u86 Z281 86)⟩,⟨(R Z1177 u88 88),(R Z4837 u72 72),(R Z7815 u118 118),(R Z1177 u88 88)⟩,⟨Z2133,(R Z5714 u100 100),Z2133,Z2133⟩,⟨(R Z2991 u26 26),(R Z6372 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4044 u72 72),(R (R Z7204 u82 82) u88 88),(R u15 Z524 15)⟩,⟨Z1452,(R Z5117 u100 100),Z1452,Z1452⟩,⟨Z2351,(R Z5869 u112 112),Z2351,Z2351⟩,⟨Z3182,Z6598,Z3182,Z3182⟩⟩,⟨⟨Z723,(R Z4456 u112 112),Z7422,Z723⟩,⟨Z1631,Z5265,Z1631,Z1631⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6059,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3299 127),Z6744,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R Z6908 u82 82),(R u65 Z62 65)⟩,⟨Z980,Z4728,(R Z7684 u92 92),Z980⟩,⟨Z2025,Z5506,Z2025,Z2025⟩,⟨(R u127 Z2852 127),(R (R Z6226 u82 82) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z366,Z3849,(R Z7091 u88 88),Z366⟩,⟨Z1235,(R (R Z4860 u72 72) u100 100),Z1235,Z1235⟩,⟨(R u108 Z2166 108),(R Z5748 u112 112),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3023 63),Z6423,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4184,(R (R Z7235 u82 82) u92 92),(R u76 Z602 76)⟩,⟨Z1495,(R (R Z5153 u100 100) u112 112),Z1495,Z1495⟩,⟨(R u38 Z2368 38),(R Z5963 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3219,Z6632,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z748 79),Z4512,(R (R Z7509 u88 88) u92 92),(R u79 Z748 79)⟩,⟨(R Z1786 u33 33),Z5295,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2610 49),(R Z6095 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R Z6765 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3683,(R Z6973 u92 92),(R u65 Z129 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z4772 u72 72),(R Z7728 u118 118),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u38 Z2042 38),(R (R Z5613 u100 100) u112 112),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2902,Z6262,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z424 1),Z3880,Z7120,(R u1 Z424 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z4896 u72 72),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u108 Z2223 108),(R Z5776 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3075,(R Z6470 u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z657 79),Z4248,(R Z7269 u82 82),(R u79 Z657 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5210,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5999,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),Z6690,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4560 u100 100),(R Z7546 u88 88),(R u79 Z787 79)⟩,⟨Z1824,Z5432,Z1824,Z1824⟩,⟨Z2666,Z6134,Z2666,Z2666⟩,⟨Z3465,(R Z6816 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3738,Z7013,(R u1 Z200 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z4806 u72 72),Z7793,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2084,(R (R Z5668 u100 100) u112 112),Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R Z6294 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4000 u72 72),Z7155,(R (R Z483 u12 12) u26 26)⟩,⟨Z1381,Z5070,Z1381,Z1381⟩,⟨Z2328,(R Z5839 u112 112),Z2328,Z2328⟩,⟨(R Z3119 u92 92),(R Z6527 u118 118),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z704,Z4360,(R Z7316 u88 88),Z704⟩,⟨Z1553,Z5246,Z1553,Z1553⟩,⟨(R u113 Z2526 113),Z6030,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,(R Z6719 u92 92),Z3264,Z3264⟩⟩,⟨⟨Z924,(R Z4636 u112 112),Z7608,Z924⟩,⟨(R Z1919 u102 102),Z5452,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2698 u100 100),(R Z6164 u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3538,Z6836,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3553,Z6853,(R u1 Z9 1)⟩,⟨Z939,Z4652,(R Z7621 u118 118),Z939⟩,⟨(R u38 Z1927 38),Z5458,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2719 49),(R Z6174 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,Z7019,(R u65 Z227 65)⟩,⟨Z1129,(R Z4811 u72 72),Z7799,Z1129⟩,⟨(R Z2105 u33 33),Z5691,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2961,Z6334,Z2961,Z2961⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4012 u72 72) u100 100),Z7162,(R u76 Z489 76)⟩,⟨(R Z1392 u92 92),Z5091,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2339,(R Z5848 u112 112),Z2339,Z2339⟩,⟨(R u127 Z3151 127),Z6576,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z711,Z4366,(R Z7336 u92 92),Z711⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5252,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6036 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),Z6727,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3604,Z6880,(R u65 Z32 65)⟩,⟨Z969,(R Z4696 u112 112),(R (R Z7665 u92 92) u118 118),Z969⟩,⟨Z2002,(R Z5490 u112 112),Z2002,Z2002⟩,⟨(R u63 Z2821 63),(R Z6206 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3816,(R Z7049 u82 82),(R u15 Z305 15)⟩,⟨Z1188,(R Z4847 u72 72),Z7822,Z1188⟩,⟨Z2142,Z5730,Z2142,Z2142⟩,⟨Z3003,(R Z6386 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4132,(R (R Z7211 u82 82) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1469,Z5136,Z1469,Z1469⟩,⟨(R u38 Z2357 38),(R Z5887 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3196,Z6615,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z732 15),Z4472,Z7457,(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5271 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6071,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3320,(R (R Z6750 u82 82) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R Z6920 u92 92),(R u1 Z91 1)⟩,⟨Z985,(R Z4756 u72 72),Z7701,Z985⟩,⟨(R u38 Z2031 38),Z5591,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2866,(R Z6232 u82 82),Z2866,Z2866⟩⟩,⟨⟨Z376,Z3861,Z7106,Z376⟩,⟨(R u90 Z1264 90),(R (R Z4865 u72 72) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2175 108),(R Z5761 u100 100),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3045 127),Z6435,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z618,Z4209,(R Z7245 u82 82),Z618⟩,⟨Z1503,Z5175,Z1503,Z1503⟩,⟨Z2393,Z5970,Z2393,Z2393⟩,⟨(R Z3227 u118 118),Z6651,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z753 79),Z4524,(R (R Z7520 u88 88) u118 118),(R u79 Z753 79)⟩,⟨Z1808,(R Z5303 u112 112),Z1808,Z1808⟩,⟨(R u113 Z2632 113),(R Z6103 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,Z6789,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z148,Z3701,(R (R Z6980 u92 92) u118 118),Z148⟩,⟨(R Z1048 u22 22),(R Z4778 u72 72),Z7775,(R Z1048 u22 22)⟩,⟨Z2047,Z5635,Z2047,Z2047⟩,⟨(R Z2910 u88 88),Z6270,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),Z3885,Z7138,(R u65 Z441 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z4902 u72 72),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2241,(R (R Z5785 u100 100) u112 112),Z2241,Z2241⟩,⟨(R Z3094 u44 44),(R Z6483 u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z671,Z4324,(R Z7275 u82 82),Z671⟩,⟨Z1536,Z5217,Z1536,Z1536⟩,⟨(R Z2476 u44 44),Z6006,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3251 127),Z6698,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4573 u100 100) u112 112),(R Z7553 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1837,Z5438,Z1837,Z1837⟩,⟨Z2678,Z6143,Z2678,Z2678⟩,⟨Z3495,(R Z6822 u92 92),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3560,Z6857,(R u65 Z20 65)⟩,⟨Z949,Z4661,Z7631,Z949⟩,⟨(R u38 Z1934 38),Z5462,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2744 113),(R Z6184 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3763,(R Z7025 u118 118),(R u65 Z238 65)⟩,⟨Z1142,(R (R Z4828 u72 72) u100 100),Z7804,Z1142⟩,⟨Z2110,(R Z5703 u112 112),Z2110,Z2110⟩,⟨Z2976,(R Z6350 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z498 76),(R Z4028 u72 72),(R Z7172 u118 118),(R u76 Z498 76)⟩,⟨Z1403,Z5097,Z1403,Z1403⟩,⟨Z2343,Z5852,Z2343,Z2343⟩,⟨(R u127 Z3162 127),Z6586,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z715,Z4428,Z7349,Z715⟩,⟨Z1606,Z5257,Z1606,Z1606⟩,⟨(R u113 Z2535 113),Z6043,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),(R Z6731 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R Z6889 u92 92),(R u1 Z38 1)⟩,⟨Z973,(R Z4710 u112 112),(R Z7672 u92 92),Z973⟩,⟨Z2009,Z5497,Z2009,Z2009⟩,⟨(R u127 Z2837 127),(R Z6211 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3829,Z7067,(R u79 Z340 79)⟩,⟨Z1192,(R Z4852 u72 72),(R Z7830 u118 118),Z1192⟩,⟨Z2146,Z5735,Z2146,Z2146⟩,⟨Z3008,(R (R Z6395 u88 88) u118 118),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z551 79),(R Z4152 u100 100),(R Z7218 u82 82),(R u79 Z551 79)⟩,⟨Z1478,Z5142,Z1478,Z1478⟩,⟨Z2361,(R Z5947 u118 118),Z2361,Z2361⟩,⟨Z3200,Z6620,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z741 15),Z4492,(R Z7500 u88 88),(R u15 Z741 15)⟩,⟨(R u38 (R u34 Z1729 34) 38),(R Z5275 u100 100),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),Z6080,(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3335,(R Z6756 u82 82),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R Z6951 u88 88),(R u65 Z115 65)⟩,⟨Z989,(R Z4761 u72 72),Z7708,Z989⟩,⟨Z2035,Z5601,Z2035,Z2035⟩,⟨Z2878,Z6244,Z2878,Z2878⟩⟩,⟨⟨Z406,Z3868,(R Z7111 u92 92),Z406⟩,⟨(R u90 Z1271 90),(R Z4882 u72 72),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2189,(R Z5768 u100 100),Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R Z6444 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4224,(R Z7261 u82 82),(R u15 Z632 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5183 u112 112),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R (R Z2398 u102 102) u112 112),Z5980,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3234 63),Z6662,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4536,(R Z7536 u88 88),(R u15 Z760 15)⟩,⟨(R Z1813 u100 100),(R Z5307 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2636 113),Z6108,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,(R Z6799 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3716,Z7003,(R Z162 u12 12)⟩,⟨(R u86 Z1057 86),(R Z4782 u72 72),(R Z7780 u118 118),(R u86 Z1057 86)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z5643 u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2921 49),Z6280,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3934 u100 100),Z7145,(R u65 Z450 65)⟩,⟨Z1349,Z5061,Z1349,Z1349⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5819 u112 112),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3099,(R Z6490 u92 92),Z3099,Z3099⟩⟩,⟨⟨Z692,Z4340,(R (R Z7281 u82 82) u118 118),Z692⟩,⟨(R u86 Z1540 86),Z5221,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2509 49),Z6015,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R Z6704 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4580 u100 100),(R (R Z7562 u88 88) u118 118),(R (R Z885 u22 22) u26 26)⟩,⟨(R u38 Z1874 38),Z5442,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2686,Z6148,Z2686,Z2686⟩,⟨Z3501,(R (R Z6827 u92 92) u118 118),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3582,Z6866,(R u65 Z24 65)⟩,⟨Z953,Z4676,(R Z7653 u92 92),Z953⟩,⟨(R u38 (R u34 Z1941 34) 38),(R (R Z5469 u100 100) u112 112),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u38 Z2761 38),(R Z6190 u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z249,Z3769,(R Z7034 u118 118),Z249⟩,⟨Z1167,(R (R Z4834 u72 72) u112 112),Z7812,Z1167⟩,⟨Z2125,(R Z5711 u100 100),Z2125,Z2125⟩,⟨(R Z2988 u26 26),(R Z6366 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4038 u72 72),(R Z7185 u82 82),(R u90 Z502 90)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5101,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2348,(R Z5863 u112 112),Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z6591,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z719,Z4448,Z7394,Z719⟩,⟨Z1628,Z5262,Z1628,Z1628⟩,⟨Z2541,(R Z6054 u92 92),Z2541,Z2541⟩,⟨(R u127 Z3294 127),Z6740,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R Z6899 u118 118),(R u1 Z43 1)⟩,⟨Z977,(R Z4720 u112 112),(R Z7677 u92 92),Z977⟩,⟨Z2016,(R Z5503 u112 112),Z2016,Z2016⟩,⟨(R u127 Z2847 127),(R Z6220 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3842,(R Z7084 u88 88),(R u79 Z346 79)⟩,⟨Z1202,(R Z4856 u72 72),(R Z7842 u118 118),Z1202⟩,⟨(R u34 Z2156 34),Z5741,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3012,Z6406,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z593 76),Z4172,(R (R Z7231 u82 82) u92 92),(R u76 Z593 76)⟩,⟨Z1490,Z5147,Z1490,Z1490⟩,⟨(R u38 Z2365 38),Z5958,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3213,Z6627,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z745 79),Z4502,(R (R Z7505 u88 88) u92 92),(R u79 Z745 79)⟩,⟨Z1770,Z5292,Z1770,Z1770⟩,⟨(R u49 Z2597 49),Z6090,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,(R Z6761 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,Z6963,(R u65 Z126 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4767 u72 72),Z7717,(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2039,Z5606,Z2039,Z2039⟩,⟨Z2884,Z6252,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z420 1),Z3876,(R (R Z7116 u92 92) u118 118),(R u1 Z420 1)⟩,⟨(R u90 Z1321 90),(R Z4888 u72 72),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2217 108),(R Z5772 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3063 127),(R Z6460 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4240 u112 112),(R Z7265 u82 82),(R u79 Z647 79)⟩,⟨(R u86 Z1528 86),Z5190,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5995,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),Z6670,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4546,(R Z7542 u88 88),(R u15 Z767 15)⟩,⟨(R u34 Z1819 34),Z5311,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2661,Z6119,Z2661,Z2661⟩,⟨Z3458,(R (R Z6804 u88 88) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3722,Z7009,(R u76 Z181 76)⟩,⟨Z1075,(R Z4802 u72 72),Z7786,Z1075⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),Z5656,(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R u113 Z2943 113),(R Z6287 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z466,(R Z3984 u72 72),Z7151,Z466⟩,⟨Z1364,Z5066,Z1364,Z1364⟩,⟨Z2319,(R Z5832 u112 112),Z2319,Z2319⟩,⟨(R u108 Z3109 108),Z6510,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z697,(R Z4353 u112 112),(R (R Z7292 u82 82) u118 118),Z697⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5240,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2518 49),(R Z6023 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R Z6712 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z4628,Z7601,(R (R Z889 u22 22) u26 26)⟩,⟨Z1911,Z5448,Z1911,Z1911⟩,⟨Z2695,Z6159,Z2695,Z2695⟩,⟨Z3524,Z6832,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3593,(R Z6872 u118 118),(R u65 Z28 65)⟩,⟨Z964,Z4684,(R (R Z7658 u92 92) u118 118),Z964⟩,⟨Z1977,Z5481,Z1977,Z1977⟩,⟨Z2806,(R Z6200 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u86 Z290 86),Z3793,(R Z7042 u82 82),(R u86 Z290 86)⟩,⟨(R Z1179 u88 88),(R Z4838 u72 72),Z7816,(R Z1179 u88 88)⟩,⟨Z2134,(R Z5715 u100 100),Z2134,Z2134⟩,⟨(R u90 Z2995 90),(R Z6375 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4046 u72 72),(R (R Z7206 u82 82) u88 88),(R u15 Z529 15)⟩,⟨Z1453,Z5120,Z1453,Z1453⟩,⟨Z2352,(R Z5870 u112 112),Z2352,Z2352⟩,⟨Z3186,Z6600,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z727 15),Z4458,(R Z7426 u92 92),(R u15 Z727 15)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5266,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2545 49),Z6066,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R Z3316 u112 112),(R Z6746 u118 118),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R Z6909 u82 82),(R u65 Z63 65)⟩,⟨Z981,Z4732,(R (R Z7685 u92 92) u118 118),Z981⟩,⟨Z2027,Z5507,Z2027,Z2027⟩,⟨Z2855,(R (R Z6227 u82 82) u118 118),Z2855,Z2855⟩⟩,⟨⟨Z369,Z3854,(R (R Z7093 u88 88) u118 118),Z369⟩,⟨(R Z1256 u26 26),(R (R Z4861 u72 72) u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2168,(R Z5749 u112 112),Z2168,Z2168⟩,⟨(R u63 Z3024 63),Z6424,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4188,(R (R (R Z7236 u82 82) u92 92) u118 118),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1496,(R Z5154 u100 100),Z1496,Z1496⟩,⟨Z2371,(R Z5964 u82 82),Z2371,Z2371⟩,⟨Z3222,Z6639,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z749 79),(R Z4513 u100 100),(R (R (R Z7510 u88 88) u92 92) u118 118),(R u79 Z749 79)⟩,⟨(R Z1787 u33 33),Z5296,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2621 113),(R Z6096 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,(R Z6767 u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R Z6974 u92 92),(R u65 Z130 65)⟩,⟨Z1023,(R Z4773 u72 72),(R Z7730 u118 118),Z1023⟩,⟨(R u38 Z2043 38),(R Z5614 u100 100),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R Z2906 u118 118),Z6263,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3881,Z7121,(R u1 Z426 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R Z4898 u72 72) u112 112),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u108 Z2224 108),(R (R Z5779 u100 100) u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3080,(R Z6472 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z658 79),Z4252,(R (R Z7270 u82 82) u118 118),(R u79 Z658 79)⟩,⟨(R u90 Z1532 90),Z5211,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6000,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z6691,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4562 u100 100),(R Z7548 u88 88),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1828,(R Z5433 u100 100),Z1828,Z1828⟩,⟨Z2667,Z6135,Z2667,Z2667⟩,⟨Z3488,Z6817,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3739,(R Z7014 u118 118),(R u1 Z213 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z4807 u72 72),(R Z7794 u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2086,(R Z5669 u100 100),Z2086,Z2086⟩,⟨(R u113 Z2953 113),Z6298,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4002 u72 72),(R Z7156 u118 118),(R Z484 u26 26)⟩,⟨Z1382,Z5071,Z1382,Z1382⟩,⟨Z2329,Z5840,Z2329,Z2329⟩,⟨Z3124,Z6530,Z3124,Z3124⟩⟩,⟨⟨Z705,Z4361,(R Z7317 u88 88),Z705⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5247,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),Z6031,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),Z6722,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z934,Z4638,(R Z7610 u118 118),Z934⟩,⟨(R Z1920 u102 102),Z5453,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2699 u100 100),Z6166,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3542,(R Z6837 u118 118),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37210 ok37210)
