import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s29237 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178841) (lf 972885278900027460) (lf 90117)) (node (lf 1974447) (lf 123158724870216) (lf 1974447) (lf 1974447)) (node (lf 1089988771729391762) (lf 860285395295158292) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255332435) (lf 972852293551194120) (lf 8255332435) (lf 8255332435))) (node (node (lf 111061010333835) (lf 13087408144) (lf 111061010333835) (lf 111061010333835)) (node (lf 66524816023605) (lf 1116978477548601372) (lf 66524816023605) (lf 66524816023605)) (node (lf 1794139) (lf 105015306321970) (lf 1794139) (lf 1794139)) (node (lf 9445854497302006923448) (lf 828743699055067156) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 98966516703378) (lf 981897981551394894) (lf 98966516703378) (lf 98966516703378)) (node (lf 1630403) (lf 8043681241621995257920) (lf 1630403) (lf 1630403)) (node (lf 17248821465) (lf 1004423676336767044) (lf 17248821465) (lf 17248821465)) (node (lf 8658034753) (lf 801731997163995174) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269903) (lf 109961632350236) (lf 1269903) (lf 1269903)) (node (lf 58829979639883) (lf 1004393985495842824) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835899593) (lf 666607515668217864) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326251) (lf 990889781804892210) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3473761) (lf 8560280157574954451026) (lf 1597587)) (node (lf 102816619602099) (lf 119861129461846) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995510293) (lf 990873288258060308) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121000021) (lf 882796790993436684) (lf 8121000021) (lf 8121000021))) (node (node (lf 13892706443) (lf 13087719478) (lf 13892706443) (lf 13892706443)) (node (lf 32439015923739) (lf 8855301942174068244526) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 122607492759602) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 8117369114535909539860) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959644179) (lf 98965710602256) (lf 3959644179) (lf 3959644179)) (node (lf 98531217821735768226848834) (lf 9298239982621621616704) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925351) (lf 1044957722384859206) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 1044926380263669798) (lf 3195139) (lf 3195139))) (node (node (lf 10805813393) (lf 119858445107246) (lf 10805813393) (lf 10805813393)) (node (lf 14832722117) (lf 945860934235734024) (lf 14832722117) (lf 14832722117)) (node (lf 137454927306954) (lf 828737101985300488) (lf 137454927306954) (lf 137454927306954)) (node (lf 3522871) (lf 882806689282687032) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1543577607) (lf 1543577607)) (node (lf 4094107701) (lf 6862999529118679597084) (lf 4094107701) (lf 4094107701)) (node (lf 119311441649815) (lf 882796792805621798) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130803) (lf 972878680487821324) (lf 16712130803) (lf 16712130803))) (node (node (lf 1812111379) (lf 16913031292) (lf 1812111379) (lf 1812111379)) (node (lf 68723839311901) (lf 900818887158333492) (lf 68723839311901) (lf 68723839311901)) (node (lf 12839492374438441861204) (lf 122607895412792) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 140754468946140) (lf 1044916484390223892) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 18143888187405) (lf 702640712344371216) (lf 18143888187405) (lf 18143888187405)) (node (lf 40136939708425) (lf 8265123242996786741326) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876165) (lf 990907373118521426) (lf 1876165) (lf 1876165)) (node (lf 3244301) (lf 990899676335603754) (lf 3244301) (lf 3244301))) (node (node (lf 56628003266567) (lf 138550545711156) (lf 56628003266567) (lf 56628003266567)) (node (lf 1974479) (lf 12818137100) (lf 1974479) (lf 1974479)) (node (lf 7449731119) (lf 7231952413996934955016) (lf 7449731119) (lf 7449731119)) (node (lf 3522881) (lf 972885277557686332) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1140924423) (lf 3449251) (lf 1140924423) (lf 1140924423)) (node (lf 135802102669479) (lf 7379562406379015110684) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865737) (lf 107764957872170) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121032761) (lf 990902974870536204) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161436819) (lf 927848737836482614) (lf 14161436819) (lf 14161436819)) (node (lf 35738222010401) (lf 7600923351756606799930) (lf 35738222010401) (lf 35738222010401)) (node (lf 778327) (lf 127556167467068) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 909808495837659156) (lf 2056439) (lf 2056439))) (node (node (lf 120957017759898) (lf 9150449830861283524624) (lf 120957017759898) (lf 120957017759898)) (node (lf 13490512009) (lf 9150593984532266614870) (lf 13490512009) (lf 13490512009)) (node (lf 1908841) (lf 122610311331932) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 990889780730888242) (lf 3391773) (lf 3391773))) (node (node (lf 162734700691464) (lf 131953878499386) (lf 162734700691464) (lf 162734700691464)) (node (lf 1080987069697294480) (lf 122609640030220) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1657395039200723048) (lf 7748515291257270468616) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162443) (lf 118754504278076) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 90119) (lf 3342681) (lf 8117513257211776352326) (lf 90119)) (node (lf 1974417) (lf 13825114190) (lf 1974417) (lf 1974417)) (node (lf 5973385299) (lf 105013293056020) (lf 5973385299) (lf 5973385299)) (node (lf 16577880243) (lf 81366679191564) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206980094371930122) (lf 878301992559493136) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 136901614297269) (lf 8855446047466539712540) (lf 136901614297269) (lf 136901614297269)) (node (lf 104575551798932480008470554) (lf 882803389875388466) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615723) (lf 909808493555695636) (lf 8389615723) (lf 8389615723))) (node (node (lf 1237015) (lf 123158389325908) (lf 1237015) (lf 1237015)) (node (lf 11953940565910847266882) (lf 9298059838636526469184) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 876645) (lf 107764958199876) (lf 876645) (lf 876645)) (node (lf 17249050873) (lf 828753598149492774) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564823) (lf 123155772080156) (lf 1564823) (lf 1564823)) (node (lf 12175256455500754599946) (lf 1004403881100640264) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1080992019110461640) (lf 7969660047360073564168) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457327) (lf 909828284765143096) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 133603213615283) (lf 138552827412566) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106587207) (lf 81371108728852) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936103172049240116) (lf 118753161723916) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (node (lf 104466155454618) (lf 7084387492795500675124) (lf 104466155454618) (lf 104466155454618)) (node (lf 9224371956382669815962) (lf 882806688410271800) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 7231952420594004721684) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 109960827043856) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821735768159698950) (lf 1080973869248577608) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925315) (lf 945866978798223434) (lf 1925315) (lf 1925315)) (node (lf 3260675) (lf 972875381952888874) (lf 3260675) (lf 3260675))) (node (node (lf 15101075617) (lf 138550143057966) (lf 15101075617) (lf 15101075617)) (node (lf 61028197556295) (lf 1044940126038065160) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639371844329750628) (lf 909801896485928968) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3522875) (lf 7969939296925250109496) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 3441009) (lf 4765048839) (lf 4765048839)) (node (lf 12416622771) (lf 8043591149838238384156) (lf 12416622771) (lf 12416622771)) (node (lf 9076798002144061571222) (lf 1004418176765280294) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 118753161871372) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570224147) (lf 1080971123422527516) (lf 5570224147) (lf 5570224147)) (node (lf 11658900734477227950108) (lf 1008905279020630068) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15101305051) (lf 108864469516348) (lf 15101305051) (lf 15101305051)) (node (lf 16980590812) (lf 7748515297854340235284) (lf 16980590812) (lf 16980590812))) (node (node (lf 33537050976269) (lf 7084360451406527102992) (lf 33537050976269) (lf 33537050976269)) (node (lf 57730333745221) (lf 1117010363385823316) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798663) (lf 122609640243282) (lf 7986798663) (lf 7986798663)) (node (lf 3375377) (lf 1044943972181000234) (lf 3375377) (lf 3375377))) (node (node (lf 100067236438150) (lf 113261912113206) (lf 100067236438150) (lf 100067236438150)) (node (lf 16175079631) (lf 105015708942348) (lf 16175079631) (lf 16175079631)) (node (lf 16175194287) (lf 8117396129536604045320) (lf 16175194287) (lf 16175194287)) (node (lf 3227973) (lf 909835981346619452) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79174032212100) (lf 3391869) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653869361651925158) (lf 8265006121918684200988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900407449987498056) (lf 111063492804650) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 113643749955258445145505848) (lf 990910671452045324) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46731190509587) (lf 1135014320695902262) (lf 46731190509587) (lf 46731190509587)) (node (lf 96718788228421268288241696) (lf 9298023806540972556346) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827031) (lf 14966161468) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 945837292856688660) (lf 2023663) (lf 2023663))) (node (node (lf 270351) (lf 1008885487811330064) (lf 270351) (lf 270351)) (node (lf 14564270277) (lf 9150666047623862812768) (lf 14564270277) (lf 14564270277)) (node (lf 7047274569) (lf 666607512983797768) (lf 7047274569) (lf 7047274569)) (node (lf 3408159) (lf 7453367409167124955186) (lf 3408159) (lf 3408159))) (node (node (lf 1433647) (lf 113262583201856) (lf 1433647) (lf 1433647)) (node (lf 63228026200147) (lf 120952655151116) (lf 63228026200147) (lf 63228026200147)) (node (lf 1974511) (lf 882780301003620360) (lf 1974511) (lf 1974511)) (node (lf 3293515) (lf 7969885260326791331908) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 972886378411655238) (lf 1106053)) (node (lf 32439284441139) (lf 136353267253326) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 882786897200971796) (lf 46734814781461) (lf 46734814781461)) (node (lf 1126035163082014898) (lf 882786895388639244) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1140973579) (lf 107212048072720) (lf 1140973579) (lf 1140973579)) (node (lf 1116998273120780468) (lf 9298239962830412316700) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 138003542139091) (lf 1004418177570586674) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255332411) (lf 81371108556820) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642899) (lf 1117010368419266646) (lf 14429642899) (lf 14429642899)) (node (lf 11953940565910645915652) (lf 1008911876090396736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 942187) (lf 1004413780866187334) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 990883183661121574) (lf 17249018097) (lf 17249018097))) (node (node (lf 8191210140627507527822) (lf 98967723868206) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15772278987) (lf 122604673794056) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 747672307753074696) (lf 1925227) (lf 1925227)) (node (lf 3227955) (lf 1044936275599523896) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 1089973376486105234) (lf 136354475212896) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 65426781003799) (lf 105014500868134) (lf 65426781003799) (lf 65426781003799)) (node (lf 13724936103171109584948) (lf 882803388063301644) (lf 13724936103171109584948) (lf 13724936103171109584948))) (node (node (lf 1224996691971784716) (lf 1597524) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35738222026805) (lf 8855274923874838855732) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555816989) (lf 972882535221231672) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019261) (lf 8560117993903508357140) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698111123) (lf 119856431841296) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489772093634) (lf 8265123239698251857992) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315726437) (lf 990902975072010314) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 1044936275599491114) (lf 3326211) (lf 3326211))) (node (node (lf 417827) (lf 109963242962996) (lf 417827) (lf 417827)) (node (lf 12322920488879339913230) (lf 74774039224328) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1957999) (lf 6789203534629336137736) (lf 1957999) (lf 1957999)) (node (lf 3309885) (lf 8560262128882793775160) (lf 3309885) (lf 3309885)))) (node (node (node (lf 13355786375) (lf 3539313) (lf 13355786375) (lf 13355786375)) (node (lf 101167217918100) (lf 819740899725983772) (lf 101167217918100) (lf 101167217918100)) (node (lf 53332287348821) (lf 1044940128051331110) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 891820483057057804) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 900827139535339566) (lf 10134659219) (lf 10134659219)) (node (lf 516155) (lf 7379535399074901999670) (lf 516155) (lf 516155)) (node (lf 16980386013) (lf 122609103093820) (lf 16980386013) (lf 16980386013)) (node (lf 1007727) (lf 882786898073387028) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 9297996761853464100880) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12101460469257547055112) (lf 1135026961187029076) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638257863) (lf 1044957723592818776) (lf 15638257863) (lf 15638257863)) (node (lf 3391763) (lf 990910671452045354) (lf 3391763) (lf 3391763))) (node (node (lf 1035927981531652230) (lf 123157516910646) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1974473) (lf 107764957872140) (lf 1974473) (lf 1974473)) (node (lf 16040911023) (lf 891787497708158984) (lf 16040911023) (lf 16040911023)) (node (lf 3162439) (lf 990902974870536252) (lf 3162439) (lf 3162439)))) (node (node (node (lf 109960827576454) (lf 3441023) (lf 109960827576454) (lf 109960827576454)) (node (lf 1515577) (lf 8265042150715703230492) (lf 1515577) (lf 1515577)) (node (lf 136903762043081) (lf 122610042732586) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956185305) (lf 127550597431308) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10182981059645553156114) (lf 981890277923381312) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 17248559289) (lf 9298059835337991585850) (lf 17248559289) (lf 17248559289)) (node (lf 12987084341976450695256) (lf 909834883244310596) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1958079) (lf 8560280123490093989908) (lf 1958079) (lf 1958079))) (node (node (lf 516119) (lf 9150593946049359642640) (lf 516119) (lf 516119)) (node (lf 119310502109321) (lf 12818571276) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642313) (lf 882780298318807048) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424553) (lf 882803390747803698) (lf 3424553) (lf 3424553))) (node (node (lf 11142328850567594852366) (lf 123158187999296) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63227757748243) (lf 127558314950668) (lf 63227757748243) (lf 63227757748243)) (node (lf 2105585) (lf 8560181037701221892104) (lf 2105585) (lf 2105585)) (node (lf 3490127) (lf 7969903274725300846660) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 8117540281008563880010) (lf 1138823)) (node (lf 92484965266054652776169490) (lf 15033172052) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5973385285) (lf 1004413777510744084) (lf 5973385285) (lf 5973385285)) (node (lf 8389550133) (lf 990873288056143884) (lf 8389550133) (lf 8389550133))) (node (node (lf 5301985295) (lf 13087653934) (lf 5301985295) (lf 5301985295)) (node (lf 136352328261812) (lf 6863008546213539004462) (lf 136352328261812) (lf 136352328261812)) (node (lf 138003407855819) (lf 1004423675128807474) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 7305712375291212873748) (lf 16980599019) (lf 16980599019))) (node (node (lf 963870385950048390) (lf 1117015865977405536) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630279) (lf 9298140903429819285568) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 990900776048754758) (lf 1892581) (lf 1892581)) (node (lf 17248821441) (lf 882796793678037030) (lf 17248821441) (lf 17248821441))) (node (node (lf 6509830173) (lf 109962840309806) (lf 6509830173) (lf 6509830173)) (node (lf 15772246155) (lf 891817738707189768) (lf 15772246155) (lf 15772246155)) (node (lf 8255266891) (lf 7969741112153366380552) (lf 8255266891) (lf 8255266891)) (node (lf 3375413) (lf 7748515317645549535288) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1220741) (lf 3309929) (lf 1220741) (lf 1220741)) (node (lf 3825639475) (lf 138555109113976) (lf 3825639475) (lf 3825639475)) (node (lf 103367511432038939215052822) (lf 1004403883113906214) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147447) (lf 1044932977064558604) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187977) (lf 16107044899) (lf 1187977) (lf 1187977)) (node (lf 68723570860085) (lf 7896071253637961613364) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057749) (lf 1004423675531460664) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389500989) (lf 909808493555843092) (lf 8389500989) (lf 8389500989))) (node (node (lf 8043618171440365453450) (lf 138548129792016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 1008919572671791182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693637) (lf 111057922941002) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 127550328635434) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 119858847760436) (lf 1368103) (lf 1368103)) (node (lf 16040714383) (lf 122605478772748) (lf 16040714383) (lf 16040714383)) (node (lf 7584210991) (lf 7969795155348894924808) (lf 7584210991) (lf 7584210991)) (node (lf 3408193) (lf 1044936275868319800) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 3309941) (lf 13355901063) (lf 13355901063)) (node (lf 101717107957927) (lf 837755298235498524) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 105015708942378) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440295481) (lf 990899676335603724) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013723795) (lf 1080971124630487086) (lf 12013723795) (lf 12013723795)) (node (lf 1564859) (lf 1116992771199762486) (lf 1564859) (lf 1564859)) (node (lf 1135030266232520860) (lf 118753631862844) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 8560181044298291658772) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682645) (lf 7896071233846752313360) (lf 121506840682645) (lf 121506840682645)) (node (lf 128106595147973) (lf 1117024657037197396) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 1044956072647655516) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 882803388063383602) (lf 3277077) (lf 3277077))) (node (node (lf 7046897673) (lf 105565599039546) (lf 7046897673) (lf 7046897673)) (node (lf 1974417) (lf 122608834625548) (lf 1974417) (lf 1974417)) (node (lf 62129856946281) (lf 990866690986704904) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293511) (lf 1044950569250865212) (lf 3293511) (lf 3293511)))) (node (node (node (lf 5033271307) (lf 117660831105059) (lf 5033271307) (lf 5033271307)) (node (lf 4362543159) (lf 9298086840443081441308) (lf 4362543159) (lf 4362543159)) (node (lf 136354476007638) (lf 12818677802) (lf 136354476007638) (lf 136354476007638)) (node (lf 1153058410315186392) (lf 7748380189865518874644) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 99516339626131) (lf 1008916280780783688) (lf 99516339626131) (lf 99516339626131)) (node (lf 581699) (lf 9298276008120105762874) (lf 581699) (lf 581699)) (node (lf 12987084341976450662432) (lf 1004418178778546244) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067553) (lf 91263491981350) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319055) (lf 98966515908636) (lf 1319055) (lf 1319055)) (node (lf 15638012041) (lf 105012487356424) (lf 15638012041) (lf 15638012041)) (node (lf 108807751488355205487820872) (lf 74774038544392) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195179) (lf 7969939293626715226162) (lf 3195179) (lf 3195179))) (node (node (lf 16040452239) (lf 113263120072776) (lf 16040452239) (lf 16040452239)) (node (lf 133605361377491) (lf 860278798225293332) (lf 133605361377491) (lf 133605361377491)) (node (lf 942163) (lf 8117513223126915891208) (lf 942163) (lf 942163)) (node (lf 3408215) (lf 8560235113882099269700) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3211609) (lf 8560280149878373056580) (lf 155653)) (node (lf 16174669969) (lf 131954818023496) (lf 16174669969) (lf 16174669969)) (node (lf 1089990970752647314) (lf 1004400583371014164) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255332403) (lf 8560280116893024223240) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944059559947) (lf 878287698908119056) (lf 15944059559947) (lf 15944059559947)) (node (lf 8120639541) (lf 1134992876326518812) (lf 8120639541) (lf 8120639541)) (node (lf 51133398278219) (lf 97862910705714) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058409375531192) (lf 81367887331348) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 98966046916740) (lf 1080977173353726030) (lf 98966046916740) (lf 98966046916740)) (node (lf 1663171) (lf 8265042170506912530496) (lf 1663171) (lf 1663171)) (node (lf 15101272225) (lf 1044942878508122180) (lf 15101272225) (lf 15101272225)) (node (lf 8657969249) (lf 828753594928267302) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564827) (lf 113260167282716) (lf 1564827) (lf 1564827)) (node (lf 50033081278475) (lf 105012487602184) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905372803273) (lf 7231790284410349322248) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359023) (lf 1044932977333436466) (lf 3359023) (lf 3359023)))) (node (node (node (lf 873778601320824964) (lf 3490145) (lf 8560280160873489334360) (lf 873778601320824964)) (node (lf 100617462112403) (lf 123159664394326) (lf 100617462112403) (lf 100617462112403)) (node (lf 6241820693) (lf 1004423673115541524) (lf 6241820693) (lf 6241820693)) (node (lf 8120868917) (lf 1044926379994693644) (lf 8120868917) (lf 8120868917))) (node (node (lf 11745222791) (lf 13087752250) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550665754) (lf 9298023799943902789678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 105015708975160) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 8560090972305744085012) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107127827) (lf 100065222246416) (lf 6107127827) (lf 6107127827)) (node (lf 98530627489893313900199942) (lf 927851480038883400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990887) (lf 108864469827654) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 97860561813546) (lf 3219847) (lf 3219847))) (node (node (lf 12953329821) (lf 123156980039726) (lf 12953329821) (lf 12953329821)) (node (lf 1810629) (lf 972852292678778888) (lf 1810629) (lf 1810629)) (node (lf 68727060930667) (lf 74770817564680) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359035) (lf 7969885253729721565240) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3342701) (lf 2617319431) (lf 2617319431)) (node (lf 3825639445) (lf 7084360458003596869660) (lf 3825639445) (lf 3825639445)) (node (lf 135804116066455) (lf 1004410480183771174) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 990893079265738764) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 107212853379100) (lf 3422724115) (lf 3422724115)) (node (lf 68723570810909) (lf 9298059832039456702516) (lf 68723570810909) (lf 68723570810909)) (node (lf 12839366271999406669852) (lf 107764957872188) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17181942010) (lf 81371108704276) (lf 17181942010) (lf 17181942010))) (node (node (lf 33537319477269) (lf 9297861653864642740240) (lf 33537319477269) (lf 33537319477269)) (node (lf 57730333745223) (lf 9150593980134220103758) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 1004423677276291154) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 1044942872669356074) (lf 3260685) (lf 3260685))) (node (node (lf 100617059360903) (lf 102266795671606) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695889) (lf 14965620748) (lf 1695889) (lf 1695889)) (node (lf 16175194347) (lf 7305739390291907379208) (lf 16175194347) (lf 16175194347)) (node (lf 3547567) (lf 990899676335603772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1140924421) (lf 3187075) (lf 1140924421) (lf 1140924421)) (node (lf 100617327796375) (lf 7600923335263932383260) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769417) (lf 107758515421226) (lf 66526963769417) (lf 66526963769417)) (node (lf 8120901689) (lf 1044946171204288524) (lf 8120901689) (lf 8120901689))) (node (node (lf 7748434236364146507923) (lf 107214598209590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 70922862567481) (lf 864793388674187322) (lf 70922862567481) (lf 70922862567481)) (node (lf 778319) (lf 7248273468) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 7969939277134040809492) (lf 2056431) (lf 2056431))) (node (node (lf 120956816408724) (lf 9298023783451228373008) (lf 120956816408724) (lf 120956816408724)) (node (lf 128107668906183) (lf 9150593986731289870426) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642343) (lf 127556167499880) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473693) (lf 1044932977064640562) (lf 3473693) (lf 3473693))) (node (node (lf 10994736881380318601250) (lf 136351925076026) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1728595) (lf 118760074313740) (lf 1728595) (lf 1728595)) (node (lf 1657395039200706664) (lf 7969876220142187741192) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3195211) (lf 1044956066809086012) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 8560235114981610897478) (lf 155659)) (node (lf 16174817425) (lf 117661569302606) (lf 16174817425) (lf 16174817425)) (node (lf 51132995625029) (lf 81370236289044) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 801722100888010764) (lf 16846315731) (lf 16846315731))) (node (node (lf 1206980094170578948) (lf 864770297587589136) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 136902151184567) (lf 9150593952646429409308) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961242) (lf 1004410480989077554) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 972858889278406676) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838659603) (lf 131954482479188) (lf 5838659603) (lf 5838659603)) (node (lf 11953868501719538221060) (lf 8855365002464456196160) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 942181) (lf 107759388057668) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 882796790993616934) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826967) (lf 131951865233436) (lf 1826967) (lf 1826967)) (node (lf 12175328513094792527882) (lf 74771019038728) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1117020816129425608) (lf 8117233999950018412552) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506479) (lf 945857082320977976) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630585349) (lf 3195235) (lf 4630585349) (lf 4630585349)) (node (lf 837769598330101906) (lf 123159932829786) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 65426915254343) (lf 105013293449236) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936103172049109044) (lf 127550328487948) (lf 13724936103172049109044) (lf 13724936103172049109044))) (node (node (lf 9346855575561) (lf 13423370312) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451705688242) (lf 7379535397975390371892) (lf 137451705688242) (lf 137451705688242)) (node (lf 1810525) (lf 1004410481391730744) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 7305739396888977145876) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 113259361976336) (lf 12550643867) (lf 12550643867)) (node (lf 118211393167559) (lf 1117002666804412488) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990851) (lf 1004418179181199434) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 101159096746026) (lf 3285391) (lf 3285391))) (node (node (lf 1008911880453062800) (lf 100067638165556) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 43435743043599) (lf 1044909887320743944) (lf 43435743043599) (lf 43435743043599)) (node (lf 1639378441600868458) (lf 972852292208640008) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3178813) (lf 8117513249515194957880) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740181) (lf 8264952078723155656732) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061472918) (lf 1004421475300212774) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 120952453562380) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422773267) (lf 1116999920441557020) (lf 3422773267) (lf 3422773267)) (node (lf 11658900736126696718364) (lf 1135006070466052148) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 123709890977949) (lf 108858027065404) (lf 123709890977949) (lf 123709890977949)) (node (lf 17181941980) (lf 7969876226739257507860) (lf 17181941980) (lf 17181941980))) (node (node (lf 51129237020685) (lf 9297969740255699828752) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166948361) (lf 1135024762163740756) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 990910671653404760) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 972888576092618794) (lf 3457297) (lf 3457297))) (node (node (lf 126456052433063) (lf 12214501430) (lf 126456052433063) (lf 126456052433063)) (node (lf 15101190289) (lf 12818284556) (lf 15101190289) (lf 15101190289)) (node (lf 16040943823) (lf 8560117987306438590472) (lf 16040943823) (lf 16040943823)) (node (lf 3260741) (lf 945864778902454332) (lf 3260741) (lf 3260741)))) (node (node (node (lf 900799099506311300) (lf 3416479) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076653869361651925142) (lf 8855301932278463594524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987481672) (lf 122609103093802) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 136905775456473) (lf 118754504278028) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 46732801187861) (lf 900825483422728227) (lf 46732801187861) (lf 46732801187861)) (node (lf 11806492703664705601568) (lf 7600959380553625829434) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1827023) (lf 891820491177246788) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 8117540251321749930004) (lf 2023647) (lf 2023647))) (node (node (lf 221207) (lf 1134986279256752144) (lf 221207) (lf 221207)) (node (lf 15638012101) (lf 9298240000213807661152) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642341) (lf 747672307484426248) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 7969876243231931924530) (lf 3490079) (lf 3490079))) (node (node (lf 25841409253391) (lf 12885590080) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033483997203) (lf 122610311200780) (lf 50033483997203) (lf 50033483997203)) (node (lf 17248952553) (lf 7748524298456525225992) (lf 17248952553) (lf 17248952553)) (node (lf 3342667) (lf 8117459212916736180292) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3178845) (lf 8560280150977884684358) (lf 1138821)) (node (lf 63225878454323) (lf 138552290541646) (lf 63225878454323) (lf 63225878454323)) (node (lf 5704933397) (lf 1004410478975811604) (lf 5704933397) (lf 5704933397)) (node (lf 8389599347) (lf 909808493555515404) (lf 8389599347) (lf 8389599347))) (node (node (lf 1140973575) (lf 1008913528579162128) (lf 1140973575) (lf 1140973575)) (node (lf 1116998273120780468) (lf 9298275991627431346204) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 121510733439131) (lf 972882534818578482) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255135803) (lf 6789203541226405904404) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 1008926176385433690) (lf 12282159239) (lf 12282159239)) (node (lf 15369576645) (lf 1116998268757901376) (lf 15369576645) (lf 15369576645)) (node (lf 876579) (lf 1004418178912763974) (lf 876579) (lf 876579)) (node (lf 17249018081) (lf 1044926379994873894) (lf 17249018081) (lf 17249018081))) (node (node (lf 1318945) (lf 100067235512366) (lf 1318945) (lf 1318945)) (node (lf 13893197963) (lf 882810539452432392) (lf 13893197963) (lf 13893197963)) (node (lf 7315742795) (lf 747672308961034248) (lf 7315742795) (lf 7315742795)) (node (lf 3277107) (lf 101162318004280) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 10000343173) (lf 10000343173)) (node (lf 1089973376620322962) (lf 138553498501216) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 103367511432038939215151174) (lf 860285396503117862) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 909824986230177804) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971784712) (lf 14362894422) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35738222026781) (lf 9297996781644673400884) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605909) (lf 972878680957845560) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067565) (lf 828743702544842772) (lf 8658067565) (lf 8658067565))) (node (node (lf 12550627467) (lf 123154966773776) (lf 12550627467) (lf 12550627467)) (node (lf 7896134315035445444742) (lf 9298167929425630068808) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 860261) (lf 1004423676739420234) (lf 860261) (lf 860261)) (node (lf 3178761) (lf 107756703416362) (lf 3178761) (lf 3178761))) (node (node (lf 1482885) (lf 113261777895476) (lf 1482885) (lf 1482885)) (node (lf 13893198023) (lf 122604674187272) (lf 13893198023) (lf 13893198023)) (node (lf 7584211051) (lf 801715504489578504) (lf 7584211051) (lf 7584211051)) (node (lf 3326269) (lf 972878681830260792) (lf 3326269) (lf 3326269)))) (node (node (node (lf 11208351879) (lf 3178869) (lf 11208351879) (lf 11208351879)) (node (lf 1499191) (lf 9297978754052024352796) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 105014501408806) (lf 48934106603593) (lf 48934106603593)) (node (lf 2039929) (lf 909834881834975244) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 927848737299611694) (lf 10403094675) (lf 10403094675)) (node (lf 516151) (lf 9297996782744185028662) (lf 516151) (lf 516151)) (node (lf 15101304989) (lf 115455096930364) (lf 15101304989) (lf 15101304989)) (node (lf 974959) (lf 7453376399873705295892) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 7379562399781945344016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12101532535098123534344) (lf 1080987063388209236) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15638257831) (lf 118760074477656) (lf 15638257831) (lf 15638257831)) (node (lf 3490067) (lf 118754504278058) (lf 3490067) (lf 3490067))) (node (node (lf 3825524745) (lf 131953610063926) (lf 3825524745) (lf 3825524745)) (node (lf 1646737) (lf 107758515421196) (lf 1646737) (lf 1646737)) (node (lf 16040714415) (lf 909801896486076424) (lf 16040714415) (lf 16040714415)) (node (lf 3211591) (lf 1044946171204288572) (lf 3211591) (lf 3211591)))) (node (node (node (lf 109960827576452) (lf 3506559) (lf 109960827576452) (lf 109960827576452)) (node (lf 35737953558581) (lf 9298059818845317169180) (lf 35737953558581) (lf 35737953558581)) (node (lf 136904298930377) (lf 120959097602090) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303956185273) (lf 6567788569145960087572) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182981059645083369476) (lf 1080969471201902627) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1153027620231119008) (lf 1135009369000935482) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12986944728738600517664) (lf 1004413780731969604) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9445859000902036996286) (lf 990873289130475540) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86441664369572614215221262) (lf 9298167898639304491024) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 128106595131529) (lf 122605479125012) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121098345) (lf 891787497707765768) (lf 8121098345) (lf 8121098345)) (node (lf 3457321) (lf 8560181060790966075442) (lf 3457321) (lf 3457321))) (node (node (lf 11142328850567594819598) (lf 131954281152576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222141603906) (lf 12818677772) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 891787500258377736) (lf 1990771) (lf 1990771)) (node (lf 3162451) (lf 909834884116725828) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 990902975944425546) (lf 1204359)) (node (lf 92487031319406406334308386) (lf 16107044948) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48933972254741) (lf 1004418175557320724) (lf 48933972254741) (lf 48933972254741)) (node (lf 7718215733) (lf 81371108376588) (lf 7718215733) (lf 7718215733))) (node (node (lf 9731956875) (lf 12080021539) (lf 9731956875) (lf 9731956875)) (node (lf 1531963) (lf 7084387489496965791790) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1044940128856637490) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 7453286327881157722132) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 1117024662070427760) (lf 1269787) (lf 1269787)) (node (lf 47834058006599) (lf 8855446067257749012544) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 1004423676470984774) (lf 1925349) (lf 1925349)) (node (lf 9482761497348356702400) (lf 8560262118987189125158) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 4362346513) (lf 113261375242286) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 1004411577682149384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 8117315064743311228936) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 7969876246530466807864) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (node (lf 4094074931) (lf 6862972507520915324956) (lf 4094074931) (lf 4094074931)) (node (lf 119311441748167) (lf 105014501015590) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986896983) (lf 97863783038988) (lf 7986896983) (lf 7986896983))) (node (node (lf 1319057) (lf 16107044931) (lf 1319057) (lf 1319057)) (node (lf 68723570860061) (lf 8043645206227906461748) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 1044940129259290680) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389369917) (lf 945837291111677972) (lf 8389369917) (lf 8389369917))) (node (node (lf 1286173) (lf 6641530507245635469328) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 1117005965339295822) (lf 1646665) (lf 1646665)) (node (lf 827461) (lf 122609103372362) (lf 827461) (lf 827461)) (node (lf 3326217) (lf 891820483057057834) (lf 3326217) (lf 3326217))) (node (node (lf 3691372583) (lf 123157382692916) (lf 3691372583) (lf 3691372583)) (node (lf 8781650092016033906830) (lf 105014500835340) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449960527) (lf 8560090965708674318344) (lf 7449960527) (lf 7449960527)) (node (lf 3440961) (lf 891820483057057852) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 3342709) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957911) (lf 8264979100320919928860) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 122607894986794) (lf 66526426882121) (lf 66526426882121)) (node (lf 8658034793) (lf 1044942872669356044) (lf 8658034793) (lf 8658034793))) (node (node (lf 14161207443) (lf 900827139937992756) (lf 14161207443) (lf 14161207443)) (node (lf 1564855) (lf 8265105215404137693238) (lf 1564855) (lf 1564855)) (node (lf 1826911) (lf 120952655151164) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 891794097328144404) (lf 2105583) (lf 2105583))) (node (node (lf 87971467575444) (lf 8043645186436697161744) (lf 87971467575444) (lf 87971467575444)) (node (lf 110514274869385) (lf 1135043453861691476) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 1044956066809110620) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 891810587452342322) (lf 3293461) (lf 3293461))) (node (node (lf 162734700691494) (lf 109963645616186) (lf 162734700691494) (lf 162734700691494)) (node (lf 16175079625) (lf 111057050353676) (lf 16175079625) (lf 16175079625)) (node (lf 70926084186217) (lf 1044909887320457224) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342663) (lf 115455969345596) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2885902347) (lf 119859854393379) (lf 2885902347) (lf 2885902347)) (node (lf 66524816023607) (lf 981870486714220572) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354006221000) (lf 14966161450) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153058410315186360) (lf 8117315071340380995604) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 99516339626117) (lf 1080973874818842696) (lf 99516339626117) (lf 99516339626117)) (node (lf 614467) (lf 7600959383852160712768) (lf 614467) (lf 614467)) (node (lf 15101305049) (lf 972885278027612228) (lf 15101305049) (lf 15101305049)) (node (lf 8658067521) (lf 909818389160345638) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564833) (lf 100066027552796) (lf 1564833) (lf 1564833)) (node (lf 128107668906121) (lf 74773166129160) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803303) (lf 666607514460258312) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244331) (lf 945853785531105330) (lf 3244331) (lf 3244331))) (node (node (lf 1071961176664227982) (lf 13422461000) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605092909203) (lf 1004393986301149204) (lf 133605092909203) (lf 133605092909203)) (node (lf 942131) (lf 8560235080896750436360) (lf 942131) (lf 942131)) (node (lf 3424599) (lf 945863681135755332) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3227993) (lf 990899677409542212) (lf 286725)) (node (lf 1581201) (lf 136352864600136) (lf 1581201) (lf 1581201)) (node (lf 8929206034056095482002) (lf 1004403881905946644) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 990866692060708872) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559941) (lf 878297594512916496) (lf 15944059559941) (lf 15944059559941)) (node (lf 8120705081) (lf 8265123215508996046876) (lf 8120705081) (lf 8120705081)) (node (lf 67626206978123) (lf 122607492366386) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 882786895388819476) (lf 2056315) (lf 2056315))) (node (node (lf 810733704834072708) (lf 117660831105108) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1728707) (lf 8855337980866691924032) (lf 1728707) (lf 1728707)) (node (lf 9445746397716005191840) (lf 1044942872669577284) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8657969217) (lf 7231952430489609371686) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826971) (lf 10469670940) (lf 1826971) (lf 1826971)) (node (lf 58829174300683) (lf 860285394489851912) (lf 58829174300683) (lf 58829174300683)) (node (lf 9150666052579048063176) (lf 7305577260705321746440) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408175) (lf 882806686598266936) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1089541) (lf 3514795) (lf 990910672525819992) (lf 1089541)) (node (lf 133602945179827) (lf 131955757547606) (lf 133602945179827) (lf 133602945179827)) (node (lf 5704818709) (lf 1044940126843371540) (lf 5704818709) (lf 5704818709)) (node (lf 8389304373) (lf 107756703268876) (lf 8389304373) (lf 8389304373))) (node (node (lf 13892968591) (lf 12885426211) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550600218) (lf 9150666020136072118318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 122607895019576) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 801722104780570644) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 102264245534736) (lf 6107389979) (lf 6107389979)) (node (lf 98531217785703672605851654) (lf 981894675970031688) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 108858899685446) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 882803388063301674) (lf 3227907) (lf 3227907))) (node (node (lf 15100813469) (lf 131953073193006) (lf 15100813469) (lf 15100813469)) (node (lf 14765605060) (lf 990866691188293640) (lf 14765605060) (lf 14765605060)) (node (lf 68727060930661) (lf 882780298319052808) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391803) (lf 8560181064089500958776) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 4094074901) (lf 7379508363183486566428) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061571270) (lf 1004411579695415334) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 1044936275599491084) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 981891931620196380) (lf 5570207763) (lf 5570207763)) (node (lf 11658630518499585720348) (lf 8855364995867386429492) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 12839492374438441861148) (lf 107758515421244) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 140754468946140) (lf 7305793440084505690132) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 33537319477261) (lf 7084333429808762830864) (lf 33537319477261) (lf 33537319477261)) (node (lf 48933166964745) (lf 9298167932724164952142) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 1044957723190165586) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 107759387836458) (lf 3293453) (lf 3293453))) (node (node (lf 127005875364007) (lf 105565330604086) (lf 127005875364007) (lf 127005875364007)) (node (lf 15101190345) (lf 105015306240012) (lf 15101190345) (lf 15101190345)) (node (lf 16175194343) (lf 7453313342881852227592) (lf 16175194343) (lf 16175194343)) (node (lf 3178821) (lf 1044942872669356092) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4899086345) (lf 3219847) (lf 4899086345) (lf 4899086345)) (node (lf 135801968418983) (lf 864776895999770652) (lf 135801968418983) (lf 135801968418983)) (node (lf 103972048137830297584173128) (lf 122608700391466) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 70926621024345) (lf 111057922768908) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1220629) (lf 1008913531129298998) (lf 1220629) (lf 1220629)) (node (lf 70922862567457) (lf 8265006138411358617658) (lf 70922862567457) (lf 70922862567457)) (node (lf 1843423) (lf 12818677820) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 8117513229723985657876) (lf 2056415) (lf 2056415))) (node (node (lf 120957017759892) (lf 900799095949033488) (lf 120957017759892) (lf 120957017759892)) (node (lf 119310502125705) (lf 9298167939321234718810) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584161895) (lf 127550597431391) (lf 7584161895) (lf 7584161895)) (node (lf 3490077) (lf 97863783120946) (lf 3490077) (lf 3490077))) (node (node (lf 10994736874783047434250) (lf 138550948364346) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 50033618231379) (lf 118753631862796) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194345) (lf 8117450172732132589576) (lf 16175194345) (lf 16175194345)) (node (lf 3244363) (lf 120953527566396) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 8117540278809540624454) (lf 286739)) (node (lf 131954281660560) (lf 123159127523406) (lf 131954281660560) (lf 131954281660560)) (node (lf 6241820755) (lf 122605479100436) (lf 6241820755) (lf 6241820755)) (node (lf 16846315699) (lf 828743699054886924) (lf 16846315699) (lf 16846315699))) (node (node (lf 1206980094371930116) (lf 864770297789153296) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 136902151184565) (lf 9298167905236374257692) (lf 136902151184565) (lf 136902151184565)) (node (lf 104576584825608357357895706) (lf 891817741525762098) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 990873288056324116) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 136347495596067) (lf 5838921751) (lf 5838921751)) (node (lf 11953940559313576148996) (lf 9298086860234290741312) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 876647) (lf 122608700719172) (lf 876647) (lf 876647)) (node (lf 17249050849) (lf 891803990382575654) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564815) (lf 136349911810076) (lf 1564815) (lf 1564815)) (node (lf 12175328519691862294538) (lf 105012487749640) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1117024664621465800) (lf 8559955857719852957704) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3522863) (lf 972878680487854136) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1409392645) (lf 3228003) (lf 1409392645) (lf 1409392645)) (node (lf 1089973376620331187) (lf 138553095848026) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 48934106488855) (lf 81371108990996) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724918085474065219636) (lf 7248101388) (lf 13724918085474065219636) (lf 13724918085474065219636))) (node (node (lf 18143082815497) (lf 13826023502) (lf 18143082815497) (lf 18143082815497)) (node (lf 1126004372998078618) (lf 837768492375031860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555817045) (lf 1004411580903374904) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615725) (lf 7748461254658811691028) (lf 8389615725) (lf 8389615725))) (node (node (lf 14698127515) (lf 9664364560) (lf 14698127515) (lf 14698127515)) (node (lf 127008023060679) (lf 1135017065582329928) (lf 127008023060679) (lf 127008023060679)) (node (lf 1089999768121016514) (lf 972888576562495562) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3293443) (lf 909828284765110314) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 102266661453876) (lf 319523) (lf 319523)) (node (lf 12322920488879339946054) (lf 1044957718224109576) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1639378441399517284) (lf 1044909887320309768) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3244349) (lf 8560235107285029503032) (lf 3244349) (lf 3244349)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 12148170901) (lf 9297969746852769595420) (lf 12148170901) (lf 12148170901)) (node (lf 9076798001593970114710) (lf 990883183862710310) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 127550328635404) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 878300895061114926) (lf 5570453523) (lf 5570453523)) (node (lf 1564735) (lf 9298167918430513791028) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 122608834625596) (lf 16980353243) (lf 16980353243)) (node (lf 1056891) (lf 8117450179329202356244) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569877) (lf 7084387473004291375120) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259970569) (lf 1008926169741606996) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 1004423677678944344) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 1044946171204288554) (lf 3490065) (lf 3490065))) (node (node (lf 126455515504774) (lf 117659958689846) (lf 126455515504774) (lf 126455515504774)) (node (lf 16174932113) (lf 6375833612) (lf 16174932113) (lf 16174932113)) (node (lf 16040943791) (lf 828737105475076104) (lf 16040943791) (lf 16040943791)) (node (lf 3293509) (lf 972886377069330492) (lf 3293509) (lf 3293509)))) (node (node (node (lf 900799099506311300) (lf 3359103) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076653869361651826838) (lf 9298023790048298139676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 122609640030250) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775456441) (lf 1044956066809085964) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182836931262867980292) (lf 900825483422752832) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11806492703664705568800) (lf 8265042167208377647162) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1843297) (lf 891820484734795844) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 8560262109091584475156) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 8265123208911926280208) (lf 221199) (lf 221199)) (node (lf 13490495625) (lf 9298276029010826690656) (lf 13490495625) (lf 13490495625)) (node (lf 7584161893) (lf 828737101985054728) (lf 7584161893) (lf 7584161893)) (node (lf 3522847) (lf 8117450195821876772914) (lf 3522847) (lf 3522847))) (node (node (lf 61026049810471) (lf 117660629778496) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026216531) (lf 127556167467020) (lf 63228026216531) (lf 63228026216531)) (node (lf 17248952553) (lf 7969885227341442498568) (lf 17248952553) (lf 17248952553)) (node (lf 3359055) (lf 8560181070686570725444) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3244381) (lf 990900776921169990) (lf 1204357)) (node (lf 63225878470707) (lf 14362001492) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241853525) (lf 1004411578487455764) (lf 6241853525) (lf 6241853525)) (node (lf 8121114709) (lf 945837291111350284) (lf 8121114709) (lf 8121114709))) (node (node (lf 3154255887) (lf 13087506460) (lf 3154255887) (lf 3154255887)) (node (lf 136351858475188) (lf 7600869301964008489006) (lf 136351858475188) (lf 136351858475188)) (node (lf 138003542139083) (lf 1004421476105519154) (lf 138003542139083) (lf 138003542139083)) (node (lf 114248065300118170422165562) (lf 801722101559345172) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 14429642887) (lf 1080983770423492698) (lf 14429642887) (lf 14429642887)) (node (lf 13490495621) (lf 1135012667535818816) (lf 13490495621) (lf 13490495621)) (node (lf 942115) (lf 972886377539240006) (lf 942115) (lf 942115)) (node (lf 17249018049) (lf 91266713354278) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214830097) (lf 102266258800686) (lf 2214830097) (lf 2214830097)) (node (lf 15772377291) (lf 882780300131205128) (lf 15772377291) (lf 15772377291)) (node (lf 7315742763) (lf 7231871349203642138632) (lf 7315742763) (lf 7315742763)) (node (lf 3309875) (lf 7305793459875714990136) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122437) (lf 3178857) (lf 1122437) (lf 1122437)) (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (node (lf 103366625961301253300994070) (lf 1004400584578973734) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121147495) (lf 972875381952888844) (lf 8121147495) (lf 8121147495))) (node (node (lf 1224996691971768328) (lf 14631329882) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 68723839311931) (lf 7379562419573154644020) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398294557) (lf 1004421476508172344) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067517) (lf 882786895388966932) (lf 8658067517) (lf 8658067517))) (node (node (lf 14698111115) (lf 131951059927056) (lf 14698111115) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 9298276015816687157320) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 1044946171204460618) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 111055640952874) (lf 3211529) (lf 3211529))) (node (node (lf 1876149) (lf 12080283700) (lf 1876149) (lf 1876149)) (node (lf 16040714439) (lf 105013292728332) (lf 16040714439) (lf 16040714439)) (node (lf 7584211047) (lf 7231925392399170682888) (lf 7584211047) (lf 7584211047)) (node (lf 3350935) (lf 8560280143281303289912) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3228021) (lf 13355835527) (lf 13355835527)) (node (lf 31339772796967) (lf 7084387479601361141788) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882133) (lf 122606687453222) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147497) (lf 945863679390810124) (lf 8121147497) (lf 8121147497))) (node (node (lf 12013707411) (lf 107214061338670) (lf 12013707411) (lf 12013707411)) (node (lf 516143) (lf 864791189650931766) (lf 516143) (lf 516143)) (node (lf 139103322218653) (lf 122609640030268) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138689183988937637950) (lf 7969885233938512265236) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280076) (lf 7600923328666862616592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12101532535098123517960) (lf 1117015860944044116) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040911047) (lf 118754504335448) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 828760191998033970) (lf 3178773) (lf 3178773))) (node (node (lf 7046897703) (lf 136351656640566) (lf 7046897703) (lf 7046897703)) (node (lf 1974497) (lf 122608700391436) (lf 1974497) (lf 1974497)) (node (lf 8855513644349823500462) (lf 945830694041911304) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227975) (lf 972892974139195452) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 3825655861) (lf 927827290783072284) (lf 3825655861) (lf 3825655861)) (node (lf 1117015867454570696) (lf 122610311200810) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 141303956054201) (lf 747678906030800916) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 83418980840616371454885892) (lf 927851487487967304) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1597507) (lf 9298140900131284402234) (lf 1597507) (lf 1597507)) (node (lf 106390194929471084095537184) (lf 945863686705791044) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067577) (lf 1044916484659019796) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 9150666003643397701648) (lf 1319067) (lf 1319067)) (node (lf 15638143177) (lf 107764958093380) (lf 15638143177) (lf 15638143177)) (node (lf 7584161865) (lf 990866690986311688) (lf 7584161865) (lf 7584161865)) (node (lf 3522857) (lf 891810590002561074) (lf 3522857) (lf 3522857))) (node (node (lf 11745419407) (lf 136352327729216) (lf 11745419407) (lf 11745419407)) (node (lf 102158438002440724053245970) (lf 7248535564) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 974963) (lf 8560199052099731406856) (lf 974963) (lf 974963)) (node (lf 3227987) (lf 7969939303522319876164) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 8117540285406610391122) (lf 1597575)) (node (lf 92487031301390908245950482) (lf 16643981396) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5973385237) (lf 972882532805312532) (lf 5973385237) (lf 5973385237)) (node (lf 8389599317) (lf 828753594659684364) (lf 8389599317) (lf 8389599317))) (node (node (lf 9731956871) (lf 12080144436) (lf 9731956871) (lf 9731956871)) (node (lf 33539064487979) (lf 7379535394676855488558) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855771) (lf 1044957721042681906) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980598971) (lf 7748434233061047418900) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 85771570872336) (lf 3959660571) (lf 3959660571)) (node (lf 56630687948871) (lf 9298167925027583557696) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990885) (lf 1044943978019749958) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 972868786225610790) (lf 3162371) (lf 3162371))) (node (node (lf 6509830161) (lf 11677630510) (lf 6509830161) (lf 6509830161)) (node (lf 1663173) (lf 909801897895477256) (lf 1663173) (lf 1663173)) (node (lf 16040943819) (lf 8560036922513145774088) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 8117450199120411656248) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1613957) (lf 3244397) (lf 1613957) (lf 1613957)) (node (lf 3557187605) (lf 783712102706954268) (lf 3557187605) (lf 3557187605)) (node (lf 135804250415315) (lf 122606687060006) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986798647) (lf 101159096745996) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (node (lf 35738221977629) (lf 8265006135112823734324) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725987057693) (lf 105015709368376) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 972858889278554132) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944730714125) (lf 6862891436130552741904) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964805) (lf 1135020364117213262) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 972892981051457618) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 909834881834975274) (lf 3178765) (lf 3178765))) (node (node (lf 6912598055) (lf 131953475846196) (lf 6912598055) (lf 6912598055)) (node (lf 1695945) (lf 91265840758796) (lf 1695945) (lf 1695945)) (node (lf 7449960495) (lf 801715507710803976) (lf 7449960495) (lf 7449960495)) (node (lf 3473729) (lf 909834881834975292) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135802102669491) (lf 9150422815860589019164) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287332425) (lf 12818284586) (lf 53332287332425) (lf 53332287332425)) (node (lf 8658034777) (lf 107759387836428) (lf 8658034777) (lf 8658034777))) (node (node (lf 12013756563) (lf 107214463991860) (lf 12013756563) (lf 12013756563)) (node (lf 1564847) (lf 9298276005921082507318) (lf 1564847) (lf 1564847)) (node (lf 794719) (lf 122610311200828) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 7748542319452104507412) (lf 2105567) (lf 2105567))) (node (node (lf 990879889489084564) (lf 8265006115321614434320) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14564270279) (lf 8265123247394833252438) (lf 14564270279) (lf 14564270279)) (node (lf 15503777959) (lf 1044957723861254236) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 909824986230259762) (lf 3326229) (lf 3326229))) (node (node (lf 162734700544008) (lf 12482936890) (lf 162734700544008) (lf 162734700544008)) (node (lf 15101141137) (lf 115461539381260) (lf 15101141137) (lf 15101141137)) (node (lf 1657386792662171752) (lf 74774038937608) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3424585) (lf 990910671452045372) (lf 3424585) (lf 3424585)))) (node (node (node (lf 5033517067) (lf 9663963152) (lf 5033517067) (lf 5033517067)) (node (lf 8120639543) (lf 1008892084881096732) (lf 8120639543) (lf 8120639543)) (node (lf 1117015867454570696) (lf 860288695843356722) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1153058410315055288) (lf 747678909252026388) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 810733704834072708) (lf 113262784577614) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 680003) (lf 900825484228100160) (lf 680003) (lf 680003)) (node (lf 123709890961569) (lf 1004421477313478724) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658034801) (lf 1044926379994726438) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826977) (lf 102265050841116) (lf 1826977) (lf 1826977)) (node (lf 8560262138234951729288) (lf 860268901815189512) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 6567707497755597504520) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260715) (lf 8117540267814424346674) (lf 3260715) (lf 3260715))) (node (node (lf 1581231) (lf 117661166649416) (lf 1581231) (lf 1581231)) (node (lf 1089990970954113218) (lf 105013292908564) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896979) (lf 8117540244724680163336) (lf 7986896979) (lf 7986896979)) (node (lf 3490135) (lf 8117540277710028996676) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3277145) (lf 1044942872938086468) (lf 548869)) (node (lf 1974465) (lf 138551887888456) (lf 1974465) (lf 1974465)) (node (lf 48933972369477) (lf 81368088805396) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 1044909887589253128) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206973497100812292) (lf 878300893047848976) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 106115288719541) (lf 9298140883638609985564) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608357357961290) (lf 882810542271004722) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615731) (lf 891794094777778196) (lf 8389615731) (lf 8389615731))) (node (node (lf 98966516703364) (lf 119859854393428) (lf 98966516703364) (lf 98966516703364)) (node (lf 1613893) (lf 9150485886046581620800) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 1044957722250641476) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 7969822193439333613606) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237135) (lf 119857237147676) (lf 1237135) (lf 1237135)) (node (lf 12175328519692063694914) (lf 860288693024784392) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117024664621465828) (lf 7748299118475156291592) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440943) (lf 891813885987225656) (lf 3440943) (lf 3440943)))) (node (node (node (lf 872488965) (lf 3539297) (lf 1044953868054364248) (lf 872488965)) (node (lf 102816485367955) (lf 136353804124246) (lf 102816485367955) (lf 102816485367955)) (node (lf 1761367) (lf 1044957719029415956) (lf 1761367) (lf 1761367)) (node (lf 13724936103172049240148) (lf 111055640805388) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 7600842263877932630150) (lf 12885450816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001260109979) (lf 8855256909476329340980) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029609626) (lf 882810542673657912) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 828743699323617300) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 105562780467216) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821732469624815622) (lf 1008916274136907848) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 122608834936902) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 909824986230177834) (lf 3252619) (lf 3252619))) (node (node (lf 12953329809) (lf 136351119769646) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 1004423672310235144) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 891787497708011528) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506491) (lf 7969903268128231079992) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (node (lf 11363464596172608782356) (lf 810733700471226396) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8191327264458147414166) (lf 1004413778718703654) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 107756703416332) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422740499) (lf 1008913529384468508) (lf 3422740499) (lf 3422740499)) (node (lf 11658900736126696767540) (lf 9298086853637220974644) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 12839492372788973043740) (lf 122608700391484) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 140754468946140) (lf 7453367392674450538516) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 51129505521677) (lf 6862999522521609830416) (lf 51129505521677) (lf 51129505521677)) (node (lf 57729259986953) (lf 1008923970718318676) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 115455969452114) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 909835981346619434) (lf 3326221) (lf 3326221))) (node (node (lf 127005875298439) (lf 109963377180726) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893181585) (lf 122607492284428) (lf 13893181585) (lf 13893181585)) (node (lf 16175194319) (lf 7969822176946659196936) (lf 16175194319) (lf 16175194319)) (node (lf 3195205) (lf 107759387836476) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205138888510980100) (lf 3244411) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7010591510958326464662) (lf 8043645193033766928412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438565960) (lf 108864469516330) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 66527500640313) (lf 115455969345548) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 29139004465171) (lf 1080971125167358006) (lf 29139004465171) (lf 29139004465171)) (node (lf 11806492703664705601592) (lf 8855301948771138011194) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827035) (lf 7248535612) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 8560235087493820203028) (lf 2056383) (lf 2056383))) (node (node (lf 270359) (lf 981863889644453904) (lf 270359) (lf 270359)) (node (lf 128106595147913) (lf 9150666044325327929434) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032807) (lf 127558314983528) (lf 8121032807) (lf 8121032807)) (node (lf 3359007) (lf 7305793456577180106802) (lf 3359007) (lf 3359007))) (node (node (lf 10994736881380117200906) (lf 109964048269376) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 47834460741651) (lf 122610042732556) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194345) (lf 8560172030501967134728) (lf 16175194345) (lf 16175194345)) (node (lf 3260747) (lf 127550597431356) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 8560262136579375169606) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 131955220676686) (lf 1466419) (lf 1466419)) (node (lf 5704933445) (lf 882810540257738772) (lf 5704933445) (lf 5704933445)) (node (lf 16309182643) (lf 81367887151116) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 900827137522073616) (lf 1171471) (lf 1171471)) (node (lf 105565532897460) (lf 9150666010240467468316) (lf 105565532897460) (lf 105565532897460)) (node (lf 121510733439179) (lf 1004411580500721714) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332443) (lf 1044916484390076436) (lf 8255332443) (lf 8255332443))) (node (node (lf 12282159251) (lf 1080981571400237142) (lf 12282159251) (lf 12282159251)) (node (lf 97926681115941660810297348) (lf 981890277923520576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 909835982755938374) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 972868784883204134) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826959) (lf 138548935098396) (lf 1826959) (lf 1826959)) (node (lf 14698537163) (lf 74773166522376) (lf 14698537163) (lf 14698537163)) (node (lf 1117024664621449416) (lf 666607518889443336) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3162419) (lf 990893079265771576) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630618117) (lf 3260771) (lf 4630618117) (lf 4630618117)) (node (lf 1089971177462849682) (lf 131956428636256) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 47834326425623) (lf 122605479493652) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724936099872574701620) (lf 97860561813516) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 1224988445433233416) (lf 688163) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 137451705688218) (lf 8264979113515059462196) (lf 137451705688218) (lf 137451705688218)) (node (lf 68725987057755) (lf 1004418177973239864) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615677) (lf 8117396136133673811988) (lf 8389615677) (lf 8389615677))) (node (node (lf 12550627475) (lf 117657408552976) (lf 12550627475) (lf 12550627475)) (node (lf 118210990497927) (lf 8043744296414825070664) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876069) (lf 1004421477716131914) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 972878680487821354) (lf 3318163) (lf 3318163))) (node (node (lf 352291) (lf 105565196386356) (lf 352291) (lf 352291)) (node (lf 12322920488879339945998) (lf 105012488142856) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1639378441600868452) (lf 74774038790152) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3277117) (lf 8117540271112959230008) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11208302727) (lf 3506545) (lf 11208302727) (lf 11208302727)) (node (lf 12416622741) (lf 6863008536317934354460) (lf 12416622741) (lf 12416622741)) (node (lf 1777753) (lf 1004423674323501094) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 7248248844) (lf 16577781943) (lf 16577781943))) (node (node (lf 82814444134824463330082835) (lf 878301994572759086) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 532543) (lf 7084387493895012302902) (lf 532543) (lf 532543)) (node (lf 14832853149) (lf 111057050353724) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 8560172037099036901396) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569869) (lf 7379535378184181071888) (lf 51131384569869) (lf 51131384569869)) (node (lf 57730333745161) (lf 1117012562409111636) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 1044953867785855064) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 111057922768938) (lf 3522833) (lf 3522833))) (node (node (lf 126456052375686) (lf 119858981978166) (lf 126456052375686) (lf 126456052375686)) (node (lf 1843401) (lf 14965768204) (lf 1843401) (lf 1843401)) (node (lf 16040911055) (lf 882780298319200264) (lf 16040911055) (lf 16040911055)) (node (lf 3342661) (lf 1044943972181000252) (lf 3342661) (lf 3342661)))) (node (node (node (lf 109960357789828) (lf 3383707) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653868811560468630) (lf 900805693018800156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 118760074313770) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775325369) (lf 120953527566348) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182981046450943836164) (lf 981890277923356707) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953526433) (lf 8855337977568157040698) (lf 12953526433) (lf 12953526433)) (node (lf 70925010313249) (lf 1004411581708681284) (lf 70925010313249) (lf 70925010313249)) (node (lf 1958111) (lf 972858890620960788) (lf 1958111) (lf 1958111))) (node (node (lf 188431) (lf 9298140877041540218896) (lf 188431) (lf 188431)) (node (lf 128107668906181) (lf 9298276037806919712880) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258185) (lf 74770817318920) (lf 7047258185) (lf 7047258185)) (node (lf 3375401) (lf 8560172053591711318066) (lf 3375401) (lf 3375401))) (node (node (lf 11142112669538808283150) (lf 119859653066816) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033618214931) (lf 127550328922124) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974505) (lf 8117459179931387346952) (lf 1974505) (lf 1974505)) (node (lf 3457359) (lf 891820485607211076) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 1044943972449714246) (lf 1597573)) (node (lf 63225878437907) (lf 14630469716) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133264076821) (lf 909808494965243924) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389550165) (lf 972858889278226444) (lf 8389550165) (lf 8389550165))) (node (node (lf 5301739535) (lf 11677319203) (lf 5301739535) (lf 5301739535)) (node (lf 136352328261814) (lf 8855247898978539700270) (lf 136352328261814) (lf 136352328261814)) (node (lf 138003542139035) (lf 990896933328093234) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599027) (lf 7231925398996240449556) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 1080987068958376032) (lf 14429905047) (lf 14429905047)) (node (lf 1026930679425286276) (lf 8855419045659984740416) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 106994141370981130044981282) (lf 1004421477447696454) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952513) (lf 7748515307749944885286) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346525) (lf 105564793733166) (lf 4362346525) (lf 4362346525)) (node (lf 14698504331) (lf 1004410478170505224) (lf 14698504331) (lf 14698504331)) (node (lf 7449960523) (lf 7305658325498614562824) (lf 7449960523) (lf 7449960523)) (node (lf 3326259) (lf 7453367412465659838520) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 33538930286643) (lf 138554572243056) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038939215151126) (lf 860288695038050342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 990889780730806284) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187983) (lf 15033983072) (lf 1187983) (lf 1187983)) (node (lf 33539064504349) (lf 864790090139303988) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605853) (lf 990893079467360312) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389501021) (lf 891794094777925652) (lf 8389501021) (lf 8389501021))) (node (node (lf 14698373275) (lf 136349106503696) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 981897974504915022) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893029) (lf 1044957722653294666) (lf 893029) (lf 893029)) (node (lf 3260681) (lf 120952453562410) (lf 3260681) (lf 3260681))) (node (node (lf 15302295684) (lf 117659824472116) (lf 15302295684) (lf 15302295684)) (node (lf 13893165199) (lf 81370235961356) (lf 13893165199) (lf 13893165199)) (node (lf 7584211023) (lf 7305712368694143107080) (lf 7584211023) (lf 7584211023)) (node (lf 3375425) (lf 990893080339775544) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407757334) (lf 7379535384781250838556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348809) (lf 105015306240042) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147481) (lf 972885277557686284) (lf 8121147481) (lf 8121147481))) (node (node (lf 14161191059) (lf 963877534318641198) (lf 14161191059) (lf 14161191059)) (node (lf 1581247) (lf 9298023804341949300790) (lf 1581247) (lf 1581247)) (node (lf 16980353181) (lf 118760074313788) (lf 16980353181) (lf 16980353181)) (node (lf 2105595) (lf 8117459186528457113620) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230805) (lf 864770298930003984) (lf 121506572230805) (lf 121506572230805)) (node (lf 13490512069) (lf 1135030259721961556) (lf 13490512069) (lf 13490512069)) (node (lf 16040911015) (lf 122610042896472) (lf 16040911015) (lf 16040911015)) (node (lf 3195157) (lf 8560118010396182773810) (lf 3195157) (lf 3195157))) (node (node (lf 7046750217) (lf 138550679928886) (lf 7046750217) (lf 7046750217)) (node (lf 1843345) (lf 108858027065356) (lf 1843345) (lf 1843345)) (node (lf 1974385) (lf 972852292208787464) (lf 1974385) (lf 1974385)) (node (lf 3260743) (lf 990907372917112892) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2885787659) (lf 13086916643) (lf 2885787659) (lf 2885787659)) (node (lf 66524279136309) (lf 7896134290838605381660) (lf 66524279136309) (lf 66524279136309)) (node (lf 123159866687688) (lf 127556167467050) (lf 123159866687688) (lf 123159866687688)) (node (lf 136904835801273) (lf 7231871355800711905300) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10182981059645553156100) (lf 963880284506996808) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 565315) (lf 9298167921729048674362) (lf 565315) (lf 565315)) (node (lf 12987084341976450695200) (lf 945863680263340100) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 828753594659717158) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 95667980976156) (lf 1319063) (lf 1319063)) (node (lf 14564270217) (lf 122609640030271) (lf 14564270217) (lf 14564270217)) (node (lf 8121032777) (lf 1044909887320064008) (lf 8121032777) (lf 8121032777)) (node (lf 3162411) (lf 909824988512075826) (lf 3162411) (lf 3162411))) (node (node (lf 16040452263) (lf 138551351017536) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020455122562727954) (lf 14966161420) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1007731) (lf 7969939270536971042824) (lf 1007731) (lf 1007731)) (node (lf 3277139) (lf 8117513256112264724548) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 972892975481421906) (lf 1204363)) (node (lf 92487031319405306755432466) (lf 16912449620) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241820741) (lf 1004421474092253204) (lf 6241820741) (lf 6241820741)) (node (lf 8389599285) (lf 91263491948556) (lf 8389599285) (lf 8389599285))) (node (node (lf 11745222795) (lf 13087703092) (lf 11745222795) (lf 11745222795)) (node (lf 33539064422427) (lf 9297996778346138517550) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003407790235) (lf 105015306715186) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315739) (lf 7969795161945964691476) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 95667175669776) (lf 6107144219) (lf 6107144219)) (node (lf 47834057990151) (lf 9150666030031676768320) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876163) (lf 1044943972181205062) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 8560280133385698639910) (lf 3187075) (lf 3187075))) (node (node (lf 6510092321) (lf 117659421818926) (lf 6510092321) (lf 6510092321)) (node (lf 1810635) (lf 1004413776705437704) (lf 1810635) (lf 1810635)) (node (lf 16846250187) (lf 747672312182259720) (lf 16846250187) (lf 16846250187)) (node (lf 3506487) (lf 8560172056890246201400) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3260781) (lf 1105927) (lf 1105927)) (node (lf 33538930286613) (lf 9297942725255005323292) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 882810541465698342) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 882806686598234124) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 16644595832) (lf 1543675923) (lf 1543675923)) (node (lf 68723839311925) (lf 9298023803242437673012) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718556701) (lf 101162318291000) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 990873288056471572) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537051025421) (lf 7084252365015470014480) (lf 33537051025421) (lf 33537051025421)) (node (lf 57729259987013) (lf 8265105228598277226574) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908965) (lf 1004421478253002834) (lf 1908965) (lf 1908965)) (node (lf 3195149) (lf 972885277557686314) (lf 3195149) (lf 3195149))) (node (node (lf 6912663591) (lf 136351522422836) (lf 6912663591) (lf 6912663591)) (node (lf 1843407) (lf 122606686879756) (lf 1843407) (lf 1843407)) (node (lf 7449927727) (lf 828737102253850632) (lf 7449927727) (lf 7449927727)) (node (lf 3506497) (lf 945863679390810172) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 9297996768450533867548) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 14965768234) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121032793) (lf 1044943972181000204) (lf 8121032793) (lf 8121032793))) (node (node (lf 14161240211) (lf 900827140072210486) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 7379562422871689527354) (lf 1581121) (lf 1581121)) (node (lf 778331) (lf 127550328660028) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 8560199058696801173524) (lf 2105535) (lf 2105535))) (node (node (lf 990879889489084564) (lf 8855301925681393827856) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15638012103) (lf 9150566962934502342742) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266164902) (lf 120953527591004) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 972875381952970802) (lf 3375389) (lf 3375389))) (node (node (lf 1333122668064718856) (lf 123157785346106) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 16175079569) (lf 115455096930316) (lf 16175079569) (lf 16175079569)) (node (lf 1657395039200723052) (lf 7305793433487435923464) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3457353) (lf 1044953867785797692) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13624369291) (lf 9664225296) (lf 13624369291) (lf 13624369291)) (node (lf 4362543157) (lf 1080949679992766492) (lf 4362543157) (lf 4362543157)) (node (lf 136354476007624) (lf 97860763222066) (lf 136354476007624) (lf 136354476007624)) (node (lf 1121531562716496056) (lf 801722100888190996) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 85771907383428) (lf 963883583041880142) (lf 85771907383428) (lf 85771907383428)) (node (lf 1614019) (lf 7896107289032050409536) (lf 1614019) (lf 1614019)) (node (lf 15101304993) (lf 990899676537126980) (lf 15101304993) (lf 15101304993)) (node (lf 8658034785) (lf 6789203551122010554406) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269911) (lf 105563585773596) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 1004384089891045384) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 6789068426640514777096) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309867) (lf 972875383295377458) (lf 3309867) (lf 3309867))) (node (node (lf 1433745) (lf 119860189937736) (lf 1433745) (lf 1433745)) (node (lf 981902380672499858) (lf 122605478952980) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896947) (lf 8560262102494514708488) (lf 7986896947) (lf 7986896947)) (node (lf 3539287) (lf 8560262135479863541828) (lf 3539287) (lf 3539287)))))))
set_option maxRecDepth 524288 in
private def p29237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc2199c3010665100e1828402888b13a4222444789d2111a282c4e50a0912a627384a8894b139c25244a389ce128a253c4e7094d45261809148a2130c14884506b89d241aa83fc2db20fd45a6019911101f9459e061821d21a603d28b2d02b039e154c1be50b98aba42e23b4c76902e5447625c911ca2c700c4187516181ea457e871830e8ee321843b847fd904a1ff23cec8610f394576095815aa2b705246bc51598392072c8abc0110a3206da8aac62d22a70c3c8a8c7cd10b1453e0619124a29b1d6c42c514b809e016c1be514980b6157419c51478146027c011430f85ee0c3a8a2c525003a07328a1c4dd0e0e13d28a0d1410812107420c8ec8a27f0acc89f5141a282104c2078ecaa2833b8c2128ff49e2f09e44bd4401860a100273cd1411cf2109478b51418826103c73b513f8976447289ec11d02a544ee2098ff6a27310942098ff88ff31bfc270913707ca202c406886f10d6206c3fc90db02ce10da88ec19f223944de092869307ca122a89ac69d055513e626e84f8862f00dc18b51338aa6162a2e2c45f08aa288a2e1c5c50b8614b2898c81f10bf218442f512f89ba066425d84f4a25b09f414289c4a25344a4896814d029e35a2896cd8b029235d2895c5530b0d44a66c08d6f02963762893c6d90dc21b02892c2f7006203cc871830e8803183c20051238252056a890c4e90c9a0cb4225440181c2100288fc37d07660ce288ec4dd0e0e13d484d82ea855b0b64156511b806a013c03451198b2a01dc28b81e510661e063da878096c3275413c89f496bb40a45ae83e516c1445e06b8402a22b005c00e8068a22700cc07f9111803601a2887c4e909ca11e2886c2330046442e09982aea213139c27483fca20f156c2ab86f2843b06c410e5105860a035c20051038b2a06bc83942f38e1e0bca880c305080143fe4e3827913cd1ce640c8738a1fb00cc03750578aa6072a3c1d0570f0543ee04a81f2855f0b6415750f9825605822e8c5d10b9a14b2185c2f70615403e0d7807703cd3fa68078fff068e3fa2807c34d0682403a87bc34d0a6a0c3a87ad0530e7909ce13989bf135609ec4d750f3807203f2878c6e10dae1a02877c02f21d543b60d7807d03cd43ae29c8310a1d314e42ca82f7035e01dc01781e70eee0c423e6c8190f99439e2a0803d036d1d6e40c875aa1cb17b42f386f2a1c71f3c3aec7b50eb937e66fc840f1bc9438621184131bf1437e29085230d5140ae2ae902aa1bb1b9c37186e1038a09bc0c381faa1b7117c27a50d985ae1c640d482f2a1af1c3c36350d589ba1c0c27b41e3835e17ec14e821b206a078a825c5372095434e3c78754a1a3429438486f2a19f0c0427584e90671433633686730de5432e20e80f2a19301f40f2478f90c61e3a863c24f218b00e40db50c381c21012860c02b061a019c85fc7270f8d42461679090a17b00ac18650bb860201540528338a173016c85bc1f7039942d612c902aa167114450f50b1859e1c0c84c909f215f1edc856c86f0f0542ae40e90a990d61d8283dc63920f5429e2f090570fd9429634c86970a59428e16b82f2a14316e42f0509f8b7206ec0f9509d89ba067c84884f721371efc411c8251045426616982792123067c176507b85a606ec2dc81f302de095a83ac4e705b21a9c37941658c1e0384117416382c605d40b250738a2e42442d65071847a109406180f48e6b152c02483268e4f219439a46838e4e41ea33fc6830db219fa41ec13b01f91c9e8388dc70a5e15047cd834d20e63ecc3e48727107a3cbc2ca9074a12f1adc2d650958e3e1f1283ac52f20e9424e28b90919076218c414508f8d6e108c317508d8b2616a2845c5950b51422635c8508a0e341c401a9077817201a2838d0770a8241c47cd50779e5e15047cd8fb30b2a01447d1833f05f214bc83b5087861a42162d690838f92420642e883ca0f31ae43174777a0f21dda395c72b10ae18ba83fc651022e09aa83ec0b900d941ee29f8fb08fc31f8483cc8630f8941de18687c90e4e20f483ac5ad0d723e32839c2f7061a41c60178e40a0df14ec0188425062141b620980c501e941ae328811708911d664228758a0d305cc406886b0ed10dee3f088630e79041e0a5808c82030dec0384073820e0054080407180e60044038506786ea1614335c66b0ce21bca832c5530b5f097c2d5c057039d14262d785090b55418e82d80fca0c3164c2d6505f85fe0dbc18b505d8d4a0aaa82dc0d301a20642365c4eb0ba60eea364c6c90dae1b2a3ecc8190fb140ee81d8776a0b31b542f0886d20af21bc42347d190c61f8238fc71f0fa1415606a8102a0a7218c3bb50518fa61f8a827c5950b263cf23fbc72b0fed20de2a283248e471c8c41b504d81ae03fa825c6b90b59412600f80fe8f271cac3c947d38e461f4a823c2ff062d41161af8588a0871cbc3bf504185fe0dac18b503f8b5a40f63f0903b90c620ea81cc6f70bc11fa62f785888e5f1cbc3f4503785fe0d7418b50358f221dee42e877aa067035c082503190421d2e426874aa05f044408a8022a05b044c0878022a057016c0e742eb859e0baa13bc0d5045d09ce139902b04ee2712815c9f504e70a0413989d4a053117c2288a269bdb05dc0bf816096c705e40c0816096bf0cfc1a683491bd92d765af845f08aa2d725afcb6308a22d7a174c19f05d1) (ReplayFast.packedGroup 6 0x17dc2d6882d23c116362c685190b1d484e37b819d0972476a8e3c5b9012a1d7c3b190ad0e96212c8e35211832a1c0c25d91daa397025c0ca91cb206340c4058520f8332472a902d20502a54836019806aa4170ebc3f7c7ef1041482606a822aa40f045c22547a18f421b528b8c6f922e148163b287a6a36b46d40a9520180864802901c1d90bc148062a390c88ec312f43b051ff823e122a8e8c3b1075e15148e8838c83bf06e40ef51fd810e47ee3a387cea3f31cb43bf51f79d7a10947e051f5a19601a28b7d16f09e947ce2ac8336899704b42658160a3e31fec40f51ef901a20728f6c097016147ae2eb820ca3d3013c01151e78a7e162a152c11d05494796093812900450a9615d82a4a3c704b40b051e1908e177a8bbc57500ca45da8efc5ad23bb1d1c42151dba39245b28ecc0d70205475e32486f2a3ab17041d746098c121bca0f8c5c103e1474e3df882309f147463978766a39f00bc04542eb85820baa31ec2bb0c79473637481faa39712f437c84f6a3932084425874b103642b404a85b9238f428442e81d7016541c61609070854b1a3415247df8fbe20828e2c19f223d470e8c485dea38340c427c51bfa15a1d228ded02d04d946ee04c83b0a0e3065c25e911e908b1a9c254463d8d1a047416884bd0df2066426e881b103a1e8c8548845054a0a8c0a981550d7e41c403b85950bf6030c2d4883b20a61e3c3b681e5043a18f42df882ca32316dc8c851b9812e0ec41a385e0a36f16e48ce918d0bbd46d68548768a367049434982a4a363013c0e651af871e128a8b8d17109ed46b62a981cc85d71bec17551ab8b6e0eba8d4c0650165469e2ae8336a34b047c25b91a38d1612328d0c3930101467e09b86a7094d178e374844a8bbb178c36785dca33b065c8cdc70505d546663a687bea32f1c1c1755195806a06da8c9d0ab02a9447e383911ea323025c1d7518f909617828c6c7c110a1462e01a90daa31345fc27c5187823e1a2c1f2848aa30b15d48c1c5b70bc1460627b917f9046213a8bec0b900e145ee2ba90a0a2f317040f947758eea21428bbc0b30e9e17828bac7f70f9545ce345848aa2e31afc8b7c845103944de81880b2a23f0bac88cc7bf104613da87dc7cd0ecd43de3c0876aa1d700e486dc53f036d432e025804d032143263968766a18305cc418474f8e9e214285ec01900d1427629d9154a1330cac2255097812e02ca847c6f9097a13d23d4c7a9104d421e070860f046141ee008801b020941c629b86be96c30c0c88f4b5d835e446243ac2f7210d1fe631b87f890e717145ae41e38476078a438c2f7218121be13e907a90db00a4865486b8dfe436a083c02d020d21a629b908e90cf14dc84b4865859e4272431c4df226d218601590f690bb0b5487d42ab85ba0aaa42bd12d16c1213617b90ea906f0bdc85e48258b36432240cc2f9106d204638390988f8700c4838421983620862176c2cf05d907c616a81f083cf06bc0f341e5835e079227bc4dd09ed0c8617c8320864f0be4193425785a6095a0f9c2d503e507be16a81ee87170bec1c5421f8362087a10dc1b104350ba616782e885cf0b3c173430d85ee0c32184c2f706110c4617b831087eb0bf41fa432385f20c8a192c2f906490ca617c832887e70bf41f9448989be1222246c4df09190ebe27183ae890f137c24347538f861d4a3e0c7c30f811ea63e187a88f431f0c3d0478d8f861e323bac7c30ee91d3e3e1874e82e720940b940cf904a033a3b2c8250ec91fc641287f08f6b2094408474d904a1d32007c7b5001d1ece3da87b28e8f1ed43a3473b8f6a1cea3cbc7b50f2d1cb640c872c8e8b20643a2484b909a212a3f7c84d0fdd1f7e42687de8f1321343c44773909a1dca3fdc8610ff51f7643087dc8e6321ac398484590d621a2406c86b10191e9643587a4905b21bc416475190de1d42405c86f10151fb643787ec8f4721bc3d1479b90de1e6a419c84510ad205e4228816900f211440347af908a1eba34ac85d0d29205642e88148fcb21743f247ad90ba1eb23a0c85d0e81200e43288028edb218c3b6471d90c61c723f9c8630fe51b5643a86d4906321cc36a482f90e21b52416c86d0da91a5643386948a2f20bc28b482b905a145a414c82b0a2d1db641485168ed720cc28b47679062145a0b9c76b02e51d4e3b681728ea31d9c0b940cf8ea6033a398c751019d003e398800e8e5b1cb400747298e52003a392c725001d1c86390800e8e3b1c7400747618332137427b881d10d61d8408e81530d1a206c43787a3047a0a8e16882a2854b0b44152448b89be122a219c4e1086510de2708436886b138421a443989c210e21d6c4e307590ec627183b087130bec1c4438d85f60e321c3c2fb070d0fde17e83f689eb137427a44f189ba13c2279c4dd09e5450e0cf9142a26b0b6489a431785fe0c5a179c2d705e5445e1829116a16b157485a516d833a4352848c707212143b62cd90eca187183c861506f85ee41ba39ac2f90e69417e29e905ea0bb0b6482e41fb85ba07ea1ddc4eb0775128627384a087370c0c1cd426985b609a2136c2db04d909be16d826e87fb0c141fe516b85b20aaa154c2d905511016182840487ff0c141ff433786020cda226c4e90899112e274844a889313a4224426785b6099a135c2db04d50ce61808338866b0c0419a43318602)) (q (ReplayFast.packedGroup 6 0x19843164aed80a201aa568c2dd05ae0832527c59510cd253e241838c8b1f01e41c542158b2a31da0e8d273149e08540e88bed248e009c5d441d1949e491c10a894f0a8207440148027176a431c0ec8bc883a308544a78541060e163c0128a4f250a06dc0e88b85046a16542fd8b8d053a30ca2c7c215149e491c2c7494f929e00ac0138bd0929f2e4c0178b788b1f2fcc0138bae842b163c4a781d198c20b6416e8a4f05b6072c62e8bc1250a315c0d881d118ce0be49398c770a861b9c36f817b030631e429883a3073a31cc363816118d2053c35e859314be294c10a9072929f293c92381d1129e2dc45688aeb97260d1c6754ad1949e0cec16e82db039614640e48011208d2a76807877f0e8a49724a7c1af149e0b7416d81cb0a86072401f928503a22dc457785d704120f541e883c11802253c14e8ce519922f2c298859505f201dc2d48bfd1075253e16c82db05ba0b5c4a78adf15a22a745768aeb0b822174857881098031b9c36f817b030631f2577ca4f250a1b9c36f817b03060b7416b820d01520f4c1e183d715de300463ecc87178a320464f83a30d8e058464b814f0d7a29ca600c1af05ba293c16d81cb0a86072401f81d1053a33946648bcb0a62165417c807725021cf45fec71d042e1db2577c2d905b60b7416b8adf15a22a745768aef15d602648584b71a4e6340c5f68a4f250a49cc64d8d6319c2403c3bf8745074649740a78d588b1f49cc52781d1060e491c2c78d1d17520d049498837250a1f1463b8c9b1ac633845f69053201d163e527924703a20b6c16e82d70a6a2e6418687cf0e8e072c28c8c7d0bae08340548bfd25022fcc2ec85db16f2076416e830d0f9e1d1c16b85d7041a02a49408bcb17e630043298bc916e2293c16e82db0396146416690c7176a109435c858e97fb14d418687cf0e8e2f045c18c5d011a07640a48c59218e2ff263eca4f0a6a07449238b99061a1f248408c7d18f2422462e4c7d85ba293c16d81cb0a8607449238b990a6a0c343e387230af2194c8968c01949e0b7416d81cb0a324a1418687c520a64a849518c01218e31f4651900f197930066158c09201e3002951cbb5218e2f22950c1af149e0b7416d81c9007e4a1418687cf0e8e0bdc95080c3001e01dc5e482db05ae0a5a950cbc519024a7e0a4925ca53b0a7463050bfa17e0c3a94dc42722014a663ec8766a52f166c87b90eca52b1ddc186512d85b60b5c8964b99867e0d345cc52938a6614ec68149c393b209e44e15291819a1c72947c03306ee01aa946d2450f06217256cc27915b14a2e24783fca29f10948a7528980224a1e00d810285230b6c16b8290a50b0b6416d82dd0392006c11992838a46072a940c077010d49fe2ca876ca4e749cc527527d85b60b5c42b527b846a0a3a93bc533047a49da390c7d30e4149e6491827b124d49de2fd905ea4eb00440e441d185b60b742ae805b03a149ce16d82dd20ad49c621d8476a4df0ad44ed526d88522d22935c545064149a621d8051066d499e03e859b0719499603c808aa4c710ec930c4fb08ed497e1b7858ca0bf197c20e862c98a70b6416d8c3f81c2183c1194c3b89f611fa61bc03b20bd30ce000800303ce40d410f4c31908e17825fcc78d0da92eee079914d0c59293e92f8bf9177630fc37382d90dbe05ec0c18c531876056c618814924c2293c61b82490d8630cc35c829d14bd498661d8c530dce1b7c16b86c30d7229b2527c27918761b9c16c86df05b6293c15a86c314a5497e61f86e705b21b7c16d82d7049e093461b8c331876314c3618c310d720a74569827915d12ace1598ab2a4bb01dc045500f853a290e2ca900e9483290c52082b5149949561a38545008a0c9a928c43b2209493e21d83630aa20cda628c605019a0fd21b8c9bb137212bc4e0431786e20c5a61fd24d1866439c61f924f18a22fe492a8031084a49442fd821d0f2a49663ad80f2a4a3493411e8c3298a30b6416d82d7241200e46288c33036e08e429f8c3705234944148437386e64962927c2db05ae0a3c927525b8bf618b292ac2d905b602f4061822b1865493e92782d724aa30da92cc53d062d495e16e82d7017217bc106525584f226ba929c2db05ae0a3a628c2db05ae00e40db853f18a249444df82910cc230da928c6df05b61bb416b828f0cf5493e9268c3305b60b5c11c828f186d493616c82db045a08ac925c51d249300540db524785b60b7402781c8a48b16e42ef524385a21a344165241948a2b0c15d8aaaa47f0fec22646098c1a182235fc68d0d7d475604c91d4a417067404b920b09f148f609b86a709490276389867c8137026c04e8022a4771c4c9195199a3320bb291cc11d0d1a0a8a91bc64f04dd48d637c84af09ed48ce0d28504a3db06748f64257833a13e2086c63f021a095a918d02d0046088c135522f8b6e177a916c4b7096a2d5a915c199023e12c48c9d19309e948865188a0108b6288a90cd219143a1174502521fa43e4882914c14d029e385a8c1c5732305489e2db882ca44b045c2265223895e263a8b8c68b22e148864fe84591409487e2318457144d4876093815a81b7037c06d8190a43715d41a9521988c6117c4fd521785b204ac0c8521582560aba1cac12d072a129a8d0c0a12341478601d8102a32f067c8cb458f8a760c243e587c91066420431385110bea) (ReplayFast.packedGroup 6 0x14cc01783110f8a1f4403c817d030a05742278047071a16642cb85130a220e24971871f05f613a4273833f075612140a38327165e01141bb8b7e828f107c299802f06221f1418f81470e3912168678c22828f042c20f8533005e0c443e5881710662dcc27484db09ce306c18290c31806032c0a386371a5d051e21b87ff0ff61d4c417814709de130a023d2e3083e14cc01783110f9620cc3e2871f05f62dcc27484db09ce120c2428c1b060a430c60181b10bf6351432a865b0eda165c1c088310ffa29dc2198437067e011c1924a7789ca13a42758b3f096229da971c4e909d6151c2a28bfb229230526a2c5fb1a5f189c35d8c0c96a3308c609841f062e1b7427286eb09ce307c33c865f16a22d3a006c3170dba1394375800d183e19e432f841525c62d465aa84b1150100362998b51183617e420683691a5e30542a2800c9a5f13a427583310a8600360068593185d2d4627484e722120ffc28e801517590fbe1f783a51a5e2d4468392bd0dba1bac33c8d450dca1b7427284e7082a2d3c5aa84af0d822d6a6a2c4e71a7e10346a24b5187de0e9469792bd1a0e0c5c37286dd09ce197c69f840d09061b045a88d56a4db198432f8cb49a5f0c5c976926d0cbe443c69752ed8dba1bac6838678a4db4af4695840d062e49b46838d2ea4db4af4695926d16560d3c1a18b9f145a3442936c4e906ae49b46884c4789d213ac2a38545188e452468852eb86ee45f2969c4e909d64b4a4a7c097033a1cbe8e080b2801b120c17d894f0fce1cbc3fb8767001a0fda974c4e909d6151c2a292e79886452467752e5a57a33e2971c4e7169d312e27484eb1896452468b52df809e01ba6a2c483169d2d2606a823088fb1394274833b08f90fbe1f78025005e009c680890d974e15046a243efa57a350c2fc831725c214cc699807905f61b7427486eb09ce0e946b085931a0e19e46a684090cbe2d245a7890d07de10a43b592df001d4b8627484eb0a8e1514627cc4f2292346a96fcd1b007e13a427591490666313c1b08043174d4b6e27284e906ee11da96cc33b08ed433e61785310b26253c3e8883b20c240fe35e8c0c9acf49748fd884c9aa3217c4174d4586da411a69bc5f91aba41b2683c4e509d2341a690c4e909ce0ffc884801b0a46433a683c36908ed32768988668984f01448674b518d6e2d425f8c03b175b0da48234a2d89d213ac516472b8e561f2a516c05106b60cca510c527080922be81f87ce90e713942738a8316a212c45ab44078d56136218bc8731aa213942748477080e34dc18b835d1a41101e1cf8a20862f101c18b8d45145a341c5f884e509d221cc6a884770676359c03c802f05fa14e42c9830d0f8a1f343e8912d071a0c741f283ed115e1d9a516c3a314410c5e5f884e72212149c27584e907fe007c1cd8d3705f6148c00d90cf1a424af46138401193a08f40d880bd0a3a13945108a2d0d56136409d88731aa200b403c80ed0eaa1d6438e87cb008a41bc5d683171a0d21ce22786dd0dd64b6c33c8c2710e64af46a24a2d944228b46138d67073e0e8c69b8bf11a0e00b429c842506221f248409060945b101c27392bd1a8a4b7c51683e5143d21ce20384e509d2139c23c8d5110e64b6296fc6e50dba1b0a96ed15106214b6e20386dd09ca1bac6a88679083a4b6650e845914314b5627284e725a94b5e27484e7256d4b4627484e709d60cc4199852100320e6a916c0f31abb45343174a218dca1b743628d5d09ca28846ae84e509ce4b424c3c987245a28ac25e8a2ca45b12c491652d5942e28642588984a5a328ac51684b9142d28865108a3309662862510c4af095a287a0f8c09903e1101e96884071aba139427484e7144212b45114407a5a2139427484ab0746341c2128c27257a35142038d5108ee0f4427484e5144613ac5058a250b6e0f4c963892ea5a70d9495952d189d22852967c199259b4b1427b480390061f1a965c7050b6e066c964d18f05d94b1e381916d258b45fc2f047258e821c92173c70505cd463e8c787bca58700cc83b52c189d2139c2f985f917c2035c20252bf90721f3418652bd89d2139c95c52bb81aa43ca95cc0d707fd327e2fd80c3061e1f143e787cb0f1e1d7464f52b7860a430a95acbd922922efa959c051066529ee2578a7aa5631a9c09b82aea4470b0415d89d8970b14e45c251a780b6469a4c3c98724462622957c7110d01434e869821ea0bf14cc82f52ad90b218ba955c6770b154aa62a990b0929f01e44a752a78f4a0a8a952c21f206a290a300c6010c0a0a8a951c55106694a863ac8742a527148c0e752858cbe15e2939c079010d491e23f864508ed44b603c912ca44b15141a38045064944b62c9838a96e309145b8814910b21d6c83650b184b2073a857c69d0d8541e612c822ea07f1d740794d59867a0c3268ec6e10db21b0a681c651244933ae03c8593207e0e2a672c1330551328e8ba8310993f20cc64bc21f0f86320615d862e96f3495c5bc4c7d8016087a63cc5950b592bd657a8af70962297a639c833107d31a63c787aa98af0ddc0384bfd8e3a1d525f6c40f06212f76840904a976b49345f98c0117fa314c5e88bb5046a2f745e58b7117da2162619c2492499300616c82db049a48225fec53b17a12fb63e6906e9727148c28e858a970b0c4484185a896e3104c2fc907895df))) (q (q (ReplayFast.packedGroup 6 0x212c8dc80b28b97172c29648658e0e21921d8c0970b6e0ec2613c1a90e3214125fdc5d707c12fde384867897ab068c8514bc38b6e4b1a431c45110c647bc2794bb38332054a10ec5fb04392eb619f91629737052466e4b818dfe48aa5b9c7c50619237646e841316e6109427284e909ce310c67c841d07fe442467e80150036148c28e8bf7036d2dce0c584e90dd6139c2128c4319f20c1486183ff221209ac00d929291bb0e8c6838423083a35322cbc6c309b1057629985610a2605742cb8425184d165e289841d1735143e2a0803d175905762cb85610a1e144c072817d030a0e8c0ae92d51a35143e2cb856117f62e04613834d186a2fec5c0834d0ac2144c01486dd09ca13a437584790ca619ec2878235049245542fd8bd48a1f2dcc8aa88dd0a1d2dce1228bb28b2f34845e18bfb1702158428980290b2e2dcc5b88bb29873150401e90368b2f13a42758596984f13a427592e698330d5c1f04bfb973e31145f6c0b922352e7e1b08b508a1f13a427385f90bf62f0c8618bd48a0f15842a185470a8a141c5c08c270a26151c2a285071702143c11a8543232a1474121823d173e2fec5ea45078ac2141c2278bed0ace306261ac37d13f5306636e86eb0cf228725fdcc45145b0964117801b2161141e2b085130a8a151c6258d0725d20d3401585070a1a109418787c9210215942d48a2c97ab13a42758bd497ef073c14484788a1f151428792e90a8e2fdc5cdcd071895143e5cd8425173600c42874569806a4b7a287c5070a1e15a42b3915497ef197c22786eb0ac21b7433c8a1d17db158420e851297ab323c8a48c34978713a42758c492292344a5cdc5610a252e0627484eb173645245c04bbf81ca144a5dcc6dd09ca13a4375867b08f12ece66684e909d6452461e4b9f89d213ac656914918712dce27484eb25692d4627484eb25652bd62a29072905f0d0c19f8cfc8a2700145dc83170a262f642a28bf70a622fdc5a892c1257a2f8417e91031785144e5fb831709d613a48a48bbf0a624af45f082fd00724b044178af510a62d4431386530cbe144a5a8c6b9179d2bd62a3847d178520be207840917aa2f9c2a090368a27443c5f3447d835e14c493f414781aa0934118851d036d011e0a7808a800b001418b851308fa20bc5ff85310742304c0178147008e0c32417c3170a2611f40028bff184620bc2ca8531005e051c57a4b2f8d6e10545ad4af5a07e21d241ec4b7097a2d3223ec513000a0e7c23e40478b2a01dc017804688fb0e7418b853108fa20f463a8c6505ee4af4636840b21de1f2c41985f915df1adc313483d873a0c5c95e8595035e14c441e82f714ee4b846a1840f0bf243ec877483d8b2a06bc2988cf925d220f4680447d873a0c5c2988aef257a11f46328cf925d234040d78595107b0bf435b85f920e511f63298531005e11f418687cf0f921d1c840883d18ea198462d824f09ce13ac4338591073601d400f808b027643ca41ec02f257a194c53b8d4308fa17e441e4aef862e197c6388cfd1a9a29de17b841f149e420c877483d8b2a06bc29882f7061a1f143e4876d2102158c2d44513862e14cc0028c2f0a2600bc53b4513862e0014617883d0a260c3453bcd0d0742358463d86e50dba13940be818509ce439c360824d055e33a40b08ca1053a1aec57a4513985e4af46a487cb1066144c1d085411ac2439c8638235198217e42068aee8a2730bc68687c5257a352417e8c7b035e20f451684e709d617e4207876d0b220e6c00f8513046a093c8aa86611981144e3e787470072144a516c4e909d6151c2a28596907b0cec9688d27068e0d0c5d992db1aad20be1ce8c12828f051c19f8c148cab1f3c3a392808a2720f492e43ef856e320218fc31f0621011e27284e7105d003605c80332222040a003c34d106d001602383170a2614c495e80051a56311c32a4005801a011c289859300f24af41d18007000a0c5c29884e509ce0fbc417c7cf0f921d1c840808b0b5a1ffe09d8406800f0c5c2988cf325d233e417d85f9198e001c632465585fa334463585f9000f1ae48814005804a00bc013800519e619545cf4005805e144c2c98007000a0c5c29892bd07464ba467c85f920e61ae466346558a820bfc95e86ef0dca063c36e84e5030a1bac2738a2d036e093436186110102168426c852d01f247a42af45138a26195401790e71a1919563ff8bb30caa34ec289807905f620bc3e287cf0e8e00e453b81050276022a53bc0bd01aa1c740d88ca0905f144c95e8039036e439c29783ef1a191ffe0198513250e4b0a289c24f0a25195627484eb008a010c2cbcd2722923152289c6dd0dd619ec66084ef83161b740be86eb049a428c135885687df0c5c36e84e509d21bac1f7830d25b219e21f7c4ef061a11f41f744ef86920c32242c19f0e0e0bb484d914287df33f45f68d3e808f003460c80470746304c01783170a6a0cfc1868c2f00f21f2484084e509ce0fbc09d84d90d5641821f7cc13005e0c5c29a833f07570c3418fc7cf0e8e022a023c00d008e003460c8c15062e13940be818509ce14d40178147061a30bc18f86ab02b6136218fc7c9210214d4830414789d213ac19d834d066601445bf40478746304a006c31709d205f40c284eb07de308c60c815d001a2d440238c1522924b4c5fd81d716fd011e6118c13083e) (ReplayFast.packedGroup 6 0x126c09c4e55882639528a9c53b006210948a98630a7270a1451845578aae072a9c8ca1b271f1144512538d8b3643dc41251818e0646042ef538b844244d29c4c3a306f94e1e2a693858a7e1622790c5930b2a3cb26c8cdad03aa36426b5cd7703aa35aa6cfcf211c0e07546cf4f2183b2074c79053619b9a3c240eb8fb8a65714fc9024f039e06075c7c85329a6564ca28cdd36123354e0e6b6834d1c7d4e066b9833f1aed2d662bb857516b14dfe2bb857514694d868c693609dcb107420a84091dc94df60d382f2a19301248644ead9d52103c756537b818a10448925379881e427285bc557216d4dde015909ca6eb10942098f98a6e7133409c5371a6e2360c2078d86a6e310942098de0a6df17e431752cd8e064b32783cf071f62075c6e353558db61ba433e501fa03e40042048ffaa03f1064207901ea68300c4212909ca3bf183c9a0445b8b2a01dc8ef808688ab116c22a532da6aa4cb28cec7032589463e382918f23394db63f791d4a6bb4d744fa532da65a27c2377c6f10dde4dae06d83fea6d315c42f05337a66e22fa9b3cee5081e3b329b2d219140228642308a30a6c71c141764adb8c6e2b6a9aed35d13e14d8638285dea2ff45fc2ee51d3a3a642429afc3411cbd4d7622f89eaa3871c0c8e1535b833e1c1c27c909b232d4d668c6919aa6434c8450c53578c6e10ca9aad32d032e26229a9d353056a0b0452d535395ee0acc54647a98d16047c25b848a854b483c3d482a4a2e30abc8b8916aa6a324f44b1534f8fe245ba9a6c45b16bd4d2e4b182c312914d268438d02927b24f449f82bb12994d1e890852ca68b0cac2264a6d856e0ae4536534385862bda49ec2b5058224f2533c4af14cd2ac60cf84f888b345ac558408d8dfe18dc22c808ca6830384201531d84424c7415652d980924b6293cd279126d4cfe99f82bf058224ea99fc943057a252a99ec2b914ad4cee0bb826ca67303e40ad5337915209ec45053359f463ec419f8f9aa6670adc56f46bf897a1afa672c22119c91f7e3ef8352a66329a457282bb16394cbe15a8a5696371bfc3808b1aa65b067c0cc897ea6574cac1a4834f1b9d4cae7e2834b1bb54ca67ef8fc1069a375a22ac9fb13fa1154502445b88b628742298a268aab15541984f559d4e08f47aa522194da12c458c521fa43e488297fd30725fd297e15882bd057e297a56dc63915b54c9e15e82bf15214c96809834120054c8e0088013014d3fa68bf8fe8a643116450a531f931203ac4dd531d82fe09aa98dc117260a09ba98cc1bb02194c5e3f887bea62b15342c4531387b611ea988c5230a4e1752634cc6905914c3e135826902260732986c35d08994c2e11082aca40b15342c345cfa0520aec08e92048b97173c2e54ed59d963b541a08d88a61313641d25307860a0c042225305860a183c2965303844a09aa980c693024a122a97fd02f08954bf60968402811309f404452fb837639e2970c44b25c2111259acb35165a188c56152f98c3a187c4da52f78c4a26fa8b7c37f23a91afe8b786bea5eb13ec33c44a7825a133c25347258e4a022a3d3c74d0f4d4bce37f84f8a5e3007c00d80a6a5df088483f52ed822e09ba974c28b0cf51e86169863f0f420432973c6f9097213d2971c4bd0582450a970c11108054466383911905d14b7e38184f89fd31c0c2784b5f9fd22d7a08cd05b02314b6e06e8190a5b3152c19452d5826e04bc20152d1822e09b280bc01b00d5203670390070682405a3dcc80d0f7140468088e011be60cf46f45011a0223fbc1a29000a0230d041a59010a5870d2c7e352c18cee163295ac6e30db61b0a3b0c6f90ec1116e22d846114294a5e7dc8dcd069a3e82949d08704dd4a3626686c0a4ff49fc51a528780b6073293fca2f08be286a5afcdff16be378a19bc05908820cda91fcc651d9d48e6841884ca40f067c90347df8fbe13e2915c347069a3fba8a1d14321360ba2903c70723a60ba234ac6951055327606d8404811b327427c40898c7219a2000c08d000202228f4c36700a24a8a8dcc37900e135466a8866897fb2ff407a51b78342056a8c3c5fb0186087a8b8c0dd045d458e07a800b01154556061821c9a6f104c69b511f85f64a5a43ac53910e934ee3248d3a90c712b4431510f80ee011a577c53715dd35660178d5896e314dc5b85103895e45c2877c5b92519351638291b68ff311643fc476185721d82625c4191a8930f60cc8c4a8b8b171461e4bad8a6a2eb2867c02f06212e6629c906095d72e6457550c3833a447a84fc4b5230d21ae26e886aa07f0b5484f4291849e0a4281bc649247d40a615d9238872b133c1ca42eb832e0baa265c1a50995355e17b90ee90c30bdc4304825835e2092174c70705d1001e29a80069a9301dc2ca81e49a8b14ec1a5830e9a7714ac8178023065e112a697c05106ca43f2695c651240d34862a6854f0de5344e20d89b49a0f149428f8584894b1a7c2524cd180b20cca252c12d07f2133c2524cc18b3a0e6a650c4cf080532062aa833498f701540c84c71925211744964c6d88ba2822635ca33140e117450f4c65883e10947784c5b8512072a148d0c70a7e0a4262ac6090461312e25884f4916722cc2964c49832e066c48e47f5902a1fd2623c97f13d603ac4d74c4585620acc5254c3da05228c261ac5b7012e1efc3de874d0fe2)) (q (ReplayFast.packedGroup 6 0x4e6450f86f7033a45b46a6d1c903fa26726a1ca17143a342414589cb278a26d49cc8a1f034607f487c899d02c2058c4ee81bb024e482415c8211020649d47804d09942e2874680c71517a9330e8bf916c942f4e6450f8a1721b207f466189cb050e4be250bccdd143206740d1820714364e6450f86f503fa26742b985b923924b1c91a84ab23c6285a67ac71528013376102892c998726741028207125a1e0c50d4cb989ae058a653ca170d361b1a64cc2852121321e0dd80950b7221748df80b298eb24b44e587831339318614392d0843717ec14e821a989f0a2c3238680986716e4607c703258a095a5e8c49107f92dd69ba8eac96a314842938231261d2b3e8ef8d02823304640c84a9ba3f6000254cc65f213928ee14289f28c07148428d858685c741ac81542e19a564a1c96842cd85b6043c96d82918c8e09aa11bc22304cd08668f2815a83db2a6c6438a3b16ea074416c82cd05b60b5c1488ca704aa2f445a88cc31a1231845678237201e0b8417181ed03d61df43c982190436032c06386030bfe4302148ca9b190e0a4460780c324a608d42fd8a9b190e2d446848c61254a2f4251dca99147630cc6434a3b9532330c1488c0f05b205ec0c182dd16a228ec5e84a9995322a6c6438b51a53a330a54dcbb51a122d446614a99994e0b6416d82dd05ae2a6413c8a9a98470ecc8f44ba7805a05240454b9b8e8e210c8254b5185b20b6c61f8c0119ea2dc46074a3b82b6052451d48dd833624ca316c8dd1a022e6c18b862d281a2d445d3462d8c5a23746a18d0097d706bc03b871c8c5b23746808b9b062e14d42898031061a2e6c289862d048a3372316d40b0f9620cc5cd8513062e2374680853509ca13a4316905f0ca611e46a64b9b91ba34045cd918b174e00aca068c4f0a7e0bdc63a8beb1ac206bc03b8539106e1f1438e8c99218a308a5cdc8dd1a02350c9d6823509ca13a45f58b9b1846093c65c853b2816433c3e588330c5a194c3318d4d28230dd423a4b9b9a8608d464c906f0f9e1d745cd80f4a75b2374680802f17d5237601e88dd062e43261b593ac921b00f49d648dd807a23744864d33a54203ca68dc1ad219123765f585610a2600b41ce8d3305f6358487385610a263264283823503ae23740798c75281611f43aa4b5186760cfc5a88d1a9a8710942078d431845503e8fe8836989f13a42758043008a313a820c03b2081503619d84e909d60d341a083172806346a6a1d2bd1a85326606280c31931502e2fd85f91933326496b8d4287ef17e41fb5409884a103c74e509b84ae426c9b151ff896a47faa03c645088950160d08160a32706648c954038aa20cc2098c135026150061458bd4a7ff0a1c86c53fd826e1a9c15653fb82ae03fa098c13100454fe6019904c908b04dc42246a38d3e1a8c29653f78076411a8bac53b22e941260099048a7eb153c324852ca7e707fc9435269883e352a5efc02f27be1f841864bb797be2edc5eb8b7b0a462f941b29268a7e3093482a5347870e4d1c9f253ef8e224fb6322867886b701441ad806ea7d7006c07f53e9a4a2351a9efc4e309be4f7a5dbcbdf176e2f5c9288be4a7cf107c9f2c4df09ba4f928bac40f061e45d41f9c4df09c217e41f947f5806a01ba260c4df09c217e420684c10fea0fca260c4df09ba1adc20684c0a7c7137c270840f0bf24f8c42653e58d6e13029f1d17507e54f8640387d6870f138c26f8593070d49ae27184e124d54f7e03c8388a7bb052c26153db87124d1e3e8881286270bfc189934680f7414c03d81e702421c729ecc593071947c696f91f1087103de04c80f6a363465428c91b0a71b06bc9c65119833e44629ebc035009e01b27a1c2db0c8e1bca2bfc05b27ad15ee2bf857b0a593cee322867a9b4b3cec7a183471b494f5e2ae8334a7ab019449053d38c9a112a9e8c5210a36162a59ac60904592b0659a92f71582187c59552f78c3a4bda303c60b0c0e1bca9e7c6490de6182c22653cd8aa6073a8d4c19b235145e607c80fb228d32d604c9178996332d46588190a79717040dd885ca3a71c1c8e953c98e0a474e0cf91d2a78f190c320852ca78b1c541468bd4a333066c8cc4fa99f52103c7cd53c384e212ac43253c1a4e60dec8965199a33202ca9dec57d27794efe370847117ed095e3818256a77b160485253bb8e121b023c1c5730dfa02548508783207d4ee61b08aeca76f1b4c2f053b58c8a112a263c42320de4e5c26353b38b7202548bb53b18a7a411a9d7c3310aaa156437953ad8a82411a8e6d1cd04dd4eae02a8332a75316e49b453a785720afc57153698dfa4da207bc5c123aa03dc0f94bf989c60b542e08bf903e54e968cc80b0a33716dc8cd53a38ae64b2a9d0c179030246dc99c80fb01354a4e08b8d2b20d64a1c949539f8afe15ec85240f78fe21e2a078c0f7000603c2967c703259d4d4e13c89d095c3298c57082bb16194cc69a99330a73b1c0c37c8b20a73715d42ee4d598a7235625b8c02d16e11fe625687f896371bf458d52bb849a4aea981c64b260546ee2e091ba989700ac62552d18ca24b42943c55d250d40de0889036872b1a8c1ca539989ae1b228ced19d25bd32061da8c80a7230a1450e46558caa0c322e2c5c52642287298dd31b20d51dd63ba81e096a74e445a94b11962229942588b0ea72f20543e4539580fe) (ReplayFast.packedGroup 6 0x14a42928301060a18dc31c943f116523ee0ce91368113022447d886f11bd022623085772142022447347178e2e2f52a0dc303060a506a89ec2bb22792386180830511c2340c47f541d840a22a2091c12322e5502e1808305119e340c46b5307855245ac0ba86d721452446a1784619162118422789112816513a230c44f06020c14488844702ee118498386d90a0a22da929c7130a09489e13a9318922314ac28f85290a4a22cca0e944491971064929446188c2510c230844f281613b4295851f0a521494a2288b288c322dca0e844f08c2502ca2444619162118448892271195118623083cf1155510638285e0a1331c0c2db9098a83b0f3ca2352278602113c98386e906060c142238187077605fc37084a928820b4c319940b28a2512ca269226a13320c44119098a44f22dc45f88b5115a507446088ab0dfe1a2c1e89099117a489c40d544b879e512c458545189a2113ca0588b72887510c45f544f88be22faa26c44f281622dc23188bea897113ca0588bf08c222aaa24c52b0a3e14a429288b29197134c46554479162114c45548d5a0422352a22c8b108a222daa21c45f116151061808305287f340c450543d8c8e19f2a1dc197023e054aa1cc1850de550de3238268a06b0a7410f903521d92ace7e6833f1fbd297e5598a5ea86b0f3c26c54338bae0e9c1f0542fa85e50c605c9426a85f4454a13d4270a3e0bfc2928301285e1fa45af4a17844209a413386e1142d50bea1388aaa85b14e42d49083106d50ae37086d70cf950a6384867ca84f0f3ca1354138a3e005ca0981b6a84f0c0417f837d0bde22f445b8703284e2ac412b88a9040a2202a13c70306020bfc1be85611042212c2f085b7077a22b2a12c6e10d85508e0ce80b0a063067481884f6a0d341a424551ef897a066437c8451213e47bc27a524788ee491c226542184c2073aa0fc19d2301507627188aca83722d442288a2a83305d485154178a3e005c0db52c588e6309a809d2c509e1402e17f8301060a404c7f6840b2015246e0fe88a89233505c48c87031235505e37e86ff122d50560d182f2a8270a3486c51c38b6e470a31ed20f0ec218f2a06c4712817191498343e782160f9c21b54018c8a11bc98353cb86060c1434d84cd094140862e98301060602941dd4ef186020c14778833f2012104476b4ef1a042104477853b7a03a103c7fe53ad85fe0c048018de51fd70d1c7f546cb814a1b2a9bac221052142de145864705b609ac134818b022642dc37953498c160ff2559c2c102f5297e0bd8a5f15654c8614289f689331bcc24c8c929f5b3ac47cf84111f594c6e03f839aa61f0cb4979c6512635440e15c9102a5db262c07589bca5b7123c26c52a7825a1aa2904c11124114a7637486db0d01313e38a8c4ea4eb27dc15c89d8a3ef47dc20e84191d692ba61618ae8a15f1c3c857525388123e6291ac4151d99486e21284191ddd47f66ab802f23f948263228448a3f710747674eed884a3bb28ebc03106190fee180832d02220fea8dfc5fb043d0fee22483fb0a5945fe0f4928693d708444f54c7d853a31f40f3515fa10e41fa84cc199096213da81dd2df103e1f7490d4ead833a4bca6b0d15f01e1354e32892ec9a9b123c8ef4d3d808a0bf438f871d07e24952171c2e322913426022854505fa009c29881af00ee165441487670fa61cb41f3925499af14fc8634ca7876615fa649c607080531be2f7858c983b0ecc19a4be3891e100a56ec4251f85295625d8864948316b481d90ec947f047415d815484ab4d2483f417b9482297c5368a54819b05ec06690e703d905ee0bd8c6f192505ee0e881890dce063436f817b03060b6c37682d719ae28fc1278cb10cfa09546a986c30d722b741428ad6947f307466b817b03062f8c0ad814919ae074437386df05b60b746a986c30d72294c0dd8a3e808f01e40234c6f8312063436f817b03060b6c37682d7049232c433e8856819b03346a94c53883e433a066cbe3019a103c69e8cd70d72314c649853918de31e481d900e819b033463741c18a7e08d40db40cd8382033469e4c878a4e100a0e0cbe318a6324c874829d19ad03366438c930bf603340e08d5717c507062ca853905ee07440d687c520a61db45f180771a920704017871c990f165429c830705ee07440d68c0118a62ed460e8d3d005e01dc6ab80c50bf21f1438e90530eda07046a44c7589d2475a5ddc609046505a62fc80c51775057e0fa81cc816b06840af40af815e05a405a4a1d8dfa1eec3de885f10964edc3344a1782fe0ab2246c4f723de1232108ca17194e286463a8a1d04222614102892d032a07f44ce90d90516272c64380651a11329e102892d042226140ca8ca721aa1c0c6a64ca798ea287438a8211130a12f46538a1e9a87074c0eb866898eb285c37e8d4303fa31d2653c4ab0962329a63ac205125a28642b986fd042226140ca899d276630cc85089fb089e4c8463a884f0ca2045c69587f121320c641d88a089a8708144968211130a06540fe899d276634261e789fa834f1c540d390a299bb3cec33f83d108ed08461088a17840e286a108ca17143a342414589cb278a26d49cc8a1f0346350c5048cdd040a24b40fe90f9133a05844ee93cb02361a3415c8211254e1e1266ec4ab09a628646b08cdc9a87350c25584d3143235841e1892c9ac3)))) (q (q (q (ReplayFast.packedGroup 6 0x11cc45b82df13d60b7c48d80210412043444f8899278a081444a921111010bd68e488d084171224a0e4209846a505a101c3471f2906fe24488a8821b0c1410488bd021a06fc454820b110106fe18e81bf04060f7445b806f21221eec3ce88a100de14ac28f85290a4a22cc98c8898837f00842309115284e11cc2448892821b22f4182840b003a08240108461002e10cc08683cd111201b4a1383c70cee122444982f509f606fc3498890879b0f7c24488b6821b01bc01088df111e0f3410188f511a202642e081bb03e61e1c856879d0f6e043440888f7280223e2219c8a90866082c44744339152246c00e8525039e008423082ff002e0c04105888900da2214a1383c7037619dc6cb8d9d067e3652182c4330152102c00e82090042118428f801700da509c18288df11ce0f1c10084d5119e025403784892332239437d84fb0d9223a2182c30511551356454828d036d0c162308017003a02a403694270816008428f8301060a135433b82f5037e37ac0db824f1ae637446f98b711b090bd628f82ff002e0c146f081b7049e35c46e78de916e2360a0dfc40b003a082429281cf067e36740d681bf1c0e0c146fd840f0bf20c0c6fa853b05ea164c3b687c5219e35da26ac40b002e0074054806d0a4a01bc28f82ff060237046e1833f0fd2372a244c06f08c2474a205c40b08670f4445e440b87960f6445e43cb879622aa104c0210412147c00b8289036d082645e8209222a0f4445583c70797019444043c780de0bfc1808dc11b860cfc2f78dca8717370c19f8dca82d70d041a68fa480df1184a17816b07160cec180830504f22284681847707aa0f1c230942f11620e2c19d8017003a01bc28f82ff0a4a0c142c488bd0aea13ec6f38dfb0816380a1e3c461285e22c429485250a3e14ac180830502d609e44508d0311660e2c19d81d900ca22041e588ad063608242c484fb201505ae31988a900420814a09816a871700841c588ab08e624421c5c38b11560f440b5c461116e220445e8257033a1c0c41091c91096226481088ad02d616dc901438b84e200841e388a104f20e2a1e3c3c707ba22aa1e3c43311560084323827108c20f1c45b84d504fe080c2c1889f228a08fc50b88b11182122445144d588c222dc45688bd0e0e067c2db92df10362084856884b0bc2075465a81ff113110ce138843289130ad488e443380420e2e0d388a8863b5034010423f8e1219ea0b8c177214505ae04b872e82a30d347a4410987ae11da044c64704d901ae37c84f4804308fc1e981090042135c2b8402182124f2c03580210112241c46184b11211022604484ad09762312044c8c7096a244a010c109279601ac45f8021011222dc23086ff10d644bc0ce8882811301ac45f8461120e230c5c08908804322c4010815101120f94a0d402182e214ac010851f0a52149400b8301060a05aa0b8c0891145054604488a30a56008428f85290a4a005c180830502a205ae45980ff1a0622c40b582971142007417f8525060a0b7c48d81cf25f622620b5c1090d3a0bfc1828b75266e1c3c361415180d622dc45f86ff02a2022408493cb08c2207c3fd88bf0c6e10dc43d890702e205bc21984e110361fb411f86ab05ea0f441de8915120216dc8d5831d105a166430a86210d2905460a8842700420bfc00b830502d603fc8a0416b80d611e20a8c81b1016118440f87fb117e18dc21b816b09161a3c24485990866217c11f833b02121aac17a82ff060a21dc46181511fea0f441ba890b1ff23fec2a2856a82a321dc45f86ff0c6e0424355846105ea14ec18487c50f961f443b688330a8a0c743178669071601e40a8423f847e01ac23f8461286108fe0358461003a005c23f823e80d704240448021003a005c45888a3283613541eb84d107aa03fc44a83cf1a0e12d403588ab1de24eb226ac69d0e1a135436247538b6e4da2349c301060a107c20790088c6b3f0c2078fd68c67081c4544089811204264608109116109ee27d83a48213187445f4089a796022416888b50d2604241ea83cf04f515c617f8303074909ee26f88bf117a44dc45586fd0b6e15c482c410981120efc45640899bde22fc2308301060a2464084890b122e24543fc84ad121e340c473863309e2207c40d88210f3a217c856884b04f6246c46c85c112060ef4044427b88c209ec8a182b327322322319c301060a1fe44878d0311ce18e434984dd095a0b442308632821322d445b8919117e11840848881078618d42db85b911fa234c3fc84ad1236238413d84848c6b22c448c88bf095a15cc23090128c6720b440d84f08213049434984df05a222fc230819d04ae206c084863710c618ca084c46104ae206c26f88bf06020c1408489051a06238c31c8633905a16dc2dc88d511f9042623082571036202c0ce84df0d5612b4246848b07d2042443c86330c7220b42db85b911fe408446b463388c2095c410884b10360bd4a22882d0bbe4b1c31a85930ad715ac839410988c2095c413881b033a0c041829443288a20b4319844d02121d4c04a8097281551162db85b928172384810940aa887118412b881b033a18e441685b91132246c13d909aa87f18ec92a4def88c20f4423f942e987b37946f7833f1c052e0637f8c3c847f01aca1341518dfe30f440e90a9033212c408f8b81047e054289bc52b0a3e) (ReplayFast.packedGroup 6 0x1394275845706362ce2372c54b0ed9165e4f58a1f056a2772156c51d0b0d063e20e841908124b94609418b88a227f20c2c53b15dd05f627284e90316234c2cb817d0a0e1b9436e84e509d2061437584e70cfa26fc2e289b5137226ec4db8a5f0ff234fc4d692d70559062e0be85970a0e1b7437583170cf62ee493689be82fb165c0be818b031e13a427284790b8a307c2738251256e34fc20984efa72227aa0c7c18b02fa165c277418b8dd6165c36e867b0cfa139427488d282fb165c28386dd09ca13a437584e7171205f423b84790676194c33d836f195600ac0c58c05268217cc2fc83fd195d062e28392bd049a32bc488937882fb165c0c7818b0dba1394274817d030a1bac33e85c51961297e28384e909ce26d44dc83e5136d165e52f859695630dd42c6459782fa06140ad86c10c5a1b9436e84e509ce165a542d1ad040244aa50ec2f705f233ba283cb6514be13a42738a85256e28742898245179e139c2748b6514be2a1495b8a1d0a26091466a84130bf20bf418b85330a0e08d462f81af15621db43e290e7198e355c6744ab18b2a33a2542cb81190a09146014a1d846a14fc5b281b700222a148c58a5f21ce2ac45bf824519aa2e446638bcf199a287417e80c5082614ec022830f0f8a2fac62f4b7f846a14fc5b281b700222a148c58a5f21ce2ac46068b7f1826305460d853b081e0d0418787c9210230bc29d86b918f22ffa5b2cb65046a32941228c0521d6144a5b8cb71036d2e0611d823d17012e5e36083a30c592e065b28ca5181a335c2894b65846a2d94121824121d630325b8c01103992d96121851295df08f48a74ad98186243a558cab1006200ac5bf4ab1982600a45cb4a8589d213ac2a8833894fb02e48dc49ff93fe28042578a0694f709fc4f34a6d8aa6162252fccd7177d29062839284944328841cd4a1d97220d046664a17806235824b7c03101ea259e871830a923710a439a43f7a7b2002c1fb49198bf6239a48bc62f0a22412a47fc8ff14e5245692d8c84922714d40188310921f41bc01888ae90e70a1456c483d80224faa360c6dd0dca12ac360890f122620f4439491389ca139c0df8913095a12cc546491389ce13940df8a8709722a1241ec90f09ca139c41e8a7b14f920f627284e7107924462f985f90bf64424648490f895605f40c28160921720843a594229213259c25c896e920f19e42e249058bf217ec67c92d71915240e22f912e9203134c91d48ffa65e29821e6d22312fa0ad44bf4171850e0f3498e826b0dae05c247ec013217923e64ce845f134d23de018830a91eb17ec29b86b90b2a18bc42990530f1e31f20b4c24302d123a6062841107e9239e29d841f0d6e1cac42648d191a2044422348e58c8a19f2471c7030bc1238663c903d24cd237e19e8e5e91bb16e401040b5899e04b405a48db80b231ea46cc5810afa14b246bc1370d4e4c2a46ac1370d4e48f420082ac91a70dd423b48d1888a34ac324822e919f4a6419248cd8aa6154402e802291931a6c361425584aa15fc968406b8d1612bc416881b00d5231e37486db0cf51a8e01d91d8802f005c35148c5802e4fd2098c0170261086600b82189187005c8f248c1802e4e8245fc017277922f600b939e916f005c9e348b5802e45e2459c017237915ee00b857a8b97005c2e5409b802e026a458c0172461174600b85d08b87005c2e148ad802e4432455c01721a122a600b90a49147005c81648a1802e40ba011c017004514b600b852c913f182c2488404820f041c35b87430e8e20cc421862f0a22219a44cca4f18e62bba44ac3630b11224e2b98a1c912314e4438488f830650e235fc1990d7d0f7614283dc8413105410448898b725102443c2df14bd221638a90b6843708ec10d4883833e426a440c097235121ee144937490f31c1c55848778c162f42435c53b18a520460cf88dc846f043c11b47e98e0e4e723d0c017228d1afe37c86be8f3b13843d046cf835e447a362c2b114d91a5609393388d2714e42d3468f83361d243a590ad0f7a217436782ec8c87066486a46338d36435a2e6c12d099e50122ccc59b148115c6017925c8ad7068c8f1455f8ae61782295c097233114a60cf91808a4b066c9b1451f9aa611ea26ac2850ae6008225ac18703f512260cd919a88c309a413386d902e110ce2f78586881717340fd43df88ba4f221eec573078d0f3637086d928320ab21e5c43b234d0f1e0cf831d8b6e0082182c6e90db619e2181c6430abd0c0625e886485ff075c73c42f58a96346a105c02b10e9082620c84091fed06fe25a84bf09762d92086c2bb157d01be0cc8197032a2572036c06d057e0af4541406d95960b0452340218e0a4b2200ec01d1b9e0d1c7e2401d86820cfc6ed4017802e0f5c00e4017802e22da00ec10d003a1c140df806f00424084036888f11ea025c1e5919880db00848108881021a0074382806f03364d8c61a88ac8043007416f91eb0219007645480170042505c14690d9116d005e0df84ed021a1c0c2eb806f0042118400e851f05fe149400b83010606082c244891b11521c542c4806d04120a3485183e10796064c1d38dcd1ada37146e08dc31b964b7c01793c1067e0bd2104c4891236082c0df8209021a118446d8887119a15d461941bf863a0c140df431d88c250bc0108473116d0c16230942f0042)) (q (ReplayFast.packedGroup 6 0x9fc14289bea0c7075c65a505b81f203ec011503da07a376c0e98f12a07b07640ea8d92a06f10942098fbea05f06e40e5862d83a218b2816cd53250e340a810c9e7050a2812809cfc52017373c0eb8f0aa0133c140eb8dc0826b148c09a8497004604bc86f4ff982fe02044514119918604627fbc401228104d609a81330d512fe604c8bf894df12f45374fcd8a6a4afc2bc4fc9a0ea13627a4c4e701fd3d0e0dd8cb4915722ac9e9852c9e1b3c3413f828313e93c3678689be96ab2d545894037806e0d6a786c285135d3be616c8190950f12b45434ef189da11e276cc1d71df105a6014816885eb0be417a4ed7a72627c26fac7110cf21bb4388867927de37d272fcfc71d8606147b24e159f8e37741a68fe69bf73c546ee81d71fcd37d637087fe9be7354c2bf8d2a9bdf0f344c74deb80ba230a385c70b0d8536b6325826a9b4f108c6f24da58c9609ba487c425121d34ee2d0852c87f734ec1fd90369b2f1a9435088d89b2b44cc91b46698dfa19a26c6c6ff0dea2daa6c2d141042135de2a893d283131bb40c4844a9ae71b846b94a67897a299a6b9c5a10c95358630391009abb4bb450d4d3fa2be41aa52fc71514bd34ce00f80a69a4f2dfc0e441cf80a6073a68bcd1727020d349af4d218e121f1a68dc62d039d345e7288e5b068e35c2688c26109c923460b288d09a1b10945774c7598ea193429648df8692237a683c33513d533f625684b91631242648484ad095e25aa5aaca8116aa4b8c5ad4cf99dea3b441a68d8e99e7181c677c0db220133a6708840f1c2933565aa8b5b097a2a02545ca9309722a2a666c42508463ff2663ccc71d9e36341a08ed8998f331c1a6833f1b09331e6c183471d8932c676b8ecd0682362a325c64f0c9614b2657c639139932b62cf84e49957486c8004ca58cde19d427244439b7e3e141a08f8680b301642214c9d9b7e3e141a58f8c990b321433086631fbd325664a8fc506863eea64ac33d06923f3a649cd5d01e920364068c91a45637a419f8df282a3369464881511b4d324619f83411b59323e21d8332983722dc33d401d803a306c7dd4c8ba7063912642cf910cbe3e3263dcc430dc208fa62fc2f905f63f2262ac6470cf5314e2ad942098871c243614c35839e230c4518190985f1b8436b867a915b183c07088ac983f151c7864c1b9f9e0d346e84c15881a3efa609c015178d3036496892101d62472071c181030e038a602c3990101300e450844c97ff01fc0c844a1802e12825fdc02d0eb61d148b14585811209b42a7858497cf08d411747438f5e1d0a5f0c8a1088d2f669f0846497a3201c2324bcfa5022fac39e4bc78c1208ba44cc5fb11312efe24f882a9103179c98a482b8b3e0e6a24ec49d111d1a3e3478880890701e40a5802d01164a8407843f78a6e164c17d84830bf220ac28b87e50fee0fda5ddc02d1a6649ca1cbc131072e02025dcc133175b04bc0114443888647ca5cfcdd706823f325cbd36d241d1a3e13c81bb0d1d2e4695891de82e308840b8470d8e1a13442824b898ba22e063d081fa96ff015c029819091d317e44744b7787463f1a20bc41713092d9611a90e6969f4b442004b3b847a45524b3c42512ce1f0a59ac01f02052bbe9b3840d083e3b2252fc64725d1290604b85b722ed28760d1915c91b719142388680800b001446d49fd800a47d24dcc005166912660028498936f00146494119800a0462335c0050cd524160028bba859b001416648d3800a4daa455c005279d20be0028c548c0f001430347ff800a4eba3e3c0051e851bce0028d208dd700148724609800a182236ec005242d036e00280da8d830014865462d800a441a289c0052199141e00288aa89d7001483344e9800a418a273c00520b5139600286f2832300140c844db800a181c64e442b850a117c242433593e211444f64317916e19f20bec00511b60cd2001c00b0006021a0aec71308de4fb2060c0c1027a03d2002c4e702ba001419d88d3060e13ac274817d2566345c4178512800b05740be842b09ce0d841bc8d17062e136c69f84e5000a2f9a272c8d3081e14d45d687cf0f961d7441984e489b7057427392bd09b6307a273c42b06ee05f2272c8d3084a00c428386c10c5a1394273906d0ffe4dba289ca7d062d136e46992d7030a3252215d17d02f9063e017909c82bb05f453e831702ba2414215842911a60cf4289841d175a1f3c3e587c70eba20cc391818f0a260c5c22786dd0dd619e426d4915818603ca26dc8d3083a00c429a850709ca136c27384eb0cbe4d0452085f70be624545bb8b3b16aa2d3c84c8d60922b234c20e80310a0e13a427392d7080a02f407a81491229063e5f092d724ee2f1a0aec15d17b22e7c0be415d936e05f45cf831702ba234c1a48535005e063c18781d5195a1f2c4198005089e141c36e86eb0cf2197c93b89bf0492323a4dbc8d302fa1b0431684eb23d2063c5ec839f1a22349c03c8d5711a614e4017817d06f213ac27287cf0f921d1c8408087211a02a45fd491183d235243bb8d58920b13a450a818f91a60c1c0c748d3972e05f405c88d319fa05f41bb92d319de287448286c10c5a139427583e127ae0e7c2eb8c4319e634340d6854b0a6e164c3b6883b2119241e291851d0b11234e22786dd09ca13a43758907031e05f427484eb23d233bc1bc89fb142a) (ReplayFast.packedGroup 6 0x24fa561d2351585080e7cf82031b812e160178b84879317bc1e883c908fe388a6f7d083061936660c38ff89b2336440ec81d31df9282e01c93f0939b08ec1228e928f8f06544994693833a066448e468fa1061a4a1e4c44f0791114e885916b044e0abc011817f030201721e4c7c70bde0f24100868f250e44341038453269a40823e3c3c904024a1c2f785d71df237bc2f783c904021a3c886845308a91a3e388929d21e21f1c8174453879217bc1be83db84024a1a1e4cfa921ca1c442f786810c8a4a7487887c71a1a081c10083d922aa36641ed83c921fe1ffc5af8453125e267c4f689cd0d1e282a6ccc2070c8a45e46cc4fa98bde175c7d450e58bde175c95f8fa907b6081c100885720420b84872934ca57f17bc97d8e229f53388c80484191f5143961e48cd09f53388c7d49009257e4b9418487c92102422c9b04fa99f523e7c1a78dc09f530d241a58dca9197232c7d448c59aee14b446290e4a65f181c1fe5107924e0a1449b4fd59f82103c7ea4dc39b86441c6e04b9f973e3f0202dc05b116537be7cd8dc71f6634f479743cd879a37bc4fb82b313c904e600d8138a35346a44fb4cd18afe334298ec3cf0b19377e1a78ddea6330cbc02e4c0580463014296531587a61632987c55127094c2e24e81909e37106420e8ea89e0f192c1364cd1a5a20cc4668855904d9388e7838d999e36388c6cc4e1d8ba6387278dc1d503a637fa711c1d903a63c6a70ec0a503f535ae70e8d6b03b2074c71152fb87a24d92804d0091f3d04e600c813916fd4bd63258268a5db14fc89552e98056019a972c5350a723ee2971c02b006235fa96bca030ae62812969cb4f187d4b26911926ca57f3cc46d081d71ded38767228d6d03ae387295ec18103f54ade01d93b0a56750a4384942497a31f2c32f8bd0a54328c494cc27d13a14a4e1b5864e8c63114c50c462b8c62142c315528588be27aa4e2c9c5135e09e44d5526da05616ac9da523f936209d44e34283940a0a0c4d8523ba0d640ac22284470ab616aa6e1c34b067a370a886c2e103924a1c0e5811527a5315e6e486b71b992c6e2a88588846303641184b118bde19fa57cc2b705862be2543c0b918ad29a69b182ed16362da20dfcb11150e06fc5344a87837e12e45434aaf955e0ad45664ce59b2e45aa5d6cce5175a0aa2036c06d221a2ada91ad23516120b0c5304c57806a446c034804d0096315c14b82990492473491d4f79818603147bc4c57806a01a4025911b18ae29f418281fb247701c41e8820c8607191c1814b0788322c4a181c5d106052c165838573160948d615f82bd14e548c659084af162d2c76593886515f92b9657282b9163928a62288a28a45700cc0ac815713f9488e2388d2aa16711c49da43038606141a7dfc41908123efa5a5cb5721662d2a90bc7030dee2d5a708cecd1cb205347084ecd829e0524766513b82fe44ea901c131095147d6138808922a935ce3748d72a3e72b3c23c516184624c4441750d18062458206cc0d921a147ae27381029a1b1bb436f868095df34342118aeea007191c33c4fff8dda1b7c33d4fa590560e9277ccfa526692d4e7ff8b52860707141814cc1a212340a24ec49d2131037606e80d91df208b24e2c27f04ea2712656d23f18ca400a652c03521b619fa2cec59d1959321e643839a905720ac66087c6820f108c083459f8b3a167c65251e989920ffa8f2c1a122b9478e53d89b0a37b1f1c68d48ab84fe27aa2f1c5e311553e968de8f9f067a3e928dec34306923e5258fc5770aea2c7a8dcc71325e946a613c89d6a3374b842e251999cd205247754ad9884a2b628c2c4930805460e32388b0a2f345e48aa4a3b947628d2327c5210a3616220c5ca01031627ea1c8c64f0ca2192c1c88338a2f3341c9a9827908a227327ffd38f145d3bb67768ffea2c712ec25c8a7286cb01441b287f497f72fec8b151778d72116a8b1c85924b51b5e37086d70cf1172e37486e30c22172a8afc14917f50ab629182aca2ab272c4f5514f85822b7a801c4232005451e25e8a36a28b192c4595111802a44428a1cebd08463f7288ed11d0b89410e412904324cd44ee0bb815a95b308f456c4169882605a247ac23b11e9333620e8ccc92cf00c44b340c1805a030289bc7052309359e45f93be8d4300bc6b341478072051a114c6a10451363637e8d8ca11f066484749038dfe240a316c1b90c5944ce015940e9a7b1654a1645158a2a34f203dc1af00f514a62db8528a25f1bf48c1511da61e34aa88ac2fb27193ff632892929d97029c0c84b139626107491a48af806222bc1854b139ffa108c7654ad59f823cfc80088f51ed521ce4398ad504fa2c4a525d115223a0afc1608a4aa23f11740c54d959b2a162a88ecabd058629a288aca8d163a0af4566510d962a0b0c53251098c1e4b548435107868a3e52872c6070891434606e819098db0f346364229845245aa4e5c2791395304e60981b6a19b1c4433d4c6d98da2792622d0cd188a2af415b8ae4988b311415e8aaea19b29a46228a5aa197089c1544ae9857e0af4546410d821a2aa2362c6c515d142f688c88ff058242de1598af0a14b11744f5509b919204e2385c8bd0e153436686913b15dd2b0e5228ab505822b0a84cc0db136d31b61598dee93f331b44fc4c7598ea139235fc2bb0d7d110e35c8442a0cf))) (q (q (ReplayFast.packedGroup 6 0x4ad48bc8c42887f10fc677537382923972999c07900ee3d3a04dc09b26d541761e9890c94af354c91b8338948b291482e82bd14ad37862048de09443010c5105131a26219a2566d1d3159948f634e8c42a2af0ccc8ab8330a26b01e49ec4b598b2a3b6257ccb5915f12b3e567907e9f173e2c2078f849e3f1b2489a93729b37364c0ea8dbe8d4f366c70181d31e3d12a635384a89983330483f44a9a47a0e7c254509ba15e426a688c1f71a214ba663a844ca17f14ec2998537200d420e1228ed0a0bb4ccc5304229a0ba08a276cc5370b5a420c8374a21a5d200ac85f4555a34e07ec70e85548e573b646d1449b8a761caa03fc0df00fe126c51046278a66189a58fc5130b1908a6114852c960b2c7c58241078a6e041a787cfdf1bae075c78746278cbe189a5e3c811178d45a6915916889b7136c9788404a74f3d6411e8eb4a74320445e389f0a4431be427c495d92b62574257896294cf299c9104caf8c6e32ba813ce1f1c993c767008f1d03ae409a9cfcf4500ee39729cec02f1ad1234669588d0a72b14d41845393895e33f45874bc7833a249a594cb29178d4e4673a823d1e014e3e11d82451ce5387e6b781d71c3d0bfe9b882ff1ca93126624897e967f137427084e3167d4e369a193b4a707191c7aa41c7838e22c24a4c94915794d9e15a89dea6a74d4c4f8535183020aba071c1fb01c62e028c1caf101012c1e2278b0681a7034c9fd517b8512460a326c70322f50cb6326832c9b1b13b46c651398bde44e25dfc07f177d493638191c8a17b0b7c85e43fb8a3a0fea035c4df00d5233e17c88ce9827493460941358a4204d21fbc40d07ed192e2d985b50ed912d6112864b04da174425a4e7996ea39540ea8e78a68705fc0c39366a67b0a9c0a7814d1c194c2e9b881d91ca943d603b925d21ea079285dc8c302c13c466ec8f1103ae3f8a153cea71f1e052c71e427781a2113206ac0d504ee0a9c1154f559b3209aa6fcc44b080908c62e980a5046137ae5b18ded1bd6058263ac6d918e925260ce894895ef2bdc6fc417d82fa3d5285bc7a1041913a601c84e892a30364115432d865a111249ed351127a25441598942a16328dc4c582c113e525a685d914903f5020609480808aaf40ac365855689433bac209901c8263128425181c7026124264848968992b111c2e24ab3992a2acc7e05017802a147e83c852321610a4e28f82929bef191497f4db7884642da66ac015202d2db621f843d26152ca616c822a95f32ca42b98b2a827304e40e64ad3867e36da549cad302c529762078df68f5b1eb442a4a5b916a2bc24b6c1a3043125a64b6896885732be454982b914b925ce52d82b7268525b64b984b312d92a2e66a8a8b097612fc5b6490b921613c293ad275048a08f47af52759d3e08ec75e411981f6046283dc3fd228134ce83d84e91a660412920c1a509a643e2592c07323ed2b5e269816295a7040c06981608d7f1afc5844a5395a62b5c1598a5296072c945964ab5a6d620f2555c55b089929165558ab50566291235fcb030d7e2982571cab715c60adc5324ecb96fe097c765514f80da04343058aeea16f107c75a426fa57643cc068826e95e306040bc815a93cb0edc1be48ff966a040c45180d504dd223e12d825d046308c44478190910f4904443933d14e5221e16182b715e11b1647f90b7229e0a6c15d88fe82f749d415882bf13c90436086817b110e1b122abd2870392155c02983ba821b221c086817aa703072482b914aa6f328e425e898c9b1b363437c870316dd17562ea84e494af0ac452b490581b224129bac1ed019a0d2c1a48ba8a6df124c469536d85b607d412f936b82b2055c0c853699aa643948354b3580262cd22eac62d0ba91afe35f8adea6cf0204450533780ee44ca91cc9f514720b044c6460da66e48e2153c60d242908c60c882a704614d8e21d932ea6931a6c9a45361829239b2116c22b137208b406c83b926214d7e239846f06654d2e70e820ca6732e041064a3d8c0e4412104ca3d041142de85b8b0895ef107c2068de095e74e9c58a82b115e528f620a841f14792abe5578ae595ca0afc1588af6964b12bc5925337882a107c7e05335956e219456452fba0d6171296ac9ad13820ad44d74aaf955e2af295fc1b92056074422586d90bc5182e95891df0c15082610493b6a4733f7420c8fc28c1745ac154860b25a92b7656e8ebea46b15cc2ee4b898ae64282113c229044e2e228bcc69d13712d260b190f9169144e61ba92c0a217037c9ca50e5a3be4ac48434ff586ee2e465c88a86953f2a7c0dd8ad294b72a3415c8a5a98eb1b8437486ed18e9037606e822e972308140384a7f850e2a1a528ce1d20561b2a51ec40d1fe925065c88c3e8f072a0453f8a51147a1e0c4a04ff9850a26327dbc1170ca24c2c6814def9bde16a2773c2b526b5395689c8ee7081e3b3a6cdc1d503b2366a674cce9084a39527d4c963097a24fa417c5950b263cd20bec24304723a52050c005032205f40508022871748e4284420381aa20ba0b4c6610a6605a20b5c20302d60e2a749c41f0d6e1a3a1e4c3d50791370e21e849899bb370c6e38e931f3532ee00d80a701b12e1e5c381d71975307e2a28c1e879317bc1e4871119b93bf635c86bb1f6d2e365c686b9175d36262128d888d1f1a3c4264e9386823e8a711d33f2696) (ReplayFast.packedGroup 6 0x172e059874f11c5166e146820c8af306748e089488aab1074250450b805a0c343e7875d0756002c077448388fa01ec34390c0885f0dac48643f1873e1b2a1f6c0450e4249520bdc17b25a90b962138c50839f061c13581ce856f469c70e93ab0aa90a7e45092e884d3172c1dd424783624a4210bd14904d1084e089826683cb07947d5840f1f39079620f840d1f31059e7a782a8828744ac30192f4824328e413e89d6819f3e1411c8f5881933bf47c786b71f2502c61098347008a142c2cd807d0a8a138c1688691042e048406480b1019e07943bf877d0ef21f6439c88330f5e1c8c92a810b0c7620c435a865b0c5615e438282cb01d21cc403381950ed1033e0eb829e8163084c0648121042e1a441688347008a138c3fe80b120a61c7c4129255021618ec21b80cf02e6050c12387370eb2059a123c14300ce075c5fc819b0cca1ad420e82cb0f5a18aa0b3c41d01e102c639e87330f6a1d3410980c9068e011412381670216019c92a80b10faa011c3f2930124cd091e3d587550e66048410b82d1068e011427180cf02e6091c03380f10336185c16540c982421a441688347008a142c03e854509c6145406483f10bfa1ccc3d5883524aa1f6c3c0882503ae0a7c0b9824717f20b9416586f50dee15e214fc78b1969091e16884e307d9084e1a380450a1601f42a281af05f21cb4007877f10721f6c876882524aa1a4431d90630e921e640eb8bf90426091c32d8578848f0be403e81af008a1cb43bf90ed053e209465a878b0f0e1fec00787db24aa18ec3488bf90e3a1cf439988090fd621643d883470b361bf438186f70e0a091c15b85f90c36019c235843702ce497405842478f6a1a44168804509c60b2c123842f07db05cc0ca8066848f18ac8ff838c84270be403e81af008a1cb43bf88250a1632d43c287a50f161ed400787db24aa18ec876869117f2109c38e87330fd620e41a385f30a8a45342bc85db00ce091c08e81950c020a8c058821324ce4c048ff84831fb5091e17c807d035e011439681d90efe43b438e8755048e0be40d7807d008a1c7400787db24aa109c3aa87eb0be6166c07683ed1fb73f6c8828ec287db49541f6838ca29b0be403e81af008a1cb43bf8825001e1f6c92a863b21da1a4432d8bf8848f084c123861b01dd418e8569062a1c74ff40869093899e058a7a7c2d902ea060409584e8863f00bc18f4f4d806203d487183109e9703c48a6925a81ab04ac06a82a89e8f24341e44f359ff6104c7684efb8bf2233a304d3731da1037630480dc9c4f1654849908a97ff109c20040d981b2098c5ff8022965745045954da98bde366629f8a6c8013002401f81e5165307a40e648f78dc21b6431693b084bb1b6412e8b2891231c54145943c90db22fc63d472f8dfe118c032872e8eaf148c290870d0a0a132435444eb9b3235cc13643ef9b52224477d940d07de439c79e84eb1e6a02a48758e271d1205247a785391536475a275c33b07de0f648738f3d069a0d047a6930f1e8d0fbe4488efb07de093c0e98f2c87df08d44488efb008602a4744802927f63cb41248f2701860fbc7a5886d0eae1d6439387cb00ce312c19d940087df030c47b87951be221641ec85fb1e6a503c7a6928f09d63d1c79e853b084a0d041f78966a81f22440eb8efa91ef224477d875b0f9a21b47a588f7281b075c7a65401921a3cf247bc3d9251e13ac7a38f3d0682109447b53fb9122074c77d4891a7f63cb4a0683d9280206d4536833b20ba3cf405481ff235a3d3c01f8890a803503c7a690db00225002a07d3fb03b23cb29fdd05d1e7a02a47a7853927f607fc7a69287069a3d1c0228870a81b07647a6540b849e01caa00c1ff235936a605c8da8a7f70f640ff93f58aa60734008853f21b6316c89553f18486243a92fc3a302c51a7e1ae857e89d719dc92f43b58aa2035c928843b07fe147434f9403076a13aa653c35d194d4fbe3bb8d48a7d70a2414852ab861a1d043e44105817a0412080c0b90201285e20d834b142d4a3e29f855106c64aaa8d8c1c914fe46c23bdc0b9251d1d0603b877b0e824204521808b057631e29f0d0871aa54f4e5bf93cca7a3403c14e877d0f5e0b229cec30d106e4e729e7c03923b14f2e03c8b9923ba473a55ec35d08fd2aee97583c895730ecc1be4aa99bda02224a4d3a10161204640882ec90c72af455489491576218c55c507ba5c241ea9e3c71f0651049e0c0812711993b2e7658d26887f10fc0c85397a72e0c429e0c07907554efe92e91dd18f115ee2bd86d6a77b44041044b03963a2c0c593488f9c3a0f8206ec88f01b928b628e851914594d6605c803515d94266248909899270f6403846ef8bf6030c64941f983f21bba8c4c703231244ba951ce5d069635e2902c35f0b19465e1af92a2917f22fc621518da6aa4812601c6b91c8d0eae01783aa91134d644444791911246348cb45a78c8a300a2b1c5370f221e4c3c790810a2e214c2d385630c514ede9e883d10c0530762a8835f1839461e2f78ab0969f2d3c4a04df1847a461a24cc34b1be1044663a85e3088a4d0c08884989be30cf46f853b184c2072a639c6b70c5631cc830530d88fe4c3423c53af88fe37fa961c1a102c203e407d809aa453260416089e6a3334b0c6ee4e499c9248a48cc4e499d7a39240a58fdca75b164c76c51798e12)) (q (ReplayFast.packedGroup 6 0x25c3f883af070a386c38e80ad01964302027c36f1219000e12782350a6e000c35c804f01620b2c1838567005e239c2cc841906ca1424420883f0f9a20cc18686290676194c2f6853f0b1616b45c9854f0aa20f642e08071187632c22f6c24f0596159c01780030d720d9428488410f9a08d4058859911ce013c2f692eb073e31940038d8a8bdb093c1658567005e000c35c82350162166420c88e70bda013a1b2c24f059608d400186b90162159c2cc8419005e239c02783650bdb0e7c77543658dca17b4165824f046a000c35c80b10ace166401788e7009e0d941ae839f076615fc6328d8b03ae39ea372c5ed0596093c11a80030d7202c42b3802f060e14dc9758cc710ea0c342ca87cb106618a42b98e8e8bdb175c12782cb046a000c35c80b10ace166420c802f11ce0c1c02785370a7e16b418687cb106618a432982ad0b0e153c2a88ab10b834504775848f20f516b619d858d0b1219dc8be85511da9166629b862f22a2355a2b3c2cb0162013c1278537046a0e7c70c841f0f8e239c42c802500561f346b4830925d602e419d8e1715da29f446f42cb849e0b2c11a80030492382c0638e088597013c1ce824f0ace3b3c1248e97059602c402780030a6e4bac6c185991d8a0be42a28e850362165487b900e8b330ecc1ae857f03ae39da2b3d13905970b2c12780030d72159c1cf804e8acf058c3648b131d9a2a0a165c39d009d02c6027824f00061ae429b82490a2217ec70585ad10821f340588d57059502c612782490bf6013c05882cb873a3a5a058c511049e14dc00186b9049217ec70585ad10821f342fc8e9d0be6013c017886b08320c347508e9f06764a2c5f1843b00363a643fa82ca809f093c00186b90a6e092402780b10a2217cc2fd85f90b5a382c74d8e971d3a20ec4208079005e1f443e6838d109a0c34240841907fa3a7c21d92eb1d320b2e1a08d7c8163093c02780030d7214dc11a80b10c5e216442a87cd210216b42c98e131aae3b1a058c24f0006092411a80b105963a6a058c0b1049e013c0018249046a3fd42b384191d3e031c74545679d2e031c74240b1849e013c29b80030d72164c2d688410f9a09240588e971afa10640038e9f22723a8a058c2350a6e1ae42c985ad107e20cc314865310821f3417d81b1018e41cc2a180b0854314fc21940b18d7214dc7428567273a0a8419d91e6809f093c00186b90a6e08d402780b1018e16642c98d7b1c12009c2d688410e8a011c1d18e8c8b3308d41278003009e0b2e0638e888163093c02785fb036200f40018537049208d41ad83730162384c76f8e891da6165480782f90a8a43da058c5fb03621ae429b82fb0b26031c83982a10a8a3a1a027c24f0492000c7058e9b0a6e1ae42c985ad10821d142f6883b20a633ac17d82351cfe16646a481e90b82026415082cb1ce6013c9438d7d1d32009c2a280b108f90b2e001829b049e092470585370d7216b441d90531a92210c3d988410e8a08d41d181630d923a840a7910f0596009c16f81bb1afa29fc52945ed86e635f4013804707463a822b3ce7f1d123a1417b85fb03621ae429b8593173241cc41f88330ace18a2063c6b90a6e165463c883b20a61e3c06342a19d463b7c747821f853a1662063c5fb18f9000e001917d049e383c0638eb5005e000c1248e950bf608d419d837906ee3b0475e91f71531031e001800986da2432001c24f1c1e092474a85fb036214dc741859500063ad400480a9018e16548298d4903d20a84760821f1cea151c3b682fb073a3ae2150c36b0bde166c6374009849e000c75a8e0f1d0601dc2ca8d81004e092474a85fb036214dc1508ec11072414c6a481e9001239d42f38eb706b224322f3c2f90dc900268298541049e30241248e950aa64194004824720ae4fd494388f7235a316c75d8d950bda179c375801b06de181c00b8df890731654063c83b10ce031a150c0270bf6075c73a821f0e7a4a0210fd0531a9207a49438eb705f2151423e4003849e383c7418d81004e092474a85fb046a239c00182a100ee14dc10f88392265087e1a6821e907302b403b85370b2a009c41b887507561c8c3e286b302a6414c41ad1c71a91087e760834b22723af2063c3a31d7d000e1278e0f1b02009c1248e950bf6301c6058537046a0c1c4738003000e355c9ce8ec123ee0d049478eb680071f143e7878f0e8e087c00580c70006032c8e780ab015a46d2412c1d71af92026317915110c11ff605c88fc8f8f14dc20f86b70c5d1ec66c78dbd12ce37a23d7c12d02b51e6e42390ad0f3621ba3d6c01d048a331a3d5c23500e5157e37e855e8f33449c5fb404180ee14e417b8595028204f401388750e4620dc89986f70f8a02ac8298d490b7217844278173017e01045f54787818617ec9164781848a030c2fd9034893b060c24e43fb8a4e0fea123c2fd048d097629c908c82bf1ba412e405380a6057a027c04f236104be09790ca8efb13b45e3477983321f1a1b3c36726b11d3e0ce924c8e7342445344737889e466a181c2db06051cce6e18d608e4714e46f7449d82ea127237cd1f509dd0e5e00c83968bc70b7c63641898312178a035c6f900d51bd620c8a5c8d2311c49644665842221ca243c68b095e121a32dc4cf0ad5186e26886c88c0306540cb89268bfb10346c342a7a67a0a9c72181491d5d) (ReplayFast.packedGroup 6 0x391c72789191c5d043e0018249046a126c0a4810f1cc239bc71b85330b2617ec3178bdd10a9126e001818f049e44a40148249046a392c7e88fe51ec2030c79b8bbb015208340f48d4924b21dfa223ce4b17f63d8219ac335029a052c7264335a6c23f8a087c149021d005e2f78016851317ec8b340cd805a033200bc01704d3154429f9044826b375c35c8e00802f10bc00b410f8d7239ba071c53718e5033601480311ae1005e2f7801680bb21dc8a04017821e19dc00b83c3049e19cc001805d019a450466683d3017602dc9c39099163d017609a827101c5005e087867705120a3409a805d0ac2093c1388ad10b3609a42be83bd002e4f4c0fb926d0356144c0b188770acd005e087859b026a0a3413483bd049206cc9d086770ac2000c1278271002e16c407191f7199a0e7c9c6849b066a00845a940e38ac20f1a00bc10f0b3604d414682690afa09240d98ad10ce619b433b853f049e144c99c80e3002e007c97f932e84d33664447411183f60832087c53f0b0e163499582ad0c0604d402e8003049e043c16b828702b62ac41e983bd03660bbc17881fd0de6044416b844709b645041348782888f09a43c1914109223332134c5c51c9221dc6c2415b8346056a0c4c7031215043e29f912b0c06092414b8da5021e163429f912b26560f4c0d99338830714dc29d8fc6826b4c7402e8249079e0aa46cc93870a7e162433b83d70ce62b442cd8b1f03f605e43ab405d8bde060c0c0817f02ea14fc2b08249049e09c409a86770cda19cc02e844b0b3a149c3278cef04d20f3c2b34135830606040bf81750a7e092412782ad0b0e44ac558858d224248dc6778d85052d01760c1817f0a7e15840c78249049e09c445b86770ce6062422385130b7614b446c8553030205fc0c4818302ea33bc8a0805d07ae0f0c1e3405d830205fc02e818902ea14b424f870d0a0a06cc09a449f830205fc02e8175030633bc1f08269073e127c36486a903662ee22ddc1830ac2241c30383cf077a159e8a083c7943628244f583c71431111e0c1818102ea14fc371854d270e14b41de861100fe4dbc1d2418fa5d62a1c1028447031e01c2223c567049e0924543820511fa444401a82d705de01a4025838500e20a3400182350276196c0b183cf25d616ec01a8069009a0cec22385c506da3de44b78ad4831f0db4543820500e20f3c2b3803500d2013416b82ef13fa0e1410381fd051a29fc124824f077a063c1cf8bbf22d61e0c8858c951c91159e1278249150e0814177807100064bac10288fd222200d416b89fd00d2012c1c285670cb6058c2dd836d228116ee4698ca10c924bfa2b3c3cf11fa44442dd836d0acd155621185548acf159c8a092db199916ee65c8f1e8b5b1ae429b8916883710748a140cd83da106c06645998b32144476c42f5829200b406185fb053a434c07a418f8006092412782350ace16b40018249046a0bd42dd853b0b82030c0c786b90bda0a743c091bf1cca1e540a4875b0f8517b6716814926660c7a0c7c5fb0062063c19d8b908b8314ec2f686b90b824eb479345ed9eee38ec03c8149063d170635c8b588b7716ec7188f711e4a00b40a485370d724efa2ddc5fb0b763d1471285370d72457c95645bb91ea1e047f942f5817200d42dd8e471f8e3d64799802d0a6e20bc06185fb00ee0e1488d8fbb05ea3c2a2ddc05f05ee00c483787c50f9e1f2c3e88747106616ec7b28e2f1eba3c8c4178ed924ba44b4939814121d2425c3d390288b7702e4061927714fa01a47268f39007e2faa2d6cad5006241bc3e7875d0b5a24547af45ada0de1f2c41987cf0e8e1d743e2878f0062162c71a929f1e51162e29d80c30bf6325a2b3d1f7083a126e2128f6b1fe21e0479f442d8cbe3d2a1d7c539063d0d9605c8364870b00d41b7c05120ed0d9619d8aed15650b26032893c831f126c1854003831e0a3454382890162000c1278249046a3a947618ef51b1e17ec299836506de386c7488027053a0b243678ef307423b821b7c5450a8e3b6c8158e7c86cb093c00182491d4a17ec0c7828d150e363c0588ef51d8608d4768835b1de633e47688ef50a663b0c7528e91053a0e7c77090ed0eee4e721adc53306b50b160f481ca831f093c0c780031b1e386c0138ec304923a9411a82c51d220a7416483a31de50b2635d814f221e1d0c16442c58006093c70d824f031e02c40018cf91da2363c0138ef50a6609247528ec3046a0b14129836516e50b162998ed1004e0c3414b8ec31d4a3a4414e87c520a643b477087cf0f660b7c162814f073e3bca1b2c78f04363a421adc6bb083e20220c7c18f049e000c1248ea50bf602c477a85331d2200d41ad8edb0a8a3b0c14e86cf073a3b820c7d2eb0162000c1278249046a3bbc7528ef51da217ec32f8349243642740178e1a8197106419e818e816344e4001824f049208d47778ea50bf602c41b28ed106de194c065917d1b1d0dbe0588c6e86cb02c448640cb8696032a058c5ef0676093c00182491d4a17ec89c82350162194c1468a871b1e032c1b58ed08197486c9bb40b1849e000c0588a7d1b1d02c6001824f0a7e44ac73e85870aa23b6c02482f90a860cec1248ea50bf606c46168c2922723bbc11a836b1da214ec90d8c4b00564ddc3e287cb0cae197438f876d10660c94193862f0b7610b434488711062))))) (q (q (q (q (ReplayFast.packedGroup 6 0x462c20e8561093637746738ce31f8e393c8cc81830a3e0bdc6258141027a3c543e281ad0086288404180ab0e3a17bc05f80e702e6213c2ee89bc81e339ac0a48fe081db3d1414e83a8819b109429d8c9e81830cec2c4858d0aa219dc808408b86ea33ea043c2d30c72354200bcfc70696397a007c5ef2709000e001800f0116005c2128235010e0cec29d91d70f9620cc3e490810b59005e11a8003031e005c043833b001e14ec0458185084a00c41248f63019a14442fb85f901821adc24f40c19b663d8c19d91d70f9e1d743e287d120a63d841cf8e2f1eba030403c912d27b2122c0eb880f0f1232d46a48f22819b092411a8003002e021c19d800f0a76022c0c28f6323ae1f2c41987c520be3d7c17b835d1eb6151423e8f228117021c19d800f060e09241278e5f010e0cec00b800f0a76000c8eb87cb10661f3c3ae87c50f1e063c1248235043a3e0c6de849b0676475c3e588330f9e1d743e2878f043a1c7c212803112de285c83680bd1efe3dec0458f81019a03b49a0865301e247a423c40f1884e10ec92a8f7481db17cc3098ca1220211c454040cd901217cc6508403099a2a0a045c425067625bc05e86bb06b6022c263400f802e063c0018249046a003c21180cd01da42fc7e38de91ee21aec0a680f481db003c25586c90006108c12780f10d7603b207ac0290ddd03c600180cd031e377401482491eca030c00b8fe7001e108c2558087046a041c07a875b10b249dc1b48fe0819b003c25586c90006108c0c78249049e08d429b86b701e2058c541814b2252033471740f18d6e12ac36480030846093c076c14d02c62a0a045c4810be6100a007c017000603b4007833501160e8c7e2408b8006005c19a82490292396c71c821f1ce1003e0768087031e000c124824f046a14cc078800f02921ae40458369074639248948e37083a03360148786811703c435c8003029214cc124824f046a384471881b10bf60e7c72982fb0b26022c2b185470a8a2cec7108e5104a640aa007c0ed01e2063c001810f019a3f0c72382491eb217ec00180c30362063c6e78533010e0e7c7de82fb0b2601e49008f0b001e216c3b592770a8a3f041ae8fba821f021c001824f07a20da41ce83a30836084408740f18006041c5bb8003020e093c1d1860881db021c0c780030492093c11a80ed01e20f4c1e883cf077a0da41ab839d07461b240b181891cde38147c0901b204a405401681b101860bec03c841d008a2ff20c4c6b9150629e45488943151a107404b8189085a406210fc5370d720e84731821f1c550ea66348df081e303c41d18fe481e314dc043801700060924127823506d20e8c20d8fdd1fc6197c22340ed810e005c0c78003049208d485f80cd01e23d647e38fc51f860ea40d880c30bf63f041cf835d1f7a317c7dd859301d903c6001818f019a005c85f8087049208d40788e311cb639641cf8e5d0d721bbc20e8e570bf6030c0d88e5306ba0bec2c98e5101db151428b875901d903c6001818f019a021c19d80170492093c11a8475200e1ec48028f710362030c1cf8ff305f601e4078885b24ee40041ae8fef008a1c743aa80ec88eb000c2168017217e063c06686b9277e0924282839f1e7910b62c98079209647745d343a98a6610742164289921a3f1210ec4250b15041e083814d029239ba083ce4f02963f92045c1b120e5021e00b818f0006092448690bf020e021c066808b043a0a240a48fc31eb23f1c7e2839f0362030c2fd8fbd05f601e42c992011e16003c3f5876b225a15141d384da801f030c0d88797001e2cec022825320563eea144c90d020e021c72c8003121a021c00b90bf049208d41cf8e5d1cb638c47298c03036217ec17d85930ac62cec12990730a8e151471083a91ca108766e781491ae1022e1248003031e005c4868107010e42fc127823501163f1c80290071bd23dc41cf81b1018639747f982fb00f203c43ed885b24ee400427d84750d5e1ad410e8bfd0512010c02282531e323fbc1d4c5570afd087611a82711e6a49c417d81b11bd23fbc64880450a8a0c9c40c83a90e52075c3ce8793043911d693b90010bf634dc3148ffb0ca611d4213843b24aa3fba045c249121a041c043808b0a0b3db47e18e59153a3d02045c2490006005c4868087217e08d41cf808b1f7a3d647e28e4705f6164c0d880c30bf603c43f5876b225a151c2a283a71e16136e2bf8fba81170e7c124890d010e136c7188f6900f2164c5cd808a89b7000c4868087046a0e7c061904f2096210c078c75d01d9021e001906f0f9e1d74212823501e2000c1248235010e136c24dcf65029238ea043c2350492000c00b810709360e7c83787cb1066109401884db010e38bc7198e390d72164c315868f0ca6175c57c4087800641bc3e787470f8a1f442128031020e005c48690bf031e092411a813d029205046418db318fe3d8c7ae834d00f2164c9ec808701563b6435688af26f602fc834449ba0de1f2484087cb1066109424d84db8186243a24dcf810b5a3d82083c017121a42fc0c780030492093c11a84ab093603340b181070842136a083c0cd09561b2485f82350846041c7e38f710d761bba083c423019a08d435b86ef14e638c46da8065020d136e18887cf0eba03c224dc90d031e000c12482350935127e749857322a5126e0a5814d019a) (ReplayFast.packedGroup 6 0x116607385d4888f039c7db443f81ce4d8a218c0e726d5106e0738d32880b039c482422d81ce08b21d4c0e70e65080e073820286b7039c462435981ce4cba050c0e701410bd6073922a85bb039c2cf42db81ce33ba16cc0e722c10b5e073859c85a7039c8de42cb81ce346a164c0e71a4d09a60738b7e84bb039c61a400581ce001212dc0e713f9093e07389b88493039c4db421f81ce19aa10ec0e711a5086e0738606842b039c3ff420f81ce1bca06dc0e701b507ce07386c083db039c27341e781ce13920c8c0e7032107460c586311445071e0738cf2837b039c21f4197871e1b2a0c7c20f01ca04f20c6c4bd0332483c8558a3e8313039c9888606830b039c8b0801f1975060e2ad81c6814f039c94480a723d505ce11d82451d2e35f41a68ea282ab0e3c1dd414d848a1ae42cc41458296142a09fc003145a06da09ec00304a1043e001919481ef2e7c07b8345067a373a07bcfbb06963742058c0b11d6a043c09f8ec301623ad407b8ea7027a07646c0413d821e02c41b68eb4821f02c44868eb481ef0b2c87340b1816236040a2911b0162360453e80b11b0200d40a28ec101ee0cec19f810e81ef3b0470781450162360401a93b91d6e3b0c29c802f061a1f2484087cf0e8e1f1438f8e750a8e301c6058049064e3a0c829802f0a8e14e417b8595211635242b8928108fa2fac63c85d90bb607ac0ca863b0216120a058c30700be02c419d834106960d3475b8ebd1d824a3c6d483c9027902c676185391c1e20dc3e490810f9e1d1c3e287d10e3e00ac6038c0b01623ae42c98079225a49cc12e8b99071a0eac04b85b7015a1bdc25b811f0d16054c3af87630fda202c3a8882d10960ec48b9843124aa1782058cec30a72383c41b87c921021f3c3a387c50e3e414c015837f016239d47418d4921164a0463c81e9012a16e407b86f7250e07cc75b90ad244a30c2058cec30a72383c41b87c921021f1438f905305ee301c60581ad03ae3b040e98ea70162436c74180110b2a35248458a4318f230740de85b90d1a1bdc75b876d20b218ec39a4145a0ba3ad41ec80b91b0204f4761905d1d6a14e40548e0f266e3a0a0a0c53d0aa20d642c4413f86d63b0209ec33b069a0d04760930f1d6d043e5768eb6820f2704160897881db12dc345811f032e1efc3b287b5287605548d1848b0c3e03145dd40e781da243407340f581061c72076c0e706d20dac1b681d101da343493e8b8681e3180462440e781ce2ed436f86e70d86074416c82db05ba2f2c5e28bf317821ae414e8a9e81cf039c0f6853b01e203d40838fff24fa32f2083c2d7150d03d601a80f518ee0854670904b0d7220ec5ac9053184a403c6008c9a81eb00bc16e82d701ea317435c80b9041a175c28488410f9a0c3419d833f15da319a07ac0b90b2a07442a3802f05ee06b416c82db05ba0b5c10685d70b52389c391883b0be60cec19f905319aa2bb408340f183da00bc073853b0dbe1b9c36182f703a206b407880f5021e2ea45c18b8d0a8e16545ac887520e62df49ba8aeb0be617e49288ba0821f00bc16c82d7021e31dc10a8ce10d724efc43a813b0591043e0eb81d081eb07446b181d7175d03c629d81d1015203d407881d71ac503c601781d103ae31dc8bb8ce081cf07b40e881b90dce1bc40c686df05b60b5c07380ed01e217bc92b837502224e1448380a90d86154407a813d021e317462c86b9235104f616d82d7197a348c1a090fe821f14e40e88043005e0bdc16c82db00ee4a045e791330e7a02f41a09053020f08cc664900f191903d60178b83175e2e3429c845a81e303b436f86ed0cfa1bc40c681d103720b5c2f79315022103b616d82d701d9039e16d82d701ce03b6001828e81cf07445e481d316f1033611c925a8183000c87340bf950e0bbc4fe40178182000c8738cd71f8e420c72e80bf002e436c01280150022462c7a2939f019a3dc417a80ed083a4bdc33b9000819b3d140d78fc7210637a428f8f19008643947fd8f3505fa03145fe40c1817e005c001918b018235e46d780770a76109418f40c1a27202fc212853b0182005c0668f5300ee0c7a066c4250a760d2c28540c1817e005c7358e4f0a76091450b40bf8006462c66b90e71da2005c29f853b1d22386c76880770bde03041d540178006436c012801521ce335c29f918b0ac2005c6c78ed11c360bdc761813f029e051477980bf015617bc89c8e9101823bbc90d830b0f8a1c7c0738e7d00862fac06682691db5039e66b800321ce005c768918b0a7e17bc06090db004a44e4761921b06161f143c78e9100224f34954825304363a92066ce911d8630b461487351236109c0858ee9113e05cc3b4884f0e621774107829d0476116205fccd7002e3a4466b80170006386c76190e71da2462c6c78c2b0276436c01280bf1cfa03340218edb251e3bbc1a592810e7e1c9c03340cd80ee3b441a0853b226502fe00190db002214fc2a98c53235a2a140ff81fd03ee141c7114017a272000c86d802521ce335c8c580f1017e083c066801701cd033611e81490c124a8c06640e7a2b6377205fc0f10006436c00a801121ce335c29f918b083a02fc0a48609048a126c6bc92a3189614ec28f87c5224a4dec829800b1cce0594843860f04b60a6c71692b103ce10142c88d7725e502fe078800321b6009400a801121ce)) (q (ReplayFast.packedGroup 6 0x204c38f87d1007e44b4678403f81ae00fc9758b94807f011427184e1244a0ca4682854b188236642f285eb075100de04584e309be138403f8d0b006e355406983a31abe10342118d47185a4fdc1ce92b70a3a34e46b2925100f20e2469287e30a8a1f4c1949255007e1dec5d840d3806e355403f8d0b0116078c692839d1a72052c03c84e309be034c1c48c2d0fce00ec3fb904707e614749f441e383c6359403f8d0b0746357c0f984e309be138426e807901a60e2461687e70fc61fdc40b87d307e6130c92a8d4702764fe45d840d380f2138c26f80d283c700dc6aa807f1a16138c26f8c37185a0e8c6af839d1a7201e4069d3db0ba900de03f8d0b01a600dc692830b1aca0e7429e81e31a710c2e27084dd0686197c5ec926a83e70e7469c40d3882a052a01bc07f1a160e7469c80d3006e2ec20f1c07900fe342c04584e309be078a069c07900fe342c04584e309be034c1a78d650a7a078e1c487e7102e4fdc61685d502970e8c6af40d389c2137423388010fa24f7a03fc08b0a7600bc03f8d55083211d42e68d651a72052c0698d248297106419e830b0f8a1c7c2b8917d1761034e2718c2307662ec41a58b2280ff14ec04580d31a4a052c6a3843b000a34e42e6841f24c2357a002c43b07660ccc59f807f0a0600120a5c53b081e17341f98d390fee0e7c3e5886b1abd034e017853b01a6351c2078ca307e5034e0f18341176202e429d808b0296357c27d8321084a30b49fc920d0066034c0ac81f28643137c26e85cd169a123c69c414b89be1374435841f0f96205c261813b02964fe461641e3805e14ec04584e309be138426e8bdf22ea34e46a381e31abe21ac20f87c50f961c7c40b85710646130c5d8803f029602e49068c2c83c7137c26e84fb091e2cc2045c08b03c6342c01784931a4a0c846aa83750b823592190c33b083211d41858d650f8a0de438f860883c70dac1b68d65176207640608cbe81170cec27184e109ba022c1ab836b06d20db4286846903c6197c2328801100a1c7c3e8881524d644b49f2832083c7138c2708d1f1756011419187d70faa205c3f2912d27ca078a286cd4f174607640608cb288d3138c20a81e308d244b43f2880488d3105429b84e309c213740f18ceb0c3a11a2190cd0f07423462129c13b24c9078e1d1839d1a61022e19d84e309c2078c1bc835f0642022c5ca8ced008a0c8c3eb87d5100e1f948968cf104a6138426e84668643078c1af83750a1a0c8468a450d867600bc2c587c50e3e078c1bc83750ae22e8c190c4190b75078e29b833b09c613840f18d05005e124c2c58bdf1a3e1f143e48d350e3e4204190850d10ce181a0f1c5c10676138426e81e3172a0d841bb80b919da33ec935865f0fae201c232841d082a184a129c415073e33fa0f1c33b004e14dc0eb81d9188232a40018cc518c606bc2ca80770c5633b485a9287205632240f4825303c518ae27082f924d615141f687d90ece02f42f985fb20f23222309cc1119fe0bd617a91128b83124c19d853b17be00bc3098d391a4a170420f839f1abd184e29d8bdf005e162c3e287cb0e3e205c9358d0f073e4f9c68c46098ae22ec22ddc4e309ba0f3c1de8b3889270cec29d8bdf005e0d7c1ae85bb0616124c3e58d651a6a205c9f28607873e356a2ddc4190bda0e7c69644938a762f7c017830b0b761f2c6aa8d2d102e4f941cf8d4a837b124c0de4475883216ea21ec21b08ea445c21e849103cd180605c8b7a8bfb138426e865f0692119440193948bdb1064934414f829e3312028c05121f9176e687857127f22e722ddc4e109ba16ea2eac4df09ba4f722e6d3df0fc2433a2e0c33f0616425493545bb86922f44185459f88de1c4c472459d883e10946104599805e162e29c830c8ae3138c270804506820c8a2b3c1fd22b10fe64e282911e190b3605c82cd040a159c1e990ff0aea0b341028567273246a437b81ff07860f4c1eb90ff26a6455422e84b909e22084425864d0bc216dc4cd42cd840a15c40ff928707b209c416688c1036a06cc1e983d707f2411c53684990cfe4082166c57103fe4a1c1ec8f0d21ce02dc1e98d990c8e17341e181ff034209c416683d307ae478c24c851121f250141d28b5126350fbe03b807907dd0fe60d08477159e340c1fc812d0379144626785108ae30f0c13892d107b215c41e983d719a211dc2c5858d204241749a6458b84e20224a1b824d227515c61e1827125a206841ec8f0d07a633448f18aa9074649842b8849888af115c50a457184e214fc2b88f0d0c06050c0d9824d224645122b8c089286e44ec12690c48acf0f644f983d904f2274a28fcaf3156e2ab415a8aca8663147c19882150256437a2b1c525262e0ec22aac19b2749154e86c820c89332d7c1a2c345069212621a2c553068a0d0c6f345539bbe3fb228fc0050665145e29191168a2707fc4ce4511959e11da285c19f143114264259136854744240c840e79dca039a08ec11d0545128687085fd1b15039e2aa84a1081a3b8a05fc0e7017d141e07391ea8a0b039c7a440d981ce03621dac0e7076913a60738eca89cf039c96144e581ce45e206ec0e701b9026e073809a89b7039c27444c781ce344224fc0e712a1126e07391688907039c58f423181ce08c223ec0e716d904e6073813888eb039c51e411981ce046222dc0e71569) (ReplayFast.packedGroup 6 0x14ee9b28df70315083e29f820f0b0d1436238829889c74af415744e18c8e22ca26fc1890805036e97880da89bb17242e392f0898b01944ff44c39ae63d52025c3770066012c83e4337849a43aa02ad2510a460cdc927805508b5130601c800323b112560bb81871bda1412249ca9300e511d6112813c871301cc19f80eb81d627ea190c47f013b4d94023405180e6311c19f4047808e371c53e8fb3008e371c1c28e41013a3e6c77c8050813b011c0048dc680a314e4017858b1e5e0c843e440479f66390401380471f62017c028809d1e5e3e341c48f9a808f011c7cd8fb30a6200ac00387c91c823cbc190c7411f19011e7208533004e0e8c1ce8faf1f4e3ecc35b906110821d140238f8c813b014434185ef06d616342c483a30a9e3ebc7d9942b0cfa027435b93bb0e2a2ccc8e98b0880a3014419d8dc71f360d0423a83211f4511d63418341069a3e8c58d8fb086c724b450d89eb259628220cbc19707c10cde1b1833688d308d48754467873a0df2232c46f1201112611a829481eb01cc05840e98e021bec5b7402d805a03a407a40df81be4bf2223c2f10e3511166c684f8881b4134200813c87e7000c86d43f18892111408a9196876b32bc4ea863f144d0ea60ce85ca867f0fc419f83a31d510cfe7598e0d005e0ed46bf8a7d1d620cfc1d443b59d4e00bc183805f076a0fcc758853f0bde16242a88eab06820ea21f9c02f0a72001c3e487411d010fc670683f31d5200bc759853907e1078e3c681e287e73acc2178eb10a6238340048d7f004e0fc67068eaf1d4e0a9c35e93bf1d010cfe1a6833f1afe0e1475543db8f9a433a1dcd3051b590ed619d8ea925c60ea67598ea71c1a3a041c4c53925550ce62a8889486171544107815521bd07362fd823d268103ae075898080d301a40a38163074609c455d8069028e058c89d82710e2e17bc1ed8265039a06d411285c3219a17c40f384fb261a12448f941cd84e24334786406984e241fc38b81cd00d2044c148931308f107361388039036644ec1fc406984e201a42a0833880d30f64034820104e24e641e4830b039a1b8486f826b1eaa12546f6433986720e746b9433984d63d541d08dec861708041e485f10615085e83f83390ab2085a1c3c3cf0b890d9e3858c7a86af0cac05285d3088d0d3e45e821e8697025c2aa40eb81d626c2026c19d032a2622025c04b009a116a1a4c3f107c10d0e7f488e2867b15341ec938480b7006402d4333838645ea194c67b185e191c8174323850e3ff2190c3db07910c4619d9364850326344bf828112f10c2e31681cc810f113c97d4005800a021a020c00500810c26002905883e7001492141e3800a1b520a7c0051059052e5838b13199a107c77540d3889e19fc9b2408b81162ccc53884bf164d022e8b18a6f165901fe681869f20d5014619d890c807f0dec9324037869214d41874005807e00dc0028bf507460e745f4934717b500fe01b8005121a0e8c1b48be9082a2f9201bc00517a600fc01b800500fd00fe01b808b00a200fa045c00517a500fe0028bd30a76022c01b800517ea2fa45bd841f09824f9401f8813102e00c438f87d10f960e1c1848bdb06764f5c5de81e3176e2f5c2fe8c2317dd022e04580050c01022e01b800517a60014028807f883e2fa2028c02b007f14ec0028bf517d24e5c9f24037800a0e7c5fa8bdb0b260e1c3e8883b20962f32002c0370a6e00fc03f802f27c60c442e687cb102e4f940028d29073e3502002c03f00fe00bc01b853706221f1438f85cd0116137c27084dd01a600141cf8c170296014469684fb169a2d1c267843b0bb5014629b85cd00a1052e27184dd164e0efc591405186960cf45ce80511a1d0016017853706221f2c40b93e5100e1f1438f85cd1a62308427084dd000a352c2fe8d5b19ae052c65b8ba50cc60d2c23240d3806e022c01f807f005e14dc18887cb102e4f9440387c50e3e034c002839f09c213746a585fd1ab6052c5d2834b08cd052e1b380b927ae34640f18c4c800b00141cf8d190ae2078c5d285691899034e0178537062217343e490810f9620cc06985ad199d034e1228cce80ff01fc01f803701a633fc9f28817107e293c63140d383e600fc01b84e3225a1f9c40b93e50116243467f84e309be034c26483bf166d034e26f84dd169a13345ab86b9198900fe045803f01a6052c2f6890d19fd052e069803702960e8c0a781f3873e33c20a7c4e30b2644b43e8883b209633120a5c53709c610641cf8d2d19d61ae466c40d3806e14dc271807f01a6052c0a7839f19d633c20a7c0d3029600dc29b84e3005e4f8c21281f3073e053c6758c1683e7138c1cf8ceb1a51078e27184e125b1053e04580d3029613ec0f192610876053a0f1c4e309be13745a284cd1681053e27d839f029e0eec95a84dd1465053e27d847f09ba0ee421e87091465052e03f803f006e14dc0458cff0b3a00bc9f18d4102964bac5d2414b829600bc5ef830d1a621f14002871f0ae23462069c03f006e1ae40698cda82970d041a68d191ab617bc1da40d3811600dc03f9261073e1ae429b92eb198a2e3c667802f27c62f7c66983410876332a03fc08b121900fe045841f081a108c03f803f121a33da03fc415083e243467d403f806e12ac045803f121a33b400283a4807f1adc27184df09ba2434608814f098a))) (q (q (ReplayFast.packedGroup 6 0x402442192e50b3a3c8423b85a9087615d47d640df80aa058c069913b03421a5406f8003059a0e7c1e980b7034207fc09d83d7008e049c9f98511248e072c29181bc824f417405c8d6b20124b941f783aa81bf01540b184ab017208141eb83d3059a2c7406981a1224641740d9844f0a764fcc001859d2011034e02a913b01a5026e02a913b0136034e1e980de8137417405c813b01520b3400180079f2236fc71e80071f09015600182cd00aa026c05c813b20ba3e446df8f851c7a02a4003ca9b000d015604d80b90276417405482cd000638f400087470f9e3e144358f8f00aa0e7c7c440559f2614dc7c2807927960c7c1d580c908863e2c02a8c9c81370f6404d83d301be37b40698907040a000c9c28551099e12ac82e83d70172445c36782cd11962c7206fc3d9017206cc23e81272709034e1e983d90136193c48393990b1a0cf405b81a10772087c23e86dd254d026e1e980b920ba06cc05b81a10d2a07fc1eb80032732034c23f83b908ee11f436e809b049a4fac06f843b059a07942cb40df8252169c6f5928301bd034e1e983d70006034c166804687e750dc0a141e780061c241eb8d1d047e0dd423b80b701764ad468e81e70d3a1a6c9cc83f325a24fcc56743f3880a06cc282825087730f5c23b80fb092a0e7c9a1437399a2045c6608190862f195c28942a3a0d637cc08b82a28603281c4c089e706022802185cb4b145228ca0dec1bd08050b1e33a828f23c23e9213bc0ff209a09dc23c41238b26151417c85310eda011417c87d10e3a145409193d8853b1ae411d829d0bf64f4495281058276041210dc07723f235220a6c4250299073e8c887ef22d907160e282231809069e26c839f24050626023841d067d00f633f85810afa4d548a0803d0312059201ec429007a239483f8715138900f6214867f034e00f44e241a78296450433f857d28564d5444286471a420a44a1b81cf02ee087426790e3164906260a591411fee045c69f83b91a9a17aa044c8ab136900ce019883d20ed013e10381890e2a428c0bb804f011200f46cc404f8312081c01e90d9034e0f84327917d0e2a428c0bc817702ea0dcc10d82510a7e4e140d991a1062e2334070804e843706240d3803d040e43641f0864f0e2a428c0bc853f270a4e1c18b833918260eec983839f061500f61ba8189058e1c541b9813d0b0200f49aa88e51b0a086c9249100858f0fcc1b9803d058e30fc448847108010fce0c48715214605d46cb82ae858f0dd46c24189858e0ef41f98015058e005c1b986cd007a0a2c33b828d03fa4e042c188bf067609c42b0818911b208bc2c886d50a7a0d7c2298539061e1f143e49081209621d411e86191eb617947804453a74e08ec22946d58dc61dbc3b890ad10921b7c36a89c08dbf2a5c56286df19691b8e0ed89ab0376264236fca9703762a9a36ac6f7207242842db8a9483131c540c48d848d9b00941f9462982960842163c28d051619dc1b9803d058e10260b28d84858f08148be828d0cee0dcc01e865305be084420491f70a7a170c36a85370d7217ec314885b0f660b1c366829d083a36aa36acdb9083236d229ed1f724ea08ec20c8453848a3a5a185c6c906150dce29f8cd70bde1c5485181771a02436401c803d209a0844027942b26aa0c5c1048141873e1682027c375067211dc32792e8807b0dcc29e83a30182439c01e82070282094402781fd112250ac82b8453187e039c108453d8daa30dc38a853d040e4a4c18b46d5851a439a1d4c5b9012a0ea2368d11f03a11b3e1668cdc8d9b35f46bd829d01611b0600182988d6b16dc85391aa8af3025c2bc46af8b721bf42f046a5a77a082406b814a8d3f4d6c55b466b83fe134227ec4fd0cd51a3e0b1803915251a26a1a92c48d07000c86c467b80e6357419f46738d9a1b442f0424b8496080a223c675088d19b66568cc7084a108c7f58da7198d19ae17781aa8cbb052c28944d198861b24268942b069214fc19c46578aea2372324c9fb0c7f0194496434186822b4c6dd434186820d347b9425b9ff225fa0c0c18102f2096a26ec0970b6e0ea2127c4dd049d184632086108023004400c81c3116518c63d380b28c5f16dc381920a89c313848aa44dd8456137424f42bb9312277c15d8a328c5b3efc7ea462b8e2a3cea309d1d70f9e1d1c0a48ba7001643422edc5c5008d04fe001813f0022405a0bec5db02f9036e06d84de8a4f147429385230b564afa14bc857052e011a304c1f5250d162e37a858a847b08ec11e80b08c0f1814058823b1d45181611e82451ec514ce17c853315e918063028d088bfb067c0ce8960818f08ec06345f187660e922f6c19d0e5d17ae35285a08bcf045498c45e5835a179a093c17f024d176e12089cc893b060424e439780260e5a1fdc64907f503a638280e880b7004402d44dd87b213722eac70f21350fb617c83ec895304dc25445cd85be1ce2273c2211759049e094812688fb139c8db41c788fa071a2e5c7cd10d5172625c91c48b8f4dfc96b45c3a7aa26c22e0c12b04420aa22ddc6fd171116b63dc82ea8b3b1064023458b9bc2378a2b8c4ef052245522b4d29b0e6915663898c548aab146429081c525e9106e991841a88533c6c02344099956486c20e8ed087eb17e4204842907e9153605c91108a9701cc0d085068433004c00c8b350431) (ReplayFast.packedGroup 6 0x376c0388fc51fce337c02180411e71010e726804300ee3ce2021c0b1007201c47e28e4d00623e447f385990f8a030c7898043035a000c017853905ee0eac082871c818700c47c8800301063f8c06190c70a32014c2d7843100e5030e0188f91027e3d8c03880c31f89010603b853900820eaa061c0b1018608f4487408380e20a8c7e24071859a00c60188fe301063f1403880b108420cd40b18984806339347f380710162020c7e28031073e3f4c03c80ef109a1f143e893d909024fc406280c3043e3f62077c0710162020c2128fc4815b14e43e787eb1086166419d81328107143c0388fdf01620e8c7f1833502c6105a03dc27b07c101c6038833b010603bc6ed8e4d004e3f9c07282711e7201dc2ca80f31f8a0bdc53b85991a7a00841d588750f8a02b403086b320a601ec41a815281e70da487383a31fbe32141268fe31ec6105444c4071851203bc7f3903d1c9a3ce42ca8077035e020c6ed802701ca337c17b830701e63f6430581471ec601c42fd83cb1f9e00742cc8d3d04161f1432586b30d5a1db42a4830881e7009c20791fd015a01842078d570f9242043e280831e7201dc52786a121d231e412385ce81df00247e280ef05463f8a077c0e100cf019c05840e1800e0bd2038c2711fbe321420c92dd0199019e0048fc500ce41bc56c8fd90f8a3d8c38f860f01c2001c5f68071070a3c4c19d85691f9d019e06280671bb600247e28e4d006a4bac7f38fdf058e0dbc2cc8fcf0f8a1fcc1fa40838a6e3f9a033c0f3018a3f149f88f91000641bc3e287f311d2109c3e7873b0eba00a402f841305fa243c0778605027e3c4c0d680430e3a020c033833b003a455c726807907663f4a041c0831c9903ce7f382cd0052104c06285f9048603cc3ad885910d20e8c7f142cd81823e42163c00906c90a8e7f38e4d14ee3ce212ac6fd0611087e8ef8f6283a3074436884570315029e59a80a6840b30f4992834d1fd507fe23c85da837b10642354137803e004c5c04133800e44b4a19908c824f001c1064109816e08eca0484528177081c8a08a8705320a3c33b82ff04b20804816914115de0f4493040b9a5d64dc205bd0370161027604e8d83083a378a05aceed083247ea04ec4191b1101562f792c0804300bc32a400780420f5c1e9847f00aa02dc093820500aa04cc1478109016e02ec1e983c304aa027482e80b9015204dc09d91e5016a087c0bd8006826f081402a8133051e008408480b701760f4c1e18255089e0f5c1ec80510cf64f240d041338042042402a8205016e02ec1e983c304aa027482e83d707b2045c1b98191088e0a8c0ff81bd021a04dc099882b261107fe04e802107b20f5c02a80bb016e04241e183d306e6111c0ff91e5016a487416c84df20590a8e0c88b3503da01cc218812d058d095613883731389087e010809d07b2461c483864f067a1aa410f410987a60424010403d81d602c2010c055016e049c12a81ff017602dc102805520ba0f6401082a308520b3478689c5007a0b8448382da854741740108255017602dc04e820500aa0a3c8fb83d307860a8c10e840121c50b3633f8f0d0851008605d809d040a01541eb83d91436144c04485b913d6142c17382cd00410b9e28f915d00d90b3602a8089059a47940de42cd80aa02240de83d30ac209540ff80bb016e081402a83d915f219fc1478ffd016a087212ac09d040a015482e914104aa479428f82e70ac20b32173c3d91436144c2dc805501120f5c04e92170bc221443e082e713d50b3604e8055040a41748a0825523ca147c05d87af040a0154044809d20ba0f5c05c83d326522c0a12ac20520ba450402a8089013a01b40de41e7821a02c20dec05500e608141eb80b102d6311c1e181bc839705ac4328c4681a74d948e9409d81a6081402a89c51a3a034c138805507ae0274384923d047e19f445f84770786095204ec0d300aa0272069c3c301a506f602a807307a6417488c920705d212ac22789f90f7e0e949a7865c81eb450433b8e5481a74e6402a80730d9212ac1e980f5040a21940288c47053202c491e80d315c503d602a83d72732068410283d700aa4e6414c923d188a05ac07a41a180e60cfc0b5d31f143104a623f8498824f00e42a540df959a2afa04ec2051e19015600183d301be01549be905d01720f642c68127013a215c81084990786334204ec3d70139049e1eb847f01bf01540f392b280ab07fc06f805502d6049c4d4907112ed049e094816b024e16e402a83d7040a4cb406f83d30786068496691c50aea48a450341a184f212ac4c381a10bc6467c46b837f1e2e46a45cb89c883431e442ba808a82d704a402a83d7040a4cb409380df02d627dc1e983c312fe12f42dc870309ee4b3440d81d50aea42b465a8afa82d708144cb412987a601541eb8205265a049c06f8129011605ac1ef831682d725fc25e84bb162904a606f81270e0601541eb8205265a13dc410884b10ca0c043268996824f037c1ec820500aa049c4f983d921624712093c3d9228e262a06fc20507ae27c41eb8a3301be01541eb898905d60f4c1e187bd1402142450640df87b20f5c51740d387b221944f389e913e615d422e85b70685026e8d482b51385015602a8163073e0f4c9cc80d30136479405c813b20ba0f5c05482cd01be165c0019297191605ac00093f30e8e)) (q (ReplayFast.packedGroup 6 0x1c4314373800e13a21b7c00726710dae003881086cb001c9d04347800e25721a0c0070ef90cf600387788673001c4844335800e1a4a18bc0071f510c260038e228603001c88342fd800e3032037c00700dd0bee003933e85eb001c93c42e9800e4c8a173c00718e10b9600383e08357001c0d542e1800e24b216dc00712690b66003887e85af001c43e42cd800e2232163c00711150abe00389468547001c4a54289800e248213dc0071299094e0038924848f001c4a24243800e24aa11fc00712a908f600389388473001c4b84237800e254a10fc00712510836003896a83d7001c4ab41cd800e257a0d0c007123d0656003893a8317001c4994153800e24ba0a3c007124504de00389368267001c49f4105800e247207bc00712e903ce003892681df001c4ac40e5800e258a069c00712610336003895a8197191c47f40c58062076401b405180a212140d040a38c0644ac7834075a50e2b3a034c4e109dd019e16b83bf0735010e7c986a11c7900de6ee800b8016373c0608dbf009200c42878dd70cce00dc6ec86c90cfe2cba01bc137001700dc00584250162130406540379bba00dc6ec86c90d6e287a01bcd6f001637746ab87cf0e8e00bc1cf8dd3008600dc05840438006094c03940379ade37746ab87c50fa20e7c6e9807927b212043e68ad9006e36cc2fc80d2806f002c6ee8049006214d417b8ad91b6604fc6c981ad0a8e019c3b3400b8016375c02480311ade00bc20c80370f92420429a8da31bba0314845400b80d2002c03a84fb019a010c05140cd819a109405840cd807240cc065c40f1ba901d600580691b7e376402480310a6a35bc330841f10d61f2c41980cd1b66282c05891290486291a005c069009200c429a8d6f046a01d412680b1084a032c8948f4d00160c7a065c4fb009200c41cf8dd30196244a03ac1b300d236cc03a840f1baa413409e4075846a01d46df40438086032e6b7807901963772051c049006214d48678d6e80eb35bc02480310a6a198492d83db10b101a66df8049006214d46b78069016201d45058db301ca08d4051866124b637642e5885881cb01a40588a0b1b6601d40728dbe814701240188661016200e405190551b66039611c89b4814735bc0178049006214d41838235049a36cc2fd925b213a214c19d80a30fe649841728dd480eb01a40588039027601240188535060e35bc207841f1baa37648ec80a302ae05646cd826920b601d41d54069827601240188535060e35bc072816300d210446ea80a3073e4f046e9406981ca058c27d844f1b7e01240188661048601a44df8ac91a021a7a034c13d1b7e35bc024803122aa08840348a1b1b4603146ee40cb8b261f143e487d121020e345cc8481080d028e19d9263003901262f780a30092032c1ba86770ce24e1c6df80f30111032e024804f014643ac873853f000e032c6cc93870b12154407b811115e200f2065cdd70092194c0518d6f21d602c48738dcf21b6005419d835f1ba237746ac87c50e3e07346d988d10196364c09f8dbf0486344a065c33b1bae246c6ea860f220101260518d6f21ce373c86d80150a7e4814895858d0b0e0ab45588dd11b260cec2a18dd7009237746ac87c50e3e246c193929b1ba9028e2b08b8b046a000c6df80ef0bae04146eb8d6f1bba368c3318595014648146378dd106760dac6e7802f1ab2032c43a87c50bea17dc37b9053061216e46a440a3826604146d180031b7e37746b7853f01de175c8c681b31bae001c02792b3041a044499c934b03d2028c11b8d49232e46a43bf8dd10d6e1f346ec8d59026f0e8c6e74133820a368c6ee8d6f1bae03bc2eb853f000e29b4976836b06be013c6e78dd112220832082c0ef0bae0dd46cc8ab1270e013c33880f3000636fc0038111030e1be2079c90d1b9e109420f840f0162376421e8dd481df000c6df853f000e17bc6b78ddd0a6e03cc0778375230e0ce49c288810c9e013c6e88543041a044417c81e9026e13446d181b3030e2d748a286f90c2e46a2077cddd1ade375c0d98da30b2a03bc8648dce81e737746b785ef0a7e29b41b583751b46373c6eb859501df10645c240d3a3be3752062c5310b2a06bc2ba85650ae6031407180d31b9d03162fd8db30aea14c403b8595018a030409f8dcf1b2600bc2cc8875075600843e28687032a414c6a48a4303d618c408e40c58ae615942ba853100ee16546df81d501a6373c01780c50b3221d41d587850f8a1e9482990291485034e29890e7046a0e7406940e385ee43ec2cc40d38746374c17d8da30b2a06bc6ec86b707ee038c83988e11baa108c2f98481222e02c2062c5310aea17642cc802110ba4fba061c3411ede3d9c1a38db4815302a410389e6815302a41ea8a008153030c8e9844f015213b406980c50315034e061921923a5030e05482df04e240842f78647047d02a627682df0152408406940a9940e13b416f8647015209c48f185ef255e113c9ad8477056a4bbc4ed40a98e0e281c43284b90bae0f040618b23015214ac43284b90c9103162f7864517ed00f6039803c8187280c1ec8964815b30bc157408382461cf2038c6b70d922a0a033c59300870e7c6e9403181063f8c0188f91000e000c021849b00cd010e0418fe31fce39340388fc5005e376c021932909f60e7c7e980ad0e8e019493940439c9a) (ReplayFast.packedGroup 6 0x2a205dc8a91a7502a629c90851099022e4518266803f002c51d40198766130a005c3d10bde006400f800b040e215a00cc01900160f541904021921a126200fd17d0152243400c83c119a2007a00cc0030bde00641e0800b07aa00848ab857f08fe4da2010c0190152439c8be801f80160f54094401980160a548be8201082d002e10385ef0e2245f4005890d07920804194400b801645f49cc85ef0bd21c441ea85d704e20304001828f0152006400e880d1a2e0d1484486b901be1eb441d823b02a2414c0618a430536092a00cc00b00060a3c05480c104e245f41e083d50afe455c6a98a0b21ca02ec0b183ef0956006499a8037057e27aa00cc3c10006002c147857f2732455c6a98a0b0182439405d8a1e801717bc005917d078215fc2eb80b7040200648739159015220340a8801d1a2e165403b810d0536290c3bf90530e8a20ec5d385a9198e14bc86240198bde0804388800b00060ca2005c00b015245f400c90e7051e0f2200cd17d0031002e8be800b0033000c7a3400ba2fa00842f785e90e220f5487383c90cde02dc00c808b1c2a007c005408b9f92043200cc5ef22fa439c01083c90e2217a405b866f07820e9416e8018803f404c1a680308033439c1d2917d079209c422783d50bae022c0868309149641d403291d3073606fc0098019003e08146f28e051aea380c64780fd069d022e70a901300623c448138a770e55008605b85ef0cfe000c38886790c8210148be83c11bea126413890030dae42fc045865307aa175c561820122e200c4817872b07b2387c60f900b004202147e6408b992617bc2558799078237d42f7840509320f54045440581822c421fdc457140d0f6653090bd14e10e36290851b16e106b62ce81ac8717024c059436780ca04da165c2cb03f50d869f0906a869f0d34017803726e21ae41c54313872a0c4a10bc21720550c0e01b80311f1e02c40b48fd6849311bc1df94028463013c093420b98ea4bfa0d6c14d041638fc0d6823117da3c148be83d1079e0ddc7d0804706c23e541bc8f9f067600d43fe854d0492109c5f08df707f61cd493f84030faa15cc24087e5151644d47ce839f1f2d0926023867f0b8908c60a6917d06f20ddc33f83cf008e0d8401a85c50ffa15345f083fb25fe100c36c86e1251906b68be8377035a0e7c5f683bd07a20d8401a82310ffa15345f092ff190e1ba42b5836e835b3e847cb83a50b26133c8be83791f3e0ddc7d0853106c23e542a282f9067600d45f68f05035a08c421387350fa620a42f992e10ffa153436c86e904922f82118cbed22fa0f441e78377008e0de401a85c5253a34042a6836e841700240a6cdcd1ada05346e2823104160cfa0a6c14d073a3702118c14d1b820c0c1188a0b1b6108c60a68dc10a8217ec11890411b9508c60a68dc1074637242878047082a315c2c9862704622152181c39d1b8905360a68dcc846342048258036829b0c1c6d0814d04620cfa0a6cd6d1b82053401b4231941636c40638036841710b401b41bd8cbe312c40181bc83970dfc35a41b1981e4b7c369913081eb02dc4df40eb8e124a3205cd35b143102de05b836710da31ec027866b024d02de00180eb117e34745fb83690d920e7c9cc80eb1a3a22fc5fb8c431ace4d240e58211016e01cc05c40b7846203ac45f81cb14be13941088c431ace4d2468e8bf7185e0cec355939900e625e467480f5016e05241ae820b1e6a3a5c7628ec7036217ec2c985328417103c76e8ee90b26082a118c0eb188622fc0e58a5f1ace4d24272821102124e6403941cb81d60f449cc80eb1a3a22fc5fb8473188630bc0398127150e0a3c6b3934904e21b2425586970d3a1c24464835d06d2072c18180b1188a2194571838d01ea0bfc6749371047628b4a0484d081d7310c34b86990c3603ac36b857b009e366400382e481d70d3c075804f09be049a075c23114be13949cc86c9069e01cc8be87091192186c95a82e507460e7c2ab821107b211f401e80eb047635f475181d71ce50f668be83f5006e4dc421f89b102a2203406380c284634e643648c43185e0f84138834f00e645f4384861b09561a5c34e8d1d051e049c23b8117080a0b941d181cb046202c423e8c4510ca26ba1a7d2b506ce081c14780a904e20d3c364939900e645f438488c90c3612ac621869d0746072c0588cc7188a0f6421f80bb15c5137e33b866a89a33b247688ec51d2e1804742443d887a0332263c70323b5130603982fd016112d63a7864285630ac415e8a5889370ac415e897c87b31b249e1836682f305e41ec40ed858203b2210c2710ae105162108144849f12d497a422d849e08b21fcc27107f1017602e814a82cf282c0b3447d82e6114c018834d006d115e032823c88871d3c8b6443d87ca03ba139d07f04e510a66db8adc884723ec12b441d81ae482220dd13b0899105e8ac90e707910a5e2e2829688232b0c01e440783ee049a165c4c705951016522803c800f001c9a5407b800e01ea053c007014d0fde003857887eb001c2e14181800e06021f7c0070c7d0f8600384fc87bf001c2fe40db800e036a1edc007216d0f66003841a87af001c97843d3800e154a1b1c00706c50d260038348832f001c0cb43cb800e19220c2c007030903c600380f08223001c08840bf800e02fa1e1c00718310ee6003859a871b)))) (q (q (q (ReplayFast.packedGroup 6 0x14082845f0c46295489f803505ea235c129420b841608f434d84cd21ae03cc16d861b01d604dc0c5821d077a0f74121421d841608f430d818b0d360014082821f099a03ac86b813701e6118c95882e108fe094c25d82b31fb9082e10e818b079e0b6c10e818b077e090c2db8005020a087c105803b01e60b042ba918e841708740c583bf0486001408282db026e1d4c42887c105d6082a10ec005020a41c4105c1fd01e500161058005042702dc11e4005800a00d431282e08417001401a81370c460b820cac2db03fa19340d0417b8c3e04da002c005273208f2002c17b05c200140ca417b85c2001430d823d02f611940cf4005a73208f416d93c5026e1bf432d81fd01a60684170868b096615cc2dc820b09a64ffc86c8c27028e09c4227800484170b6c0c5845f068508261958ace82f705ec0cfc61d026d05ee355817b02a61c4c1df8243079e087c18d84d3034a058c26592b901a60cc41f28fca832b05ec07985c9031505ee07982cf05b61bdc15a825302f6062c1b284b9032a090c27b88650b6e14a440d8271259a1ac40a785610cb204dc0ccc12b015906560bd818b097203cc15a8253057e00d42e08147077a0b9c13c848482f703cc15a924104a5041e1d180e681eb41ac55e8d02806b00d430d80f5135e00ec4df92f9138103d607a8289033600d41e08705077e0f0414489b1148226ca07ac3cf006901ae31c806a806b26d44dd80f5033226bc01a8f0d10c903d607a8199135e00d44dd80b702f60a8c43291c5056a041c157417b806a26ec1e08199135e067c86a88270f82149486180f5016e05ec083c271242a27140b38c2f2276365c6d4853f09c103d601a89bb078206644d7819f21aa209c3e080f5032a430c2929067016e041a0ccc1fd0332264205fc1a30d1d00d607a89bb095612e42568035043a082a01ac209137612b425c80f5078226bc05f8195149a29249ad88830d3603ac9588034817f26ec1e0939905460dc405f837f071e18bc563419981ea26ec0cc84ab095a14ac109821da1ae1a6c9cc8a48842714ac4dd8199097203d4105ca4d0cb60dc2104c9bb08be26fc25c80b71381066614483c1088626ea07ac289137612ec07a84b5078103d64c880f503fa26bc4dd8199078212ec86a88270f8204ec1048107218508264d782eb054503d610480f480c301841c54209937606641e084bb21aa208442583c1246a157c2da85b30c3a1854310889d113641ca0fcc63904fa15cc33441ad88be147a0d4c3bd0a4102fe267812d02c6128c35183a480f700240a6406780d2053201dc03b21b1014e0c3805304d900ee1468211017e309c96292eb08de19bc33b83bf0076019c2b588d50c3603048ab8533110e10a2033c56b00e500ee1df8c2703521c640d68ad7166a019c03d803b152506b661392eb03521c6430d8073035a0fd4250835903f2036a0d6c073035a12841ff924b07f906b631283fa817f186c26484d30d121c6405f81ad077e14bc322804f237106b630d84c909a61a242379260817f186c26484d30d1245f41468073042213ec1d1809d017e00f40c0c08b093102fe8be828d009e14ec05f410f8586260205fc3f513020b0c50340a9807203fa045c04f18dd01a6004917c80573e147c98f2b005602a202fc27104e500d6140849b056626b2006c27d069e051c1d4899280130ddc01a805f030200245f6800d04224d54088400d806a1ff41c2837700be2fb4006808b04a22d3c5f0800900d202d61e781fe811715343fe8bed001a00d402f81810012465428e808b045e22cc37482110221022e0be89b480bf00241088a8680130034004803506ee052c8a0805f021e14742a69185017d017e006837700124504305803500be2fb43fe92d30115017e00491f700be06b41209141128204f48c58ca5016a19844df400d9416002401a837717da0e143fe854d01c200cc00690771bda2d8c00181b50426082c86c8d0117aa15ac0d186d9089607fc10e82090cc9082e093836f08161b6c288929d041648cc14b453b87461262299c4fb0cd914be10a94030dad14ae0f48126880f1b1401b400b8016101a051c00b014514860058a0280f7002c03d40078016001a1f9c00b07e5111e00584468a3f002c50d451b801619ea06dc00b01b50f6e00583da841f002c10740e9801603a21e9c00b07a514560058d5c888b002c222436380160d8a1a4c00b0691065e00581968a27002c976418580160612088c00b02210f1e00583c68787002c1e143b980160ee20a1c00b02851446005918c86df002c1b7450f80162c12285c00b2161116600584588a13002c2e345058016173227ec00b246113a6005890689cb002c99342ad80160ab2270c00b0b09137e00587e889a3002c93f448380164e1a22bc00b265510fe0058b5285cb002c17242db80160b6a216c00b13c1105e0058aa0882b002c4d2440580162c2a1f7c00b141d0f660058a3487ab002c54443d1801628ba0e6c00b03990f260058a6a8783002c4de43b380162b9a1cdc00b14490d3e00589d2869b002c4c5434580162c5a190c00b154903de00580f68613002c45c42dd80162d9a14dc00b1175099e0058b688497002c4794231801627ca103c00b151d08160058a368403002c59041bf80162daa093c00b024d04a635c803081fb002c9c3848281bf002c11840a98b2a) (ReplayFast.packedGroup 6 0x1944f3406f807e00b40798236807f00b40ae809d007e01bc4fb80ab02660d940e684cf077a08fc2db919d03b207ac25c8625028e390a055c15d007e137c04e83f7031501be4fb815d007e01bc8e584bd077a04ec26f8213206205b48c9406f8276049c1de806e807f049c1de809d007e4cb40f4802d0902057426f84f910361fb403780ab12fe27dc11889e9235612f48e183b106fe410c89a8bc3054a1f8c4ec87d327fa21145ff925480df0274996815d039a04cc18b823f0b6e470c0be92ce807f00b4240815d09be027409d803f06ca0b3416381cd01ca4ac413d82d10d1a0ef4000823f0e7a13e42db91c30e3e1f4440d919d029e16942d191350fda15943b6943f075900fe09d80270902137c118818b033a16dc90591c3007e44d2016c15d00de07e4093815d09be01bc4a7819d005a13e4410874b0166023c0718a610792298c81d85d306320682071c231013a0b94037815d09be067427c88210e96133c8be8127025a02cc0b7808f103e1fec2e991af02aa0f8c18c903b086a281c57f843b026901be016815d09be03940998127039a0b1c0ae8129013a4ac413d806f0676133c1de8365047e13e42db91c3103646740f985a50b4615940c6837708e2054c0f580ef097218ec6ba80e3073a37920c6c15d00d237f425c81ea80df073411b8575046e0d9410587de805b057426f809d00de00b40e680e5211e2084425818d046e15d43ef864d0632065c123418d82ba00b4072908f1042212c0e6809d00de049c1de823f0b6e470c471817d83d607342b280e50b4a07a4166817d054a08240c6402d82ba137c4a7809d00de13e4410874b016602540168201161a2a8c1c783bd0d96281c18c85750fbd00b60ae802d03f3137c0fc4213a5622b820fcc94f03170ef44f4402d813a01bc0ae84df09f220843a580b3012a05b40578061103a42a440f87dd03f200b40c5857506a2105c105c319032d062e290856d0aca2bf4476813b25622b7c35f8209054900b60ae84bd010a04ec17b8535031615d4475830d15fa1f140168bb325621b120c5c15d049618f40c541f982ba12f426f809d00de13e4410874b016602544a781f905ca01bc27c88210e9602cc047815506321f7c4f342098c2e2d720fcc5b1258e10142e98416834302740aa82e4833f02dc094415d813a27c2095c037155e04ac15482591c3904a604e89f1046202749ae89f5000a229445389eb04ae15cc4108c0f109616cc2da86150c3a18848399234813b02741e789e701e70194079409d825202740fc819f083e27aa04ec3cf22fa0684094819f013a0c1c0ae8713077e13ec24c86d7042902761e7917d099204a40cf830709d202741fe84fb041102762648129033e0f3c04e89ea83f308c40d085750252067c1e7917d1c0613a470281f908de37f420c89ea83f30c1c30d81f1162a1a9457b84250492441465841f18d7200da0d0c3cf13cd02762378307013a057437a84e9222d04a64fa83cf22fa0f3c2878c6f0c361b040a693210252381a0cfc3cf121a06840f8819f013a27aa0f8c19f079e07c427481f924a6082c2649116841706840cf81f924a60e8c104c58b13d507e61e781f1256e068427f8de50c3637a435b89f683e307c40d2819f09fe07e4060867e83f3068411883cf0c36379c6f28575140e298425b8b012562101a0f8c3cf046206840cf92530746379c2ba89e683430f3c8be419f879e279c1188575089e067c1aa87dd10920efc81c85b713d1067e30d89f6832b160446c85d10b41062e95883b282fb4ac413d417b8e0613b413891d306d6219422787bf09561fc43648987074a0e3c9fe837f079a46443068b3d20e229d20bcc17909b505c61de8a1082d300141a58a0c82a70da41d24147800600d208fc0691b3d04762f882e4820b30bc2d08c1a81a705f406940ed9c3a0b92075c2410189034e09e803481330e3c172407d930e13642e281ff203a408c77581691bf901ae51c861b1461001603e80d301d60b84076861b0e2608f43128035000a0f8c1f28153077e191423783f100061a02002c0ed0c3608f403580f3000a026403e80d3020a047c2d6917281db062c075806b01e600140829071042503ae03580eb047a186c0c582e1026e01ac0798099085503ae09b80f3000a01f40698105033e03b4175406b85c203ac11e806b031600ec0cf406b80fa034c17080eb047a0b6c0028105066a47bc3128153006a047412981fd02e206840a382d50b7205ec09b845f00d505ee16d81a10b7202640028105009e1c541dc88db043e15d4967411d81d608f40028105066a063a075c07d01a6001408282db0c3602dc0c5833d026e188c481845f006a207c410885f109607e40a3828702e206541299189043e1fe4121820902a5026603e80d3000a041425884b70316186c11e407d85b603ac11e86f7041606842dc8481000a041416b82d9043a062c0bd8035045e03cc07882c105d6351444487bf0f6e16942d187f1215a1e8c1df8243013207c48ea807d25624744129868703e617fc08e422f85b600ec09b93ff0b761e6c0a3417b800a03ac11e821d03160b6c10581a102f603cc078827f0cae0f3c10f417b807605ea10ec0eb047a00140828335031e4ac4129418fa41e2074854881b0f4612f43b09029227a063c01a40eb8c36062c34d84cd01d6435c17080f3026e)) (q (ReplayFast.packedGroup 6 0x29e12080348143345c40680c302a20a7400e406ba1ce00e4021806b01420efc8ec83a50726169c23b40a185ca140c249406b8d92010c862851d007247640358a0701921b04177829503fa0284816847a81432d2495d4043807201cc021812703460ef405340438072040c0688167141601cc8ec90e7006a113c0fe83cf07f200048e980430d820a3c05b8a1901962b949b68635083e3052021c13b27322b940678f8b00863caa04ec2c30189025e0a68af710e502161ae811c810711bc23987130c36140c04184cb077e0cc2041c83d077e4d7a00fc065003e01ac3418083003e186c01680e9000a0f640cd8a41077e2842041c33b22fa007c30d808304e2436401b802d00424c84160825a810701ac19d917d00060532035c065067645f401b801f09da31bc2848e0701061ae40354083806a007c30d80830c3e0812041c33b003e45f40328083029a0a64284861b25f207f44d487752751020e00f827121b23c3202dc155159d007e00f85770676016c032c0650009016e637917d26ca4eba00fc311003e049c02d8575067631bc8be8367275d016e133832101ee0254032819d01661d2c410844509e61c3c25586c70d360b742589399040d007e02d826703fa00b400f91d280b70cec041805b03fa03b476b81b90aea4b7c40f8771000a01940ee408383fa0f7c518405b8aea016c0fe812880b71c1417691d3063a1eec11c8b430ee201940ef8e1c805f009c2ca90f4804300bc040827100b6007c42b8301204215d4041802120fe41ac84991de804345f463791a70041020e8be8c6f25a211540328dfe80b700bc0408ad708fd00be040802d04fe00d413880f901f6215c017847f08f60694265865125a2045c567805b0aba230c050402f810224340408c6f005a45f4810801f0602066c42b827109320c6466883bf1dae4d940174081812e00b413f8035010a03ec42b8271010237b45b1812700d2282c0da84c304d647340a181c30722119a040c097005a09fc01a808510ae020c13880e1024e03ec07c87a10862044c4518081141606d42aa843307422d8204bc02d04fe00d40428857010611e427d80fb024e069485d837703860d746f54085805a09fc01a8083010a024656b8478810b00b413f803502c613bc041813d07463fda041c27110ae41fc011846d01ea477c5059092804741fc111906b1a560cbc50581b302c6008c6a6918280df4244016403f85ce13b40e8917d07964d9405b8c6b007e1aec01b403f805a219486182710112455415a92ef13b900b64f5803f02ba001404e81290002067c0168231095a45b440d880b0fda113c68389f700de25fc1de87a913d20f8c1d88319280d00fe0ae80050002067c0168231095a45b4410884b0e96206c40587ed033a137c09d89f700de22941de89e90762073c5e191ed212e00fc917402d84620574002819f0002113c094809d010627dc0428b0f099e0e54683806f005a0ef4252874913d223643f6919106fe129c1d280c121e102160ae819f13ee00140ce84df0972021427b4083833e27dc0ae800501060216410874b005b00040ae802d00dd020e8b6920f09722992037d0a513cd00b60ae8005077a27a42db89eb0972507c0ae8005033a067c26f84f710361fb4030809d0002341c213833b077a27a48c891ed17860ec489a856520a20c9a000c19f13ee00b400089ee805f019481d4001800200bc4bf403f8706018c037402f93d6057426f809d00024cb40168a6709ea206c40591a506fe1ea400288210e961fb484f83eb046222948e4802f13da27a44cb86cb06320cac4f380f3207500be8f6894f17860ec41c1808507d90006017813b005a057426f809d0462024416682c701ca03341a384f1103620843f6880b109600fc04b83bd047e16dc1c183810bbe238c2b2812703d202ac04181eb0c2e1dac88a874700023892041c36907460db41e18e691bfa40340008027010502ae048809d0252057426f813b005e08c4072802d019a0d1c278881b0fda202c04b830703d60cec1de823f07062084425803f075616dc471856503d202ac8b983e9087a44542388e28815707ac08d812504f60aa43058a0b19d1025e8d1816d23560ef411f409193ee00b40ae9393005a27bc118815d09be00bc0ae83bd0122025c4f4409184ae206c40587ed033a04ec211903100c622944f4862f23862f0c1d8838300df020c932402f93ce027409d802d02ba00bc27e834719fa095c2ba8065103e208421187dd0e96212c048835501560ebc9cd402f93ce04ec016815d09be13c440f88210fba1fec3a5884b00de0d1458c80cd11de23c42ba803f033a0194520806101564674211903b06aa1b4c2da8091005e0c7c8e787250e7a0f9c9e3406f82ba0d040ae84df09e22084425874b13ce04ec03780ab039a193412380f3013a07342ba815d20760c641a48d751cd2040473640ab80ca02ba037c15d09be13c4410874b1036202c40f87dd00de073410080650d16425c0598405011e05b404a8091091a122c20b837f0ba60eec18c835306a215bc207831e80df057426f84f11042212c40d880b0aea4e6c8ce85b700de0b3416380e5000200fc39e87d10c9644b424383e903d501be2ba919d0b6616dc2788821109619cc40f87dd00ca108c1aa816d012212348e7837b0b1d00fe2b685a50bb900b6016803f00de) (ReplayFast.packedGroup 6 0xcec40d90ad103e217c3fd865309da0e6c31b8d43196a21740f785bd0b7e01dc08085f901fe0da4a0890be820318dc9ab8437064a042c39040ff8ece233c396810b0871023607b865309da1344046800500b602542f680f701963ab4023881b104242b43a580b303a632d40d483ee811b001407b86ff00b6032c13880ff07de0404756894f103642b43f68cb51e8646ec0eb834f06320234695839a820303dc0d640ff81ee001402d80950bda06a207bc57300b616e4065919d09aa4a1203ac28700e903ce110887b02fe0aa2077c199025e049c0d983db0109037e0fe805a80eb01d463040ad816e06d486c8d0103fa1c548518175015a016c10880df01db0d344c4898f2426001206fc21100b601a407682bb1466031425f80df073e3e3a06fc71501bd03b60029211040a0c24216829b0c79037e463810481272fc433f404d809a001203cc2b52185016e02d80b71352049c02d803b13461c5406f899d00f2113c22893ed133d01e60778065133200140318415024e016c01d89a3133a12e48b688210e96206c40587ed0196024c2d18897016e03b44cd91ed0c5e2f0c1d8837f00f2048c39e883b24ca04ec0c7904b132a4ac426c81531fb903b6077806501d903be049806903e103b61de89988127049c02d803b1346032c04989771a024f1432d828b006a03544d091031329024e0028415024e016c01d89a3019612f466191810aea16dc049899881ab035450e405b80b6269a06fc05b01be269a071c28d0069023e9e2803480b7016c04789a300ca0f3c4cc408f824e023c4d480e3097a12bc4bb865b1341038e02d80e30009023e0028127273225dc07684ab0962023a076c05b01c7105403289990ae62f0c049c3bd1335023e86b869b1341016e329805b003e266202dc0e31346194c47c8415000a225c065833b01da0e9c2b980e304ae303c21181b1103e208436985b10b6616d4047816f012609c400687fb1096177429b805b133e47c477d843680b70cac02d40ed882a15cc07189a3000a13744cd400d801a4a62072c653003e1482071c0e3006a187c30d89a881c71a0c09340e1899a18ca068c0c102f2279426d40cf81824502066c24d0142047c6c880c50b2a3524829883b2095032e0ce8004817f117401f40af877a0e948b789c88157025481f89d4815316e485688470d5e238c5184053a1d603ec01582ad085e01a429f85130542115c12693990286153c2a880af21b2068c6f580890cca048402991050c5a1ae480f4053a2420cb402992e08113011c0ff873722420cb4029c48f268500ae1e7804f024e00ac0fa80ab011206ac0f680a88057013c1ba942b26aa031c2178379015602dc02980bf079e00aa063d351022100ae06383cd01920534306802a818f00b49a991a920e23c5a05fc05306ea02ac1e7804f016e049ca159355095602fc2179353008e049c05b84e326623e14061c419143102fe0168865238a138c04d40538156013c09380890afa1604323805307e6102c46c822500e502ae0558089009e0dd49aa80af824e43ac52d8110815702241af804f024e02dc2be858103ea1a448758039066e08a41ba83cf0156191c7aa93eb073e37b2055c42f279a16ac22d80ab008e032418540ab805a026c306842081130224217804f01a600b409381b306ea50ac1af83cf01563fdc50c80af074a0654255822522aa2192057c02d016e0e7c0b180a68157501c91190b3022a22b2044c37501a610bc2b0835f077a0f3c4688ff701120f1a053ca19143e41c44c24097862a0e8427540839efa3f7481280c71ea1017e17587bf0f6a1d9416084bf0d1650ec20991fe8097147c5ab8c33041900be4eb89d120e225ea001c3d904fa0d3a000c01d010606d401c805f079e000404b883d209a012c0178083079e000c23c40a1829a3c0c05081d71f723d5c0638f3081433c2477f80c71ded012e0418039000203fc068904d079e02dc68e930c805f30bc0d3400386ba4134238904904ee0a7c37086e90281000600e80030142049c04183bd03d2134c1b2844f0002133c26b815702b204ec04b804b0956282c15480a7004200ba053c01d036a282c07c80fb024e1e8423888c7185e4ae4088861104d2046482d855527060e64296402f829a121451986fb05da1edc00283d113be283451587a302d20ad4244802f2365028626984d700be04ec00e93c508f2282c83f815902ae07f41648479012e020c83f833b009635ac1b4839f217e0284052c0c502421ae46cf40a1a0120eac03b80791e59025e1ba8082810b120c6d481fa8107021409384fb003a020c45a843108ee11041a44083810a049c00e84fb0106007c05b84d905ca02941c78e1d072e294401c8332810b13ec041801f00be11dc045862a8107017c27d808308ee022c315847e8107017c27d84ab003a113c23b8083049a41fa041c00121fe1214500405f8006007602f84fb003a0d7402f8073003a11dc2208431076e0b9202fc0a1003a021400e835d003a020c039847b087611049448c810a02028469783a524820efc05f8ca70406295c02f8293012e07941e540a198720072035c29901960a3a021c2831a02478a00ec03923b2010c00e810301a213ec923401d8086439c875803900d201ac00e90f32576034405083f90506297c91f401da1ce43ac03480a7003a0a0c91f8cf523c5))) (q (q (ReplayFast.packedGroup 6 0x7f40338147001608d4560403d807a02dc30d800b08fe051c11a8073002607f40a3823505e200f405b82950182002c05b861b046a1b0c8578323243e017493a908716560184593403d8016051c503810f028e08d4005803c80cf00ec0338a008027002c0a38235002601fc00e806b0182058c23e813f09f6001c172407f8026002c0a3823504e201ac06086c1005a049c147939900ca240408082e509562194095406b8026002c0a39399140e00b415f80370c4a0f2a009c1470d8202dc016801300ca00dc15e82bf131d004e36080b70016051c11a8410801701a403f8013028e08d4035801d00160bbc90e913b15e2287417880c7210e127c0af8cf503fa06149a2809080ff004c0a3823500d60074005815b025a058c57882f105de159c09f84fb19ea11e405381f706ae071c03f40a7a05a0ef406d406b8016004c0a3823505de030401c837d043201ac05340398072040c28381fd0171029e1778235143a4874063822b06c23fdc108406b81820bc417782350ace452c85c855d0c12097412f8261032200e424e80cf0421002e0a3823500d60074227801304e20304578913b02c614340168127051e12ac24283cf0d8219d450c800b239a100417f400b824e0304005813f03860b4c43b810880d7004c0a38235014e1b04058803900d502c657883050221029e06083bd028e08d400983cf06fa42d4171802d279e09c40b184ab08a649d443280c2802703040588147046a029c00e8013018e0344145821102ca0bfa068c147002608d4053801d018e0a54068847921ca03d2068c147002602c411a80a7003a031c060846d08020bfc108404b8a3e012c2b98b5a8163051c11a80a7003a113c138802d079e1b0405b91d301a2292c05840d182d60bf428a8883188d01b611a806c817327941eb40a781720bbc0538147046a0342085c1bf05860f52053c0c1028e02e400980a7051608d420480c6814f051c00980a70172030411a82f105de031c089811502164ad485780dd13ca0612085c10b256250d208bca3305862622085c23502160f140c241158182004c19d803700623c3c80980670379044e0fe80b8818f181c063823b048a20949c740c7806e075c9c840b98026049c060800706fa031c86380390a321b0418280b91701031e01680a7095609c44328013028e08d4360828f0c8e02dc11a83050dae46e4063816b03cd029e0a38235014e0bbc08980d183fa0342089c0a7018218a2053c013028e08d40538299051e191c13740b9883a25a2053c02d00260cec0a3823504e20a6405b80c1000e0df418c80a7057e0af427282fb0ac629e2053c031016237ec7889027202614c40a24013828e08d405380b907c2044c17884fb03fa045485788c9027214640db8013002a17541de8372822b08d4089856704be0a2c0fe838d04c20bc408a84d909224c3208ac3bd08b1044e1f082350016049c14781f5079e097c0e181910d8202dc22384d9092e0b2a05cc147046a01cc060837d250e07f4060914b18a604fc0a380a709560cec138802d10ca1b0405b860723722ba401b8453037a49d2053c0b9028e08d42b3828b04be098406080a7003a1b240fe83cf261a182c0858429042102e609f80c1028e08d4053801d089e00b41e78113016e453c21480b882270f3c11a80c1003a113c13882350d92181c8a7842916aa15cc28f410b92e6018415c40a781820df494381fd0d82502c01680c1079e02dc0a580a6820b0f442b98a3082030cec08e849881d3452c10b40e590ca2862059c715065102be07482ec815b178c01b4075824e068c68090d9000211e40b0812d00e902661798d1d26750256156802b09d101de21682b50409000e00181fd00b6003451883a9026d019e093805b00c616e43818061019600149d98095239245b42558077109e211c3a687f1215a02cc42e903f03ae0304033828b0159019e1d281cb00cd01de030806300b6001403b812705be27ac909921114724e644c64077824e018c002805b0e0642842b080cb239245b425584ed04ae113c3cc80770f161d3404a80b30fe203041d2837f232202bc04c84c4815f001402d80cb0e0647248b684ab04ae113c3cc83bd1426484c10840ad815e271a03bc063000a016c38190a1248a032c8e4916d095602549d981270b72018442e903f03ae02cc3a487ed00d2030401b86bd074a0dfc8c88067016e0a2c4eb406782e22812031c12700c6016c0338077051a039401a407780ee018c778406780ee018c27684791a02040403380650a4200ac056851a820301dc975804f018a340405b8205069a0b0c07fc0ad006901de030812707b203fc1388077006a09d41a78c4f0056022a03bc27100ed03fe03083d9024e018c27680ff006a0a3421f804681ff049c03083d9016e081438a806300b603940338d0100ca0d3429082c30056313c878902f1e05039605b8205073613b4145834f244e1e7c411843f01964b9c28f408d806a01de02780ac80c701dc031852080ef016c002809500c20f64065806501661d2c410812705be02dc10290a52441018e03083d90c8a11c40938715009e19e2030c05b01961bfc07b808d089e13e440d8827215a1f040728c99005a018428f8623006a018c1de83ee80c732d47a181b918c20d3a030c00501961bfc22784f910421d2c04a80b300c6508c03083090536) (ReplayFast.packedGroup 6 0x1ef43e5806f100e11aa004c00104e2158401681470d8219dc0e08017004a002409f80db000e033c1b140098cee194c217833b24ea114c672853908320c3c158851f0f960454403817b08d5000603480190036068c0048001003a2d9401c40018032006c0d18009011e011c00590d901be2f5436c800d000201d423c8ded217615ac5b1832f0bce113428b82c4801b006400d808f0016002486c80df00fe01cca0a865b001a118405280a0801b01fc02380d122fe0e1c0ff938908ce020c062805109860ce400681208037002401980090042007400d800b0cfd008600c801b01c603fa00dc0090f56006400590d90012006c06f807f08c2014405080a505e61b240c9804a8037002c004803500b220f48248b2902060082004c0690036002c00c80091a02436406f80d300c245fc0538b6502b60df409691f280370064004805912da44ec578800b17aa1b64680941521b2006c13685e7014a07fa00dc00b0032002406a815b025a058c5ea86d91a02436406f917f23be4e2420d84788013002400d805700c3002c075807b067e091478140578032002c86c80df22fe006c06980b316ca029c1be826304ca036c986401b80d2006a025c4ab000a131c950401b8032006c0058d6b01fe037c86c80d5169e015c73c90bf00c202640608087009611e478786b91e390186332806280af002c00c801b01aa2d3c07f807321b20b7c1b4805700c2047c04b80871c92039c03886a680c3002c00c801b01aa2d3c07f82df00ae041c3324057831227aa00dc01901be45fc00590d905be0354059801b06fa11e402b91f301c206e402885b9000a27ac42e80a901da48440824057a2fe0084162894100ae2aaa00dc3690032002c86c80df01aa01cc02c801b016645fc1d180d108ce1b24200813100f9006e059917f00420b144a0801b00ae148c2ad844d046611e485784a900f9003637b806103aa074c00680a90155018e19d807b067e40243098f0280c316e416a90ef10ba1ac41da81e280a3018c1e8403581be006600c8013013e00d400e867e806b006400980510332006404f803500a20184239844f02c612ac05b8013005a14ac01e80e480a3027c0348019016e004c040844f08e602b430592b109b2261c0288241060502b606c810f01624d6c086409f80d2006405b801300b200b429580ad00fe19fc617844f00020f3c04f849505220da4077809b018903be19d807b00d6474c01440ad8a5600b4009801900d202dc056819902c612ac92f8061089e11c41e780e5018a165c06a84012615039619d807b00d6121401440ad8a5600b402c8013003201a405b833b006a020423883cf015a03cc05b92b1130e1364016810915de272c07240ad815a0f34062806a81030064030c0130cfd00d6009801906d219fa011c069018a018200cc0230102004c00c807b00464e6419d83cf06ca0ef4009802d0a562d94282806b0f7a0afc4258a13040a44bc51c4023803200f4078802d006a113c1e78022806b00640168013067601a40a68b650a5601ac15e80f100d20df418c83bd079e14143df87f1000a0d341d889828033006401a4039846a00e2059c1e9016501d601a81e900e9018e0f48062801b07a4006408581de00d202dc08500b5007611a801c81e703cc01a4043846a010a07bc1e901ed045611a84c0822708d41c44051846a0142087c23503cd043611a816a8023004402d410b83d20f4a084c40d0069040e0c1803482030adc02d40dd846a037207dc12f006903e601a822700b503d602d824f006903a602d8a5b0069036e11a90e481b308d408640d584a200d2068c1e92219033611a8282818f102c02d40c38f42016a060cc61006902ee8e6805a817307a417440b1846a311a057c8b10069029e0f4823522b1027e155805a8123437402d407f849a00d2039c1b50069019e04f805a80b306cc01a404781f600d2010c1e903910066034802d0032008402c401980320f3c1b2844f005a008e011850480534d9c5194023a3a628c444983d08033004c09381b5036600a4010802300e60084023814d027608d419f801920124b9450b4019a276296c0d981b52296459400c88c326060712011c013005200840238067049a03e41c380230142149c91d8403194237b41894067a4be00a6016802900b3096c42b828500b20312014c1b3036a004c033802900e70934050801986fa452c8b2801901d101ae71e802700e500a60338013029a06cc0da812703d200b419d833f005201cc03f8e1d00d635aa03fc37d0026049c0fb81f5229645942ae84e7079a186c23a81ab01762ae406c80e880e738f479580311f263e146a485312529019e009814d024e07a401680671c3a35ac78180cd00d70cfc0a48005131a0d349d1898280cf06e400980f1005a0e8c06486c9015e1eec3b881db00ce321451c40678a1615cc91c40618026053419f80291c7a3cac7c983a30b2a0a9c87a4059856648e49c589e2807b09fc016401380162e44009803d003e019401b828b0182018417882ef0016051c11a81fd01aa0a2c11a8059003a08b40b94059851600ec11a8101030219e4172822d076e0164218847c80c300f403080b7003d018601e8013028e08d4138801f00760a2c032803700ba15d40f085670ee2367442481fd00b606ec32689d080bb042c0fe8062807b00f49cc800b0026)) (q (ReplayFast.packedGroup 5 0x5340138d490efe1d143e685991f3e0e8c8878fb4800f01640398069000600140a68065000202dc0058a07005a14ac003859f0202002471e8f931e563e1c01381af1a920be4022877f04361f3405e859901863e1402d80930045002603282c1056a260492089da800f002c295802d000201a40018005029a019405b8a0700b2280400384831b52016c064836f01d212ac07d90bc800f00040348003000a0534032800b005a280405b8a070a421bdc1b587bf104614ac9078981010a2434937806a800b01a40018001000a001c53d80cd008602dc0458981013a281a003c001000a001c503861b016e408400480de800f016400280690006000400390d9021600b481090ff0c8e03cc4ed8011056a02bc062806700b5001e0028001000e037c00580099402148407b8a04800f00b4810821f21fe280407989db1dce01e425c803e800b01a4001801f00ca02dc01b8007007a340401d80df00ba001408b804d0e064eca003c06900ca00dc00f80b700060004005802d0a56001c00480e92482016c2ac809a8013007c005806900ca002401b400b80060232003c06900ca00dc00f80b700060004016852b04f2001c04280e90136002c0dc8029017e21e440f877103ba15d403b400b80e6000c06380f4801300b413c80b7079a4ac407989cf23523c5c02f89ca800f02dc1e680f3005d000e0008013085e01540458c6f0a562a1c66b814701fa003c02d80b724f61544048818715e24ed47fb806d07960122000c00b000611a40004003801a002400390d900160004015856101be0144289807f08c2001400181d30b7202a442e400d800e002c06f8009000e0004015851300fe118486c80510b720b54150845700b201cc9db80950ac20dd40298015001a0bcc38786c9032605dc107835b09564b343428a3115b6095200ac3750aa2153c01580890191003611e8a33019603dc9bc84c68017001c00480010056144c069842f06ea2d3c6c24007800e00042348001000e002401580d30a7e144c04a81c108ae00540888be7030e028a003c001001200ac003800b00e601649db8457054214ac07a811106de154442b818701ae4ba405a400b800200240158512800f0004004802b085e1584069807300b2144c9db852b000e03d407c8857187e2dd41b1400980120004027800106ea000400481470382144c17884570a7e335c9db82ef01be0f3c1de80b901ba49d488e84488013000466b800104e210bc2b0833b0012051c29f86c115e244ec93d86770afa14ac00580070176031c9798ff706c5002e0a386c10cee194c0e08025002e09c42178561037204fc0ed927508a61dcc29c8419061e) (q (ReplayFast.packedGroup 1 0x534016852b059e0afc71e8f931e5601ac7c2856108d2010419f400980d20534032852118de28142b980311f7239147988009021603dc500400980d2) (ReplayFast.packedGroup 0 0x1a40018005029a00040328009016e001c503800b1a02044a005cb6500d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29237 : (runProg 6 (evenMask 217) (s29237,get4 s29237 0) p29237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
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
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h12 h20 h58 h76 h82 h84 h86 h88 h94 h102 h104 h106 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29237 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R Z7761 u118 118),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5017 u12 12) u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2133 u106 106),Z6118,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2929 49),(R Z6876 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z3976 u12 12) u76 76),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1407,(R Z5176 u106 106),Z1407,Z1407⟩,⟨Z2295,(R Z6406 u94 94),Z2295,Z2295⟩,⟨Z3122,(R Z7070 u85 85),Z3122,Z3122⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4632,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5712,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u104 Z2497 104),Z6556,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3271 63),(R Z7321 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4911 u12 12) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1885,Z5968,Z1885,Z1885⟩,⟨Z2687,(R Z6737 u94 94),Z2687,Z2687⟩,⟨Z3525,(R Z7628 u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,Z7837,(R u65 Z32 65)⟩,⟨Z1262,(R (R Z5042 u12 12) u76 76),Z1262,Z1262⟩,⟨Z2154,Z6155,Z2154,Z2154⟩,⟨(R u58 Z2979 58),(R Z6922 u70 70),(R u58 Z2979 58),(R u58 Z2979 58)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4072 u12 12) u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1464,Z5461,Z1464,Z1464⟩,⟨Z2342,(R Z6444 u118 118),Z2342,Z2342⟩,⟨(R u127 Z3163 127),Z7103,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4737 u12 12) u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1786,Z5751,Z1786,Z1786⟩,⟨(R u113 Z2530 113),Z6592,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,(R Z7395 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4961 u12 12) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1955 102),Z6006,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6781 u85 85),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3579,(R Z7650 u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u58 Z1301 58),Z5103,(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2224,Z6255,Z2224,Z2224⟩,⟨(R u127 Z3045 127),(R Z6977 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4120 u12 12) u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1516,(R Z5544 u106 106),Z1516,Z1516⟩,⟨(R Z2369 u38 38),(R Z6488 u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z7125 u94 94),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z682,(R Z4761 u106 106),Z682,Z682⟩,⟨Z1822,Z5828,Z1822,Z1822⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6659,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3375,(R Z7449 u85 85),Z3375,Z3375⟩⟩,⟨⟨Z936,(R (R Z4978 u12 12) u76 76),Z936,Z936⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z6042 u70 70) u85 85),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z2826 63),Z6819,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3619,(R Z7692 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3861,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1376,Z5138,Z1376,Z1376⟩,⟨Z2256,(R Z6310 u85 85),Z2256,Z2256⟩,⟨(R u58 Z3086 58),(R Z7012 u70 70),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u65 Z452 65),Z4440,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1618,Z5655,Z1618,Z1618⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6522 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7150 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4857,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u104 Z1851 104),Z5858,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2647,(R Z6696 u118 118),Z2647,Z2647⟩,⟨Z3452,(R Z7584 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R Z4999 u12 12) u76 76),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R u104 Z2081 104),(R Z6080 u70 70),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6842,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3661,(R (R Z7725 u94 94) u118 118),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3732,Z7783,(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z5029 u12 12) u76 76) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u58 Z2139 58),(R Z6126 u94 94),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R u113 Z2953 113),(R (R Z6886 u70 70) u85 85),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4000,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1424,Z5187,Z1424,Z1424⟩,⟨Z2317,Z6411,Z2317,Z2317⟩,⟨(R u63 Z3126 63),(R Z7074 u85 85),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z512,(R Z4660 u106 106),Z512,Z512⟩,⟨(R Z1733 u38 38),Z5716,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2510 49),(R Z6562 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3291 127),(R Z7341 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4917 u12 12) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1893 u38 38),Z5984,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2696 u84 84),Z6743,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3540,(R Z7635 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1268,(R (R Z5046 u12 12) u76 76),Z1268,Z1268⟩,⟨Z2191,(R Z6161 u118 118),Z2191,Z2191⟩,⟨(R u58 Z2987 58),(R (R Z6941 u70 70) u85 85),(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨Z353,(R (R Z4080 u12 12) u76 76),Z353,Z353⟩,⟨(R (R Z1494 u85 85) u94 94),Z5521,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2347,Z6455,Z2347,Z2347⟩,⟨Z3175,Z7108,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4741 u12 12) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1791,(R Z5771 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2535 113),Z6607,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3323,(R Z7418 u85 85),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4965 u12 12) u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1989,Z6018,Z1989,Z1989⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6785 u85 85),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3596,Z7673,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z1316 82),Z5110,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2238,Z6272,Z2238,Z2238⟩,⟨(R u127 Z3056 127),(R (R Z6987 u70 70) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4180,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1525 u22 22),(R Z5568 u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u102 Z2376 102),(R Z6498 u94 94),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R (R (R Z3228 u94 94) u118 118) u122 122),Z7131,(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R (R Z3228 u94 94) u118 118) u122 122)⟩⟩,⟨⟨Z688,Z4815,Z688,Z688⟩,⟨Z1832,(R Z5841 u106 106),Z1832,Z1832⟩,⟨(R u49 Z2608 49),(R Z6668 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3392,(R Z7458 u85 85),Z3392,Z3392⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R Z4983 u12 12) u76 76),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 Z2064 104),(R Z6054 u70 70),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2841 127),Z6825,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3635,(R Z7697 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3874,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1389,Z5144,Z1389,Z1389⟩,⟨(R Z2267 u12 12),(R Z6318 u85 85),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3096,(R Z7027 u70 70),Z3096,Z3096⟩⟩,⟨⟨Z466,Z4468,Z466,Z466⟩,⟨Z1629,Z5662,Z1629,Z1629⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6528 u94 94) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7161 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4885 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1855 104),Z5869,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u20 Z2657 20),(R Z6713 u70 70),(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3462,Z7589,Z3462,Z3462⟩⟩,⟨⟨Z1129,(R (R Z5004 u12 12) u76 76),Z1129,Z1129⟩,⟨Z2089,(R Z6087 u70 70),Z2089,Z2089⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6846 u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3668,Z7736,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R Z7789 u118 118),(R u65 Z19 65)⟩,⟨Z1236,(R (R Z5034 u12 12) u76 76),Z1236,Z1236⟩,⟨Z2145,Z6131,Z2145,Z2145⟩,⟨(R Z2961 u122 122),(R Z6891 u70 70),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4024 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1442 u84 84),Z5191,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2327,Z6428,Z2327,Z2327⟩,⟨(R u63 Z3137 63),(R (R Z7080 u85 85) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4688,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1737 u38 38),(R Z5734 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2518 49),Z6572,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),(R Z7349 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4952 u12 12) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1900 102),(R Z5988 u94 94),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2700,(R Z6764 u85 85),Z2700,Z2700⟩,⟨Z3557,(R Z7640 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1286 u81 81),(R (R Z5052 u12 12) u76 76),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2205,(R Z6234 u85 85),Z2205,Z2205⟩,⟨(R u58 Z2991 58),(R Z6961 u70 70),(R u58 Z2991 58),(R u58 Z2991 58)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4096 u12 12) u76 76) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1501,Z5529,Z1501,Z1501⟩,⟨Z2352,Z6474,Z2352,Z2352⟩,⟨Z3186,Z7115,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4746 u12 12) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1812,Z5779,Z1812,Z1812⟩,⟨(R u49 Z2542 49),Z6615,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R Z7431 u85 85),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4969 u12 12) u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2002 u40 40),(R Z6023 u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2806,Z6806,Z2806,Z2806⟩,⟨Z3603,Z7679,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3832,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5120 u106 106),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2243,Z6282,Z2243,Z2243⟩,⟨(R u127 Z3063 127),(R Z6992 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4332,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5588,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2388 102),(R Z6504 u94 94),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3238 63),(R Z7135 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,Z4848,Z693,Z693⟩,⟨(R Z1840 u40 40),(R Z5846 u106 106),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2623 113),Z6680,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3403,(R Z7479 u85 85),Z3403,Z3403⟩⟩,⟨⟨(R Z969 u81 81),(R (R Z4987 u12 12) u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z6062 u70 70),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u127 Z2850 127),(R Z6830 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3642,(R Z7708 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3883,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1394,Z5153,Z1394,Z1394⟩,⟨Z2276,(R Z6332 u85 85),Z2276,Z2276⟩,⟨Z3114,(R (R Z7034 u70 70) u118 118),Z3114,Z3114⟩⟩,⟨⟨(R Z482 u12 12),Z4535,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u88 Z1650 88),Z5671,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2475 u40 40),Z6539,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3261 127),Z7167,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4899,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1859,(R Z5879 u70 70),Z1859,Z1859⟩,⟨Z2664,(R Z6721 u70 70),Z2664,Z2664⟩,⟨Z3510,(R Z7595 u118 118),Z3510,Z3510⟩⟩,⟨⟨(R Z1153 u24 24),(R (R Z5008 u12 12) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2099,(R Z6092 u70 70),Z2099,Z2099⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6853,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3686,Z7743,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z7808,(R u65 Z24 65)⟩,⟨Z1256,(R (R (R Z5038 u12 12) u76 76) u106 106),Z1256,Z1256⟩,⟨(R u58 Z2150 58),Z6140,(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u58 Z2972 58),(R Z6897 u70 70),(R u58 Z2972 58),(R u58 Z2972 58)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4064 u12 12) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5431,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2338,Z6436,Z2338,Z2338⟩,⟨(R u127 Z3152 127),Z7098,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4716,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1765,Z5746,Z1765,Z1765⟩,⟨(R u113 Z2525 113),Z6587,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3300 127),(R Z7360 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4956 u12 12) u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1907 102),Z5994,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2717 49),Z6774,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3563,Z7646,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3799,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u58 Z1292 58),(R (R Z5056 u12 12) u76 76),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨Z2214,Z6248,Z2214,Z2214⟩,⟨(R u63 Z3025 63),(R Z6968 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4109 u12 12) u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1507,Z5536,Z1507,Z1507⟩,⟨Z2360,Z6480,Z2360,Z2360⟩,⟨(R u58 Z3195 58),(R Z7120 u94 94),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨Z669,(R (R Z4750 u12 12) u76 76),Z669,Z669⟩,⟨Z1817,(R Z5819 u106 106),Z1817,Z1817⟩,⟨(R u49 Z2547 49),(R Z6623 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,(R (R Z7441 u85 85) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z917,(R (R Z4974 u12 12) u76 76),Z917,Z917⟩,⟨(R u104 Z2013 104),(R Z6032 u70 70),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z2815 63),Z6813,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3615,(R Z7685 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1369,(R Z5131 u106 106),Z1369,Z1369⟩,⟨Z2248,(R Z6302 u85 85),Z2248,Z2248⟩,⟨Z3080,(R Z6997 u70 70),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z446 65),Z4360,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5636 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2397 u106 106),(R Z6515 u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3249 127),Z7142,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z710,Z4853,Z710,Z710⟩,⟨Z1847,(R Z5850 u106 106),Z1847,Z1847⟩,⟨(R u113 Z2634 113),Z6690,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R Z7578 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4991 u12 12) u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6068 u70 70),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2860,(R Z6835 u94 94),Z2860,Z2860⟩,⟨Z3649,(R Z7720 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3950,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z1399 20),Z5171,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z6342 u85 85) u118 118),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3118 u122 122),Z7062,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z491,Z4576,Z491,Z491⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5707,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2479 u40 40),Z6548,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3267 63),(R (R Z7296 u85 85) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4907 u12 12) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1863 104),(R Z5954 u70 70),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2668,(R (R Z6729 u70 70) u118 118),Z2668,Z2668⟩,⟨Z3519,Z7618,Z3519,Z3519⟩⟩,⟨⟨(R u88 Z1165 88),(R (R Z5013 u12 12) u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2121,Z6106,Z2121,Z2121⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6870,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩,⟨Z3718,Z7756,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3726,Z7763,(R u1 Z5 1)⟩,⟨(R u88 Z1218 88),(R (R Z5018 u12 12) u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2134 u106 106),Z6120,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2930 49),Z6878,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z249,Z3980,Z249,Z249⟩,⟨(R u20 Z1409 20),(R Z5177 u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2300,(R Z6407 u94 94),Z2300,Z2300⟩,⟨(R Z3123 u122 122),(R (R Z7071 u85 85) u94 94),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4640,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5713,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u104 Z2498 104),Z6558,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3272 63),(R Z7332 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4913 u12 12) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1886,(R Z5970 u85 85),Z1886,Z1886⟩,⟨Z2690,Z6738,Z2690,Z2690⟩,⟨Z3536,(R Z7630 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3762,Z7843,(R (R u65 Z34 65) u81 81)⟩,⟨Z1264,(R (R Z5043 u12 12) u76 76),Z1264,Z1264⟩,⟨(R u58 Z2155 58),Z6156,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u58 Z2981 58),(R Z6929 u70 70),(R u58 Z2981 58),(R u58 Z2981 58)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4076 u12 12) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1470,Z5463,Z1470,Z1470⟩,⟨Z2343,(R Z6450 u94 94),Z2343,Z2343⟩,⟨(R u127 Z3164 127),Z7104,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4738 u12 12) u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1787,(R Z5761 u106 106),Z1787,Z1787⟩,⟨(R u113 Z2531 113),(R Z6594 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R (R Z7412 u85 85) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4962 u12 12) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6011,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2755,(R (R Z6782 u85 85) u94 94),Z2755,Z2755⟩,⟨Z3589,Z7655,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u58 Z1304 58),Z5104,(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2235,Z6256,Z2235,Z2235⟩,⟨(R u127 Z3049 127),(R Z6978 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4164 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1519,Z5550,Z1519,Z1519⟩,⟨(R Z2370 u38 38),(R Z6494 u94 94),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R Z7126 u94 94) u118 118),(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122)⟩⟩,⟨⟨Z683,Z4767,Z683,Z683⟩,⟨Z1826,Z5833,Z1826,Z1826⟩,⟨Z2594,Z6660,Z2594,Z2594⟩,⟨Z3376,(R Z7450 u85 85),Z3376,Z3376⟩⟩,⟨⟨Z960,(R (R Z4979 u12 12) u76 76),Z960,Z960⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z6044 u70 70) u85 85),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2834 127),Z6820,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3620,(R Z7693 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3866,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1381,Z5140,Z1381,Z1381⟩,⟨Z2259,(R Z6311 u85 85),Z2259,Z2259⟩,⟨(R u58 Z3087 58),(R Z7013 u70 70),(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨Z455,(R Z4444 u106 106),Z455,Z455⟩,⟨Z1619,(R Z5656 u106 106),Z1619,Z1619⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6525 u94 94) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),Z7158,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4858,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1852,Z5864,Z1852,Z1852⟩,⟨Z2652,(R Z6702 u118 118),Z2652,Z2652⟩,⟨Z3455,(R Z7585 u94 94),Z3455,Z3455⟩⟩,⟨⟨(R Z1045 u22 22),(R (R Z5000 u12 12) u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2083,(R Z6082 u70 70),Z2083,Z2083⟩,⟨(R (R Z2885 u24 24) u40 40),Z6843,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3663,(R Z7727 u94 94),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,Z7784,(R u1 Z12 1)⟩,⟨(R u88 Z1228 88),(R (R Z5030 u12 12) u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2141,(R Z6127 u94 94),Z2141,Z2141⟩,⟨(R u113 Z2955 113),(R Z6888 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4005,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1427,Z5188,Z1427,Z1427⟩,⟨Z2318,Z6412,Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R Z7077 u85 85),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4664 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1734 u38 38),Z5729,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2511 49),(R Z6563 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),(R Z7343 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4918 u12 12) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1894 u38 38),(R Z5985 u94 94),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2697 u84 84),Z6744,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3542,(R Z7637 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1282 u81 81),(R (R Z5047 u12 12) u76 76),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2197,(R Z6162 u118 118),Z2197,Z2197⟩,⟨(R u58 Z2988 58),(R (R Z6943 u70 70) u85 85),(R u58 Z2988 58),(R u58 Z2988 58)⟩⟩,⟨⟨Z354,(R (R Z4084 u12 12) u76 76),Z354,Z354⟩,⟨(R (R Z1495 u85 85) u94 94),Z5522,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2348,Z6456,Z2348,Z2348⟩,⟨Z3177,Z7109,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4743 u12 12) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1796,(R Z5772 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2537 113),Z6608,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R (R Z7423 u85 85) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4966 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1990,Z6019,Z1990,Z1990⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6788 u85 85),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3598,Z7674,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1317,Z5111,Z1317,Z1317⟩,⟨Z2240,Z6276,Z2240,Z2240⟩,⟨(R u127 Z3057 127),(R (R Z6988 u70 70) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4184,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1526 u22 22),(R Z5571 u106 106),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2378,(R Z6499 u94 94),Z2378,Z2378⟩,⟨(R (R (R Z3229 u94 94) u118 118) u122 122),Z7132,(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R (R Z3229 u94 94) u118 118) u122 122)⟩⟩,⟨⟨Z689,Z4825,Z689,Z689⟩,⟨Z1833,(R Z5842 u106 106),Z1833,Z1833⟩,⟨(R u49 Z2610 49),Z6675,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R Z7463 u85 85),Z3395,Z3395⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R (R Z4984 u12 12) u76 76) u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 Z2065 104),(R (R Z6058 u70 70) u94 94),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2846 127),Z6826,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3637,(R Z7699 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3875,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1390,Z5145,Z1390,Z1390⟩,⟨(R Z2268 u12 12),(R Z6320 u85 85),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3105,(R (R Z7029 u70 70) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z478,Z4513,Z478,Z478⟩,⟨(R Z1630 u24 24),Z5664,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6534,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),Z7163,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4888 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z1856 104),Z5870,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2658,(R Z6715 u70 70),Z2658,Z2658⟩,⟨Z3465,Z7592,Z3465,Z3465⟩⟩,⟨⟨Z1141,(R (R (R Z5005 u12 12) u76 76) u106 106),Z1141,Z1141⟩,⟨Z2090,(R Z6088 u70 70),Z2090,Z2090⟩,⟨(R u104 Z2902 104),Z6850,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3670,Z7737,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3742,Z7791,(R u65 Z20 65)⟩,⟨Z1242,(R (R Z5035 u12 12) u76 76),Z1242,Z1242⟩,⟨(R u58 Z2146 58),Z6132,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u58 Z2966 58),(R Z6893 u70 70),(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨(R u15 Z305 15),Z4036,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1443 u76 76),Z5192,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2328,Z6430,Z2328,Z2328⟩,⟨(R u63 Z3140 63),Z7095,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4696,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1750 102),(R Z5736 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2520 49),Z6580,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3296 127),(R Z7350 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z758,(R (R Z4953 u12 12) u76 76),Z758,Z758⟩,⟨(R u102 Z1901 102),Z5990,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2706 49),(R Z6768 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3559,(R (R Z7641 u94 94) u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1287 u81 81),(R (R Z5053 u12 12) u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2210,Z6242,Z2210,Z2210⟩,⟨Z3018,(R Z6963 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4100 u12 12) u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1503,Z5531,Z1503,Z1503⟩,⟨Z2354,Z6475,Z2354,Z2354⟩,⟨(R u58 Z3188 58),(R Z7116 u118 118),(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4747 u12 12) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1813,Z5785,Z1813,Z1813⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6616,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3351,(R (R Z7434 u85 85) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R (R Z4971 u12 12) u76 76),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R u104 Z2004 104),(R Z6024 u118 118),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2808 63),(R Z6807 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3604,(R Z7680 u118 118),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,Z5126,Z1341,Z1341⟩,⟨Z2244,(R Z6286 u118 118),Z2244,Z2244⟩,⟨Z3071,(R Z6993 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),Z4340,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5597,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u102 Z2389 102),(R Z6511 u94 94),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3241 63),Z7137,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,Z4849,Z694,Z694⟩,⟨(R Z1843 u40 40),(R Z5847 u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2624 113),(R Z6682 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3408,(R (R Z7481 u85 85) u118 118),Z3408,Z3408⟩⟩,⟨⟨(R u20 Z978 20),(R (R Z4988 u12 12) u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6063 u70 70),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u127 Z2852 127),(R Z6831 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3644,(R Z7709 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3885,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1395,Z5156,Z1395,Z1395⟩,⟨Z2285,(R Z6334 u85 85),Z2285,Z2285⟩,⟨Z3115,Z7055,Z3115,Z3115⟩⟩,⟨⟨(R Z483 u12 12),Z4541,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1655 u94 94),(R Z5692 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2476 u40 40),Z6540,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3263 127),(R Z7168 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4900,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1860,Z5882,Z1860,Z1860⟩,⟨(R u20 Z2665 20),(R Z6722 u70 70),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3512,Z7602,Z3512,Z3512⟩⟩,⟨⟨(R Z1154 u24 24),(R (R Z5009 u12 12) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2104,(R (R Z6094 u70 70) u118 118),Z2104,Z2104⟩,⟨Z2912,(R Z6854 u118 118),Z2912,Z2912⟩,⟨Z3697,(R Z7746 u118 118),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R Z7813 u118 118),(R u65 Z25 65)⟩,⟨Z1257,(R (R (R Z5039 u12 12) u76 76) u106 106),Z1257,Z1257⟩,⟨Z2151,Z6148,Z2151,Z2151⟩,⟨(R u58 Z2975 58),(R (R Z6899 u70 70) u118 118),(R u58 Z2975 58),(R u58 Z2975 58)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4065 u12 12) u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1447,Z5443,Z1447,Z1447⟩,⟨Z2339,Z6438,Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z7099,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,Z4724,Z618,Z618⟩,⟨Z1770,Z5747,Z1770,Z1770⟩,⟨(R u113 Z2526 113),Z6588,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3316,Z7389,Z3316,Z3316⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4958 u12 12) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,Z5996,Z1923,Z1923⟩,⟨(R u49 Z2719 49),Z6775,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,Z7647,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u58 Z1295 58),Z5090,(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨Z2217,(R Z6250 u94 94),Z2217,Z2217⟩,⟨(R u63 Z3030 63),(R (R Z6969 u70 70) u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4111 u12 12) u76 76),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1510,Z5537,Z1510,Z1510⟩,⟨Z2361,Z6482,Z2361,Z2361⟩,⟨(R u58 Z3196 58),(R Z7122 u94 94),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨Z671,Z4754,Z671,Z671⟩,⟨Z1818,(R Z5821 u106 106),Z1818,Z1818⟩,⟨(R u58 (R u49 Z2549 49) 58),(R Z6624 u118 118),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3359,(R Z7444 u85 85),Z3359,Z3359⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z4975 u12 12) u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2029,(R Z6038 u70 70),Z2029,Z2029⟩,⟨(R u63 Z2820 63),Z6815,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3616,(R Z7688 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1370,Z5134,Z1370,Z1370⟩,⟨Z2250,(R Z6304 u85 85),Z2250,Z2250⟩,⟨(R u58 Z3082 58),(R Z6998 u70 70),(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R u65 Z447 65),Z4384,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5639,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2401,(R Z6519 u94 94),Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R Z7143 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4854,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1848,(R Z5852 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2635 113),Z6691,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R Z7579 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R Z4992 u12 12) u76 76),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨(R u104 Z2073 104),(R Z6071 u70 70),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2870,(R Z6836 u94 94),Z2870,Z2870⟩,⟨Z3651,(R (R Z7721 u94 94) u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3954,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1401,(R Z5173 u106 106),Z1401,Z1401⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6344 u85 85) u118 118),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3119 u122 122),Z7064,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z502,Z4580,Z502,Z502⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5709,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u104 Z2491 104),Z6551,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3268 63),(R Z7299 u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4908 u12 12) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1864,(R Z5955 u70 70),Z1864,Z1864⟩,⟨Z2678,(R Z6733 u85 85),Z2678,Z2678⟩,⟨Z3521,(R Z7621 u118 118),Z3521,Z3521⟩⟩,⟨⟨(R Z1181 u85 85),(R (R (R Z5014 u12 12) u76 76) u106 106),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2125,Z6108,Z2125,Z2125⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6871,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩,⟨Z3719,(R Z7757 u118 118),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3727,(R Z7764 u118 118),(R u1 Z6 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5019 u12 12) u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2135,Z6124,Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R Z6879 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z258,Z3992,Z258,Z258⟩,⟨(R u20 Z1412 20),Z5183,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2303,(R Z6408 u94 94),Z2303,Z2303⟩,⟨Z3124,(R Z7072 u85 85),Z3124,Z3124⟩⟩,⟨⟨(R Z510 u106 106),(R Z4652 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5714,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2503,Z6559,Z2503,Z2503⟩,⟨(R u63 Z3273 63),Z7333,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4914 u12 12) u76 76) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1887,Z5978,Z1887,Z1887⟩,⟨Z2694,Z6739,Z2694,Z2694⟩,⟨Z3538,(R Z7633 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R Z7844 u118 118),Z35⟩,⟨Z1265,(R (R Z5044 u12 12) u76 76),Z1265,Z1265⟩,⟨(R u58 Z2156 58),Z6158,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u58 Z2984 58),(R (R Z6936 u70 70) u85 85),(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4077 u12 12) u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1471,Z5506,Z1471,Z1471⟩,⟨Z2344,(R Z6452 u94 94),Z2344,Z2344⟩,⟨(R u127 Z3165 127),(R Z7105 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4739 u12 12) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1788,(R Z5769 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2532 113),(R Z6595 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3321,(R Z7413 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4963 u12 12) u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z6015,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨Z2764,(R Z6783 u85 85),Z2764,Z2764⟩,⟨Z3591,Z7657,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u58 Z1307 58),Z5105,(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2236,Z6260,Z2236,Z2236⟩,⟨(R u127 Z3050 127),(R Z6979 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4172,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1521 u22 22),Z5563,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2372 u38 38),(R Z6495 u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R (R Z3226 u94 94) u122 122),Z7128,(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨Z685,Z4802,Z685,Z685⟩,⟨Z1827,Z5834,Z1827,Z1827⟩,⟨(R u49 Z2597 49),Z6664,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,(R (R Z7451 u85 85) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z961,(R (R Z4980 u12 12) u76 76),Z961,Z961⟩,⟨(R u104 Z2061 104),(R Z6050 u70 70),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2837 127),Z6821,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3632,(R Z7694 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3868,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1382,(R Z5141 u106 106),Z1382,Z1382⟩,⟨Z2263,(R Z6312 u85 85),Z2263,Z2263⟩,⟨Z3088,(R (R Z7014 u70 70) u118 118),Z3088,Z3088⟩⟩,⟨⟨Z459,Z4456,Z459,Z459⟩,⟨Z1622,Z5659,Z1622,Z1622⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6526 u94 94) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),Z7159,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4861 u106 106),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1853,Z5865,Z1853,Z1853⟩,⟨(R u20 Z2654 20),(R Z6703 u118 118),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3456,(R (R Z7586 u94 94) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R Z1046 u22 22),(R (R Z5001 u12 12) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2084,(R Z6083 u70 70),Z2084,Z2084⟩,⟨(R u104 Z2891 104),Z6844,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3665,(R (R Z7728 u94 94) u118 118),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,Z7787,(R u1 Z15 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5032 u12 12) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u58 Z2142 58),(R Z6128 u94 94),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u113 Z2956 113),(R Z6889 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4007,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1433,Z5189,Z1433,Z1433⟩,⟨Z2319,Z6414,Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R Z7078 u85 85),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4665 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1735 u38 38),Z5731,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2514 49),(R Z6564 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3293 127),(R Z7344 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4919 u12 12) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1896 u38 38),(R Z5986 u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2698 u84 84),Z6745,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3543,(R Z7638 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3769,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1283 u81 81),(R (R Z5050 u12 12) u76 76),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2198,(R Z6163 u118 118),Z2198,Z2198⟩,⟨(R u58 Z2989 58),(R (R (R Z6944 u70 70) u85 85) u118 118),(R u58 Z2989 58),(R u58 Z2989 58)⟩⟩,⟨⟨Z364,(R (R Z4092 u12 12) u76 76),Z364,Z364⟩,⟨(R Z1496 u94 94),(R Z5525 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2349,Z6460,Z2349,Z2349⟩,⟨(R u58 Z3182 58),Z7112,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4744 u12 12) u76 76) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1799,(R Z5773 u106 106),Z1799,Z1799⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6611,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3325,(R Z7426 u85 85),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4967 u12 12) u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1998 u40 40),Z6020,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6790 u85 85),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3601,Z7675,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1322 82),Z5114,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2241,Z6279,Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R (R Z6989 u70 70) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4316,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1553,Z5583,Z1553,Z1553⟩,⟨(R u102 Z2382 102),(R Z6500 u94 94),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3232 63),Z7133,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z690,Z4838,Z690,Z690⟩,⟨Z1834,(R Z5843 u106 106),Z1834,Z1834⟩,⟨(R u113 Z2621 113),Z6676,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,(R Z7465 u85 85),Z3397,Z3397⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z4985 u12 12) u76 76),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 Z2066 104),(R (R Z6059 u70 70) u94 94),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2847 127),(R Z6827 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3639,(R Z7700 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3880,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1392,Z5147,Z1392,Z1392⟩,⟨Z2273,(R Z6328 u85 85),Z2273,Z2273⟩,⟨Z3106,(R Z7031 u70 70),Z3106,Z3106⟩⟩,⟨⟨(R Z480 u12 12),Z4515,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1631 u24 24),Z5668,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2454,Z6535,Z2454,Z2454⟩,⟨(R u127 Z3259 127),Z7164,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4894,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1857 104),Z5871,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u20 Z2660 20),(R Z6719 u70 70),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3467,Z7593,Z3467,Z3467⟩⟩,⟨⟨Z1142,(R (R Z5006 u12 12) u76 76),Z1142,Z1142⟩,⟨Z2095,(R Z6090 u70 70),Z2095,Z2095⟩,⟨(R u88 Z2903 88),Z6851,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3680,Z7738,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3745,(R Z7792 u118 118),(R u65 Z21 65)⟩,⟨Z1248,(R (R (R Z5036 u12 12) u76 76) u106 106),Z1248,Z1248⟩,⟨(R u58 Z2148 58),Z6136,(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u58 Z2968 58),(R Z6895 u70 70),(R u58 Z2968 58),(R u58 Z2968 58)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4052 u12 12) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5423,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2329,Z6432,Z2329,Z2329⟩,⟨Z3149,(R Z7096 u94 94),Z3149,Z3149⟩⟩,⟨⟨(R u79 Z556 79),Z4700,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1751 102),(R Z5737 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2522 49),Z6583,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3297 127),(R (R Z7351 u94 94) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4954 u12 12) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1905 102),Z5991,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2707 49),Z6769,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3560,Z7643,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3793,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1288,(R (R Z5054 u12 12) u76 76),Z1288,Z1288⟩,⟨Z2211,Z6244,Z2211,Z2211⟩,⟨(R u63 Z3023 63),(R Z6966 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4104 u12 12) u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1504,Z5532,Z1504,Z1504⟩,⟨Z2355,Z6476,Z2355,Z2355⟩,⟨(R u58 Z3190 58),(R Z7118 u94 94),(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4748 u12 12) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1814,Z5788,Z1814,Z1814⟩,⟨(R u49 Z2544 49),Z6619,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R (R Z7436 u85 85) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R (R (R Z4972 u12 12) u76 76) u106 106),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R u104 Z2009 104),(R Z6030 u70 70),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2811 63),Z6808,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3613,Z7682,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3845,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1343,Z5127,Z1343,Z1343⟩,⟨Z2245,(R Z6288 u118 118),Z2245,Z2245⟩,⟨(R u58 Z3073 58),(R Z6995 u70 70),(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4344 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5601 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2390,(R Z6512 u94 94),Z2390,Z2390⟩,⟨(R u63 Z3247 63),Z7140,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z695,Z4851,Z695,Z695⟩,⟨(R Z1844 u40 40),(R Z5848 u106 106),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2632 113),(R Z6683 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,(R Z7567 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u20 Z979 20),(R (R Z4989 u12 12) u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6064 u70 70),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2855,(R Z6833 u94 94),Z2855,Z2855⟩,⟨Z3645,(R Z7718 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,Z3886,Z194,Z194⟩,⟨(R u20 Z1396 20),(R Z5165 u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2289 u106 106),(R Z6336 u85 85),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3116,(R Z7057 u94 94),Z3116,Z3116⟩⟩,⟨⟨Z484,Z4560,Z484,Z484⟩,⟨Z1659,Z5701,Z1659,Z1659⟩,⟨Z2477,Z6546,Z2477,Z2477⟩,⟨(R u63 Z3265 63),(R Z7170 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4901,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1861 104),Z5915,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u20 Z2666 20),(R Z6727 u70 70),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3515,(R Z7603 u118 118),Z3515,Z3515⟩⟩,⟨⟨(R u88 Z1161 88),(R (R Z5010 u12 12) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2107,(R (R Z6095 u70 70) u118 118),Z2107,Z2107⟩,⟨(R u58 (R u49 Z2914 49) 58),Z6860,(R u58 (R u49 Z2914 49) 58),(R u58 (R u49 Z2914 49) 58)⟩,⟨Z3701,Z7754,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,Z7833,(R u65 Z27 65)⟩,⟨Z1259,(R (R (R Z5040 u12 12) u76 76) u106 106),Z1259,Z1259⟩,⟨(R u58 Z2152 58),Z6150,(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u58 Z2977 58),(R Z6920 u70 70),(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4067 u12 12) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1452,Z5444,Z1452,Z1452⟩,⟨Z2340,Z6440,Z2340,Z2340⟩,⟨(R u127 Z3154 127),Z7101,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4733 u12 12) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1782,Z5749,Z1782,Z1782⟩,⟨(R u113 Z2527 113),Z6590,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R Z7390 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4959 u12 12) u76 76) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5999,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2738 113),Z6776,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,Z7648,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3813,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u58 Z1298 58),(R Z5095 u106 106),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2218,(R Z6252 u94 94),Z2218,Z2218⟩,⟨(R u63 Z3036 63),(R (R Z6971 u70 70) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z406,(R (R Z4112 u12 12) u76 76),Z406,Z406⟩,⟨Z1512,Z5538,Z1512,Z1512⟩,⟨Z2364,(R Z6486 u118 118),Z2364,Z2364⟩,⟨Z3197,(R Z7123 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z676,Z4756,Z676,Z676⟩,⟨Z1820,(R Z5822 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2570 113),Z6654,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3372,(R Z7445 u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u20 Z924 20),(R (R Z4976 u12 12) u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6039 u70 70),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u63 Z2821 63),(R Z6816 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3617,(R Z7689 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨Z1371,Z5136,Z1371,Z1371⟩,⟨Z2253,(R (R Z6306 u85 85) u94 94),Z2253,Z2253⟩,⟨(R u58 Z3083 58),(R (R Z6999 u70 70) u118 118),(R u58 Z3083 58),(R u58 Z3083 58)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4396 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5652,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6520 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),Z7146,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4855,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u104 Z1849 104),Z5853,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2636 113),Z6692,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R Z7580 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R (R u20 (R Z993 u18 18) 20) u24 24),(R (R (R Z4995 u12 12) u76 76) u106 106),(R (R u20 (R Z993 u18 18) 20) u24 24),(R (R u20 (R Z993 u18 18) 20) u24 24)⟩,⟨(R u104 Z2074 104),(R Z6078 u70 70),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6837 u94 94) u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3654,(R Z7723 u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z3973 u12 12) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u20 Z1403 20),(R Z5174 u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2293 u76 76),Z6402,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3120 u122 122),(R Z7066 u118 118),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4624 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5710 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2493,Z6552,Z2493,Z2493⟩,⟨(R u63 Z3269 63),(R Z7304 u85 85),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4909 u12 12) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1868,Z5958,Z1868,Z1868⟩,⟨Z2681,Z6735,Z2681,Z2681⟩,⟨Z3522,Z7623,Z3522,Z3522⟩⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5015 u12 12) u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2130 u106 106),(R Z6110 u85 85),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2926 49),Z6874,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3722,Z7759,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3729,(R Z7766 u118 118),(R u1 Z7 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5020 u12 12) u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2138,(R Z6125 u94 94),Z2138,Z2138⟩,⟨(R u113 Z2952 113),(R Z6881 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3996,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1421,Z5186,Z1421,Z1421⟩,⟨Z2316,Z6410,Z2316,Z2316⟩,⟨(R u63 Z3125 63),(R Z7073 u85 85),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4656 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1712,Z5715,Z1712,Z1712⟩,⟨(R u49 Z2509 49),Z6560,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),Z7338,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4916 u12 12) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1892 u38 38),Z5982,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2695 u84 84),Z6742,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3539,(R Z7634 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R Z7846 u118 118),(R u1 Z36 1)⟩,⟨Z1267,(R (R Z5045 u12 12) u76 76),Z1267,Z1267⟩,⟨Z2189,Z6160,Z2189,Z2189⟩,⟨(R u58 Z2986 58),(R (R Z6938 u70 70) u85 85),(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨Z349,(R (R Z4079 u12 12) u76 76),Z349,Z349⟩,⟨Z1492,Z5518,Z1492,Z1492⟩,⟨Z2345,Z6454,Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R Z7107 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4740 u12 12) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1789,(R Z5770 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2534 113),(R Z6596 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3322,(R Z7415 u85 85),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4964 u12 12) u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,Z6016,Z1977,Z1977⟩,⟨(R Z2774 u38 38),(R Z6784 u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3595,Z7662,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1309 u18 18),(R Z5108 u106 106),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2237,Z6264,Z2237,Z2237⟩,⟨(R u127 Z3051 127),(R (R Z6982 u70 70) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4176,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1522 u22 22),Z5565,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2373 u38 38),(R Z6496 u94 94),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R (R Z3227 u94 94) u118 118),Z7129,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z686,Z4814,Z686,Z686⟩,⟨Z1828,(R Z5839 u106 106),Z1828,Z1828⟩,⟨(R u49 Z2598 49),(R Z6667 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R Z7453 u85 85),Z3380,Z3380⟩⟩,⟨⟨Z963,(R (R Z4981 u12 12) u76 76),Z963,Z963⟩,⟨(R u104 Z2063 104),(R Z6052 u70 70),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2840 127),Z6824,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3633,(R (R Z7695 u94 94) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3869,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1388,Z5143,Z1388,Z1388⟩,⟨(R Z2264 u12 12),(R Z6314 u85 85),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3091,(R (R Z7025 u70 70) u118 118),Z3091,Z3091⟩⟩,⟨⟨Z465,Z4460,Z465,Z465⟩,⟨(R Z1628 u24 24),Z5660,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6527 u94 94) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),Z7160,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4884 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1854,Z5866,Z1854,Z1854⟩,⟨(R u20 Z2656 20),(R Z6704 u118 118),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3460,Z7588,Z3460,Z3460⟩⟩,⟨⟨(R Z1048 u22 22),(R (R Z5002 u12 12) u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2087,(R Z6084 u70 70),Z2087,Z2087⟩,⟨(R u88 Z2892 88),Z6845,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3666,(R (R Z7730 u94 94) u118 118),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,Z7788,(R u1 Z18 1)⟩,⟨Z1235,(R (R Z5033 u12 12) u76 76),Z1235,Z1235⟩,⟨(R u58 Z2144 58),Z6130,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u113 Z2958 113),(R (R Z6890 u70 70) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,Z4012,Z300,Z300⟩,⟨(R (R Z1441 u76 76) u84 84),Z5190,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2326,Z6416,Z2326,Z2326⟩,⟨(R u63 Z3136 63),(R Z7079 u85 85),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4684,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1736,(R Z5733 u106 106),Z1736,Z1736⟩,⟨(R u49 Z2515 49),Z6571,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3294 127),(R Z7348 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4920 u12 12) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1899 102),(R Z5987 u94 94),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2699 u84 84),(R Z6746 u118 118),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3553,(R Z7639 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3771,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1285 u81 81),(R (R Z5051 u12 12) u76 76),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2204,(R Z6164 u118 118),Z2204,Z2204⟩,⟨(R u58 Z2990 58),(R (R Z6960 u70 70) u94 94),(R u58 Z2990 58),(R u58 Z2990 58)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4093 u12 12) u76 76) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5528,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2351,Z6472,Z2351,Z2351⟩,⟨(R u58 Z3184 58),Z7114,(R u58 Z3184 58),(R u58 Z3184 58)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4745 u12 12) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1800,Z5774,Z1800,Z1800⟩,⟨Z2541,Z6612,Z2541,Z2541⟩,⟨Z3326,(R Z7429 u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4968 u12 12) u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2001 u40 40),(R Z6022 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6791 u85 85) u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3602,Z7678,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1328 82),Z5115,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2242,Z6280,Z2242,Z2242⟩,⟨(R u127 Z3062 127),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z429,Z4320,Z429,Z429⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5587,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 Z2383 102),(R Z6503 u94 94),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3234 63),Z7134,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z691,Z4839,Z691,Z691⟩,⟨Z1838,(R Z5845 u106 106),Z1838,Z1838⟩,⟨(R u113 Z2622 113),Z6679,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3399,(R (R Z7466 u85 85) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z4986 u12 12) u76 76),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R Z6060 u70 70) u94 94),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u127 Z2849 127),(R Z6829 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3641,(R Z7702 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3881,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1393,(R Z5150 u106 106),Z1393,Z1393⟩,⟨Z2274,(R Z6330 u85 85),Z2274,Z2274⟩,⟨Z3107,(R (R Z7032 u70 70) u118 118),Z3107,Z3107⟩⟩,⟨⟨(R Z481 u12 12),Z4533,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u88 Z1649 88),Z5669,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2470,Z6536,Z2470,Z2470⟩,⟨(R u127 Z3260 127),(R Z7165 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4897,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1858,Z5872,Z1858,Z1858⟩,⟨(R u20 Z2663 20),(R (R Z6720 u70 70) u94 94),(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3508,Z7594,Z3508,Z3508⟩⟩,⟨⟨(R Z1150 u24 24),(R (R Z5007 u12 12) u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2096,(R Z6091 u70 70),Z2096,Z2096⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6852,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3684,(R Z7739 u118 118),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,(R Z7794 u118 118),(R u65 Z23 65)⟩,⟨Z1254,(R (R (R Z5037 u12 12) u76 76) u106 106),Z1254,Z1254⟩,⟨Z2149,Z6139,Z2149,Z2149⟩,⟨(R u58 Z2971 58),(R Z6896 u70 70),(R u58 Z2971 58),(R u58 Z2971 58)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4061 u12 12) u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5428,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2331,Z6434,Z2331,Z2331⟩,⟨(R u127 Z3151 127),Z7097,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4712,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1762 u106 106),Z5744,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2524 49),Z6584,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3299 127),Z7356,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4955 u12 12) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1906 102),Z5992,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2712 49),Z6770,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3561,Z7644,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1289,(R (R Z5055 u12 12) u76 76),Z1289,Z1289⟩,⟨Z2212,Z6246,Z2212,Z2212⟩,⟨(R u63 Z3024 63),(R Z6967 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4108 u12 12) u76 76),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1506,(R Z5535 u106 106),Z1506,Z1506⟩,⟨Z2358,Z6479,Z2358,Z2358⟩,⟨(R u58 Z3194 58),(R Z7119 u94 94),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4749 u12 12) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1815,(R Z5818 u106 106),Z1815,Z1815⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6620,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3355,(R (R Z7440 u85 85) u94 94),Z3355,Z3355⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R Z4973 u12 12) u76 76),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u104 Z2010 104),(R Z6031 u70 70),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2814 63),Z6809,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3614,(R Z7683 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1366,Z5128,Z1366,Z1366⟩,⟨Z2247,(R Z6298 u85 85),Z2247,Z2247⟩,⟨(R u58 Z3074 58),(R Z6996 u70 70),(R u58 Z3074 58),(R u58 Z3074 58)⟩⟩,⟨⟨(R u65 Z441 65),Z4348,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5607,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u102 Z2394 102),(R Z6514 u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3248 127),Z7141,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z704,(R Z4852 u106 106),Z704,Z704⟩,⟨(R u104 Z1845 104),(R Z5849 u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2633 113),(R Z6684 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3413,Z7575,Z3413,Z3413⟩⟩,⟨⟨(R u20 Z980 20),(R (R Z4990 u12 12) u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6067 u70 70),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2859,(R Z6834 u94 94),Z2859,Z2859⟩,⟨Z3647,(R Z7719 u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3946 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1398,Z5166,Z1398,Z1398⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6338 u85 85),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3117,Z7058,Z3117,Z3117⟩⟩,⟨⟨(R Z485 u12 12),Z4568,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5704,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2478 u40 40),Z6547,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3266 63),(R Z7295 u85 85),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4906 u12 12) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1862 104),Z5930,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u20 Z2667 20),(R Z6728 u70 70),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3517,(R Z7610 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u88 Z1162 88),(R (R Z5011 u12 12) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2108,(R (R Z6096 u70 70) u118 118),Z2108,Z2108⟩,⟨(R u58 (R u49 Z2917 49) 58),Z6869,(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩,⟨Z3703,Z7755,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R Z7835 u118 118),(R u65 Z28 65)⟩,⟨Z1260,(R (R (R Z5041 u12 12) u76 76) u106 106),Z1260,Z1260⟩,⟨(R u58 Z2153 58),Z6152,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u58 Z2978 58),(R (R Z6921 u70 70) u94 94),(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4068 u12 12) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1455,Z5453,Z1455,Z1455⟩,⟨Z2341,(R Z6442 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3162 127),Z7102,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4736 u12 12) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1783,Z5750,Z1783,Z1783⟩,⟨(R u113 Z2528 113),Z6591,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,Z7392,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4960 u12 12) u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6000,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2743 113),(R Z6777 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3578,Z7649,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3814,Z88,Z88⟩,⟨Z1300,Z5101,Z1300,Z1300⟩,⟨Z2219,Z6254,Z2219,Z2219⟩,⟨(R u63 Z3037 63),(R Z6972 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4116 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1513,Z5541,Z1513,Z1513⟩,⟨Z2367,(R Z6487 u118 118),Z2367,Z2367⟩,⟨Z3201,(R Z7124 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z679,Z4757,Z679,Z679⟩,⟨Z1821,Z5824,Z1821,Z1821⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6656,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3373,(R Z7448 u85 85),Z3373,Z3373⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4977 u12 12) u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6040 u70 70),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z2824 63),(R Z6818 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3618,(R Z7691 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨Z1375,Z5137,Z1375,Z1375⟩,⟨Z2254,(R (R Z6308 u85 85) u94 94),Z2254,Z2254⟩,⟨(R u58 Z3085 58),(R Z7006 u70 70),(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R u65 Z450 65),Z4432,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1606,Z5653,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6521 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),Z7149,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4856,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u104 Z1850 104),Z5855,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2645,(R Z6695 u118 118),Z2645,Z2645⟩,⟨Z3451,(R Z7583 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R (R Z4998 u12 12) u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u104 Z2076 104),(R Z6079 u70 70),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6839,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3656,(R Z7724 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z3975 u12 12) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u20 Z1405 20),(R Z5175 u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6405 u94 94),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3121 u122 122),(R Z7069 u85 85),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4628,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5711,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u104 Z2495 104),Z6555,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3270 63),Z7320,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4910 u12 12) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,Z5960,Z1871,Z1871⟩,⟨Z2684,Z6736,Z2684,Z2684⟩,⟨Z3524,(R Z7625 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5016 u12 12) u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2131 u106 106),(R Z6112 u85 85),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2927 49),Z6875,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3724,Z7760,Z3724,Z3724⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29237 ok29237)
